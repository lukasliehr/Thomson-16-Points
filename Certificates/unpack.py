#!/usr/bin/env python3
"""Check or unpack the Lean certificate modules with Python's standard library.

The SHA256 digest covers the exact source Lean reads. Unpacking refuses
to overwrite a modified source. The --pack option is for maintainers.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from tempfile import NamedTemporaryFile
import argparse,hashlib,lzma,os

HERE=Path(__file__).resolve().parent
MANIFEST=HERE/'LEAN-SHA256SUMS'
PATTERNS=['Zonal/Cases/B*.lean','Zonal/Groups/*.lean','Typed/Data/*.lean','Cones/Data/*.lean',
          'Inner/Data.lean','Patches/Data/*.lean','Graph/Prefix*/**/Slice*.lean',
          'Estimates/*/Box*.lean','Separation/Degree3/T*.lean',
          'Fan/Short/*.lean','Fan/Long/*.lean']

def digest(b):
    return hashlib.sha256(b).hexdigest()

def atomic(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    with NamedTemporaryFile(dir=p.parent,prefix='.'+p.name,suffix='.part',delete=False)as f:
        f.write(b)
    temp=Path(f.name)
    temp.chmod(0o644)
    temp.replace(p)

def read_manifest():
    result={}
    for line in MANIFEST.read_text(encoding='ascii').splitlines():
        h,s=line.split('  ',1)
        if len(h)!=64 or not s.endswith('.lean') or not (HERE/s).resolve().is_relative_to(HERE) or s in result:
            raise ValueError(f'Invalid manifest record for {s}')
        result[s]=h
    return result

def work(job):
    mode,s,h=job
    p=HERE/s
    z=p.with_suffix('.lean.xz')
    if mode=='pack':
        data=p.read_bytes()
        new=digest(data)
        if new!=h or not z.exists():
            buf=lzma.compress(data,preset=1)
            if lzma.decompress(buf)!=data:raise ValueError(f'Round trip failed for {s}')
            atomic(z,buf)
        return s,new,len(data),z.stat().st_size
    if mode=='check' or not p.exists():
        data=lzma.decompress(z.read_bytes())
        if digest(data)!=h:raise ValueError(f'Incorrect packed data for {s}')
        if not p.exists()and mode!='check':
            atomic(p,data)
    if p.exists():
        data=p.read_bytes()
        if digest(data)!=h:raise ValueError(f'Local source differs from the checked digest at {p}')
    return s,h,len(data),z.stat().st_size

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument('--pack',dest='mode',action='store_const',const='pack')
    modes.add_argument('--check',dest='mode',action='store_const',const='check')
    parser.add_argument('-j',type=int,default=min(os.cpu_count()or 1,4))
    parser.add_argument('--candidate',action='store_true',help='Only the inner and 96 outer witnesses')
    parser.set_defaults(mode='unpack')
    args=parser.parse_args()
    known=read_manifest()if args.mode!='pack' or MANIFEST.exists()else {}
    if args.mode=='pack':
        paths={p.relative_to(HERE).as_posix()for pat in PATTERNS for p in HERE.glob(pat)}
        if not set(known)<=paths:raise ValueError('Unpack all existing certificates first')
    else:paths=set(known)
    if args.candidate:
        if args.mode=='pack':parser.error('Regenerate the manifest with the entire source tree')
        paths={s for s in paths if s=='Inner/Data.lean' or s.startswith('Typed/Data/Outer')}
        if len(paths)!=97:raise ValueError('Incomplete candidate witness list')
    if not paths:raise ValueError('No certificates found')
    with ThreadPoolExecutor(max_workers=args.j)as pool:
        results=list(pool.map(work,[(args.mode,s,known.get(s))for s in sorted(paths)]))
    if args.mode=='pack':
        atomic(MANIFEST,''.join(f'{h}  {s}\n' for s,h,_,_ in results).encode('ascii'))
    print(f'{args.mode} succeeded for {len(results):,} files, {sum(x[2] for x in results):,} source bytes, {sum(x[3] for x in results):,} compressed bytes')

if __name__=='__main__':main()

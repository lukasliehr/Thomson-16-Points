"""Choose a mode-7 or mode-39 selective proof independently per long seed.

The page API accepts the same first five arguments as scripts/graph/pick.py.
It consults the *original* page's small() result because that selects the
already verified short programs. The callable score takes one integer row
from the driver log. A different score39 may be supplied if desired.
"""
from pathlib import Path
import gzip,sys,argparse
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'scripts/graph'))
import pick
from pick import Part,Words,chosen,info,inputs,dir_large,small,weight,suffix

alternate=ROOT/'Certificates/Fan/StrongSource'
modules=pick.modules.replace('N16.Graph.Turbo.Part','N16.Graph.Propagate.StrongPart')


def score(row):
    """Default to the existing priority estimate used by the fan generator."""
    return weight(row)


def path_for(pg,mode):
    if mode not in (7,39):raise ValueError(mode)
    return (inputs if mode==7 else alternate)/f'Part{pg:04}.gz'


def details(pg,mode):
    file=path_for(pg,mode).with_suffix('.log')
    return {int(t.split()[0]):list(map(int,t.split())) for t in file.read_text().splitlines()
            if t and t[0].isdigit()}


def choices(pg,only=None,score=score,score39=None):
    """Return {id: 7 or 39} for selected seeds. Original mode wins ties."""
    original=details(pg,7)
    alt=details(pg,39) if pg>=200 else {}
    if alt and original.keys()!=alt.keys():raise ValueError(('seed mismatch',pg))
    if score39 is None:score39=score
    return {i:(39 if i>=6400 and i in alt and score39(alt[i])<score(row) else 7)
            for i,row in original.items()
            if (i in only if only is not None else not small(row))}


def render(tree,k,i,mode=39):
    """Return the definitions and proof for a single already-decoded tree."""
    body=pick.render(tree,k,i)
    return body.replace('LocalPart','StrongPart') if mode&32 else body


def skip(reader):
    """Advance over exactly one unchosen tree, without decompressing its tickets."""
    remaining=1
    while remaining:
        tag=reader.take(1)
        remaining-=1
        if tag==1:reader.pos+=9
        elif tag==2:reader.pos+=3
        elif tag in (4,5,10):remaining+=1
        elif tag==6:
            size=reader.take(2)
            reader.pos+=11*size
            remaining+=1
        elif tag==7:
            reader.pos+=1
            remaining+=1
        elif tag==8:
            reader.pos+=3
            remaining+=2
        elif tag==9:
            n=reader.take(2)
            reader.pos+=2*n
            k=reader.take(4)
            reader.pos+=12*k
        elif tag not in (0,3):raise ValueError(('invalid opcode',tag,reader.pos))
    if reader.pos>len(reader.data):raise ValueError('end of input during skipped tree')


def page(keys,pg,threshold=1050,only=None,path=dir_large,score=score,score39=None,quiet=False):
    """Generate L{id:05}.lean and return the selected modes by seed id."""
    want=choices(pg,only,score,score39)
    path=Path(path)
    path.mkdir(exist_ok=True,parents=True)
    done=set()
    for mode in (7,39):
        if mode not in want.values():continue
        rows=details(pg,mode)
        reader=Words(gzip.decompress(path_for(pg,mode).read_bytes()))
        while reader.pos<len(reader.data):
            i=reader.take(4)
            if want.get(i)!=mode:
                skip(reader)
                continue
            tree=Part(reader,threshold)
            if i in done:raise ValueError(('duplicate',i))
            dest=path/f'L{i:05}.lean'
            body=render(tree,keys[i],i,mode)
            head=modules if mode==39 else pick.modules
            dest.write_text(head+body+suffix)
            if not quiet:
                print(i,weight(rows[i]),len(body),body.count('private theorem'),mode,flush=True)
            done.add(i)
    if done!=want.keys():raise ValueError(('missing',pg,want.keys()-done))
    return want


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lo',type=int,default=200)
    parser.add_argument('--hi',type=int,default=628)
    parser.add_argument('--chunk',type=int,default=1050)
    parser.add_argument('--dest',type=Path,required=True)
    args=parser.parse_args()
    ks=chosen()
    for pg in range(args.lo,args.hi):page(ks,pg,args.chunk,path=args.dest)

"""Generate individual typed witnesses for the checked nine-label prefix."""
import sys
import patches
from ordinary import root,base

def keys(cut):
    return [tuple(line.split())for line in (root/f'scripts/graph/front/typed{cut}.txt').read_text().splitlines()]

def names(cut):
    cones={k:f'Cone{i:02}'for i,line in enumerate((base/'reduction/link-witnesses.txt').read_text().splitlines())for k,d in [line.split()]}
    ns={k:f'Patch{i:04}' for i,(k,d) in enumerate(keys(9))}
    if cut==11:
        for i,(k,d) in enumerate(keys(11)):ns.setdefault(k,f'Later{i:04}')
    return {k:cones.get(k,ns[k])for k,d in keys(cut)}

if __name__=='__main__':
    cut=int(sys.argv[1])
    nm=names(cut)
    rows=[(nm[k],k,d)for k,d in keys(cut)if nm[k].startswith('Patch'if cut==9 else 'Later')]
    if len(sys.argv)>3:rows=rows[int(sys.argv[3]):int(sys.argv[4])]
    patches.build(rows,root/'Certificates/Patches',int(sys.argv[2]))

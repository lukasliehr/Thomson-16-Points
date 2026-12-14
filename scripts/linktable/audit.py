"""Audit matching seeds, compression integrity and source framing.
Use the Lean checker for the mathematical proof of any selected program.
"""
from pathlib import Path
import gzip,sys,argparse
from collections import Counter
import strongpick as q


def inspect(lo=200,hi=628,quiet=False):
    keys=q.chosen()
    stats=Counter()
    for pg in range(lo,hi):
        p=q.path_for(pg,39)
        a,b=q.details(pg,7),q.details(pg,39)
        assert list(a)==list(b),(pg,'rank order mismatch')
        assert sorted(b)==list(range(32*pg,min(len(keys),32*(pg+1)))),pg
        assert all(a[t][:2]==b[t][:2]for t in a),(pg,'rank mismatch')
        stream=q.Words(gzip.decompress(p.read_bytes()))
        for i in b:
            assert stream.take(4)==i,(pg,i,'stream order mismatch')
            q.skip(stream)
            stats['seeds']+=1
            if q.small(a[i]):
                stats['short']+=1
                continue
            stats['long']+=1
            first,second=q.score(a[i]),q.score(b[i])
            stats['baseline']+=first
            stats['alternative']+=second
            stats['combined']+=min(first,second)
            stats['alternate_selected']+=second<first
            stats['baseline_selected']+=second>=first
            stats['visits_original']+=sum(a[i][2:6])
            stats['visits_combined']+=sum((b[i]if second<first else a[i])[2:6])
        assert stream.pos==len(stream.data),(pg,'trailing bytes')
        stats['bytes']+=p.stat().st_size
        stats['pages']+=1
        if pg%32==31 and not quiet:print('audited through',pg,flush=True)
    print(dict(stats),flush=True)
    return stats

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lo',type=int,default=200)
    parser.add_argument('--hi',type=int,default=628)
    args=parser.parse_args()
    inspect(args.lo,args.hi)

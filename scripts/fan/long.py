"""Decode the longer proof programs, cutting them into independently checked pieces."""
from pieces import *
from concurrent.futures import ProcessPoolExecutor
import argparse
from multiprocessing import get_context

def job(i):
    if i>=75:
        sys.path.insert(0,str(src/'scripts/linktable'))
        from tuned import page as stronger
        stronger(keys,i,threshold)
    else:page(keys,i,threshold)

if __name__=='__main__':
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--lo',type=int,default=0)
    arg.add_argument('--hi',type=int,default=628)
    arg.add_argument('--chunk',type=int,default=1050)
    arg.add_argument('-j',type=int,default=6)
    args=arg.parse_args()
    threshold=args.chunk
    keys=chosen()
    with ProcessPoolExecutor(max_workers=args.j,mp_context=get_context('fork'))as pool:
        list(pool.map(job,range(args.lo,args.hi)))

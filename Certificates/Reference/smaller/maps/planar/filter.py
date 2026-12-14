"""Independent filter on the general census by graph counts alone."""
from collections import Counter
import gzip
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
def allowed(key):
    x=int(key.split('.')[-1],16)
    m=x.bit_count()//2
    if not 36<=m<=42:return
    a=[(x>>(16*j))&65535 for j in range(15,-1,-1)]
    n4=sum(y.bit_count()==4 for y in a)
    if n4>9:return
    T=0
    for i,adj in enumerate(a):
        s=adj&((1<<i)-1)
        while s:
            j=(s&-s).bit_length()-1
            s^=1<<j
            c=a[j]&s
            T+=c.bit_count()
            while c:
                k=(c&-c).bit_length()-1
                c^=1<<k
                if a[k]&c:return
    h=T-2*m+56
    if h==0 or (h==1 and 37<=m<=43 and n4<=8):
        return m,h,n4
if __name__=='__main__':
    hist=Counter()
    with gzip.open(here.parent/'results/graphs.txt.gz','rt') as f, open(sys.argv[1],'w') as out:
        for s in f:
            k=allowed(s.strip())
            if k:
                hist[k]+=1
                out.write(s)
    print("Filtered graph keys",sum(hist.values()))
    for h in (0,1):
        print("Pentagons",h,sorted(Counter({m:sum(n for (i,j,d),n in hist.items() if m==i and j==h) for m in range(36,43)}).items()))

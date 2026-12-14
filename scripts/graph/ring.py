"""Empirical local cyclic order tests on the extended graph catalogue."""
from collections import Counter
import gzip
from cones import pat_of_key
from paths import original
from pathlib import Path
C=Counter(); Z=Counter(); L=Counter()
with gzip.open(original("smaller/results/full-graphs.txt.gz"),'rt')as f: old=f.read().split()
extra=Path(__file__).parent.joinpath("run/extra.txt").read_text().split()

def stat(graphs):
 M=Counter()
 for key in graphs:
  n,a,c=pat_of_key(key)
  m=sum(v.bit_count()for v in a)//2
  t=0;z=0;q=0;tight=0
  for i,s in enumerate(a):
   for j in range(i):
    if s>>j&1:
     p=(s&a[j]).bit_count();t+=p;z+=p==0
    else:
     msk=s&a[j]
     if msk.bit_count()==2 and not msk&a[(msk&-msk).bit_length()-1]:q+=1
     if msk.bit_count()==3:tight+=1
  h=t//3-2*m+56
  exp=42-m-2*h
  defct=q-2*exp
  M[h,defct]+=1
 print(len(graphs),M)
stat(old);stat(extra)

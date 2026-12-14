"""Diagnostic continuation without either Euler aggregate bound."""
from negative import table
from tail import source
from suffix import inputs
from pathlib import Path
import subprocess,sys,gzip
from paths import original
from collections import Counter

D=Path(__file__).parent

def modified():
    s=source()
    a=table()
    text='static constexpr int allowed[16][10]={'+','.join(
         '{'+','.join(str(max(a.get((m,h),[-1]))) for m in range(36,46))+'}'
         for h in range(-14,2))+'};'
    l=s.index('static const int allowed')
    r=s.index('\n',l)
    s=s[:l]+text+s[r:]
    for old,new in [
        ('twice>84','twice>90'),
        ('mincost>168 || maxcost<165 || (mincost>165&&maxcost<168)','mincost>210 || maxcost<165'),
        ('H<0||H>1','H< -14||H>1'),
        ('allowed[H]', 'allowed[H+14]'),
        ('assert(H==0||H==1);','assert(H>=-14&&H<=1);'),
        ('m>42','m>45'),
        ('check(p,common);\n                        check(p-1,common);','for(int h=-14;h<=1;h++)check(p-h,common);'),
     ]:
        assert old in s,old
        s=s.replace(old,new)
    return s

if __name__=="__main__":
    n=int(sys.argv[1])
    subprocess.run(["ssh","worldstream","cd ~/Thomson-16-Points; export PATH=$HOME/N16/env/py/bin:$PATH; nice -n19 g++ -x c++ -std=c++20 -O3 -march=native - -o scripts/graph/noeuler"],input=modified().encode(),check=True)
    with (D/'front/noeuler.part').open('wb')as out,(D/'front/noeuler.log').open('wb')as log:
        proc=subprocess.run(["ssh","worldstream","cd ~/Thomson-16-Points; export LD_LIBRARY_PATH=$HOME/N16/env/py/lib; nice -n19 timeout 50s scripts/graph/noeuler 0 1"],input=inputs(n),stdout=out,stderr=log)
    from generate import labelled
    with gzip.open(original("smaller/results/full-graphs.txt.gz"),'rt')as f: old=set(f.read().split())
    old.update(f'16.0000000000000000.{k:x}' for k,_,_ in labelled())
    old.update((D/'run/extra.txt').read_text().split())
    new={l.strip()for l in (D/'front/noeuler.part').read_text().splitlines(keepends=True) if l.endswith('\n')}
    print('status',proc.returncode,'old',len(new&old),'new',len(new-old))
    counter=Counter()
    for k in new-old:
        n=int(k.split('.')[-1],16)
        m=n.bit_count()//2
        a=[(n>>(16*j))&65535 for j in range(15,-1,-1)]
        T=sum((a[i]&a[j]).bit_count() for i in range(16) for j in range(i) if a[i]>>j&1)//3
        counter[T-2*m+56,m]+=1
    print(sorted(counter.items()))

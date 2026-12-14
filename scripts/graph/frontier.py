"""Generate rooted extension rows and certify every retained or excluded transition."""
from pathlib import Path
import sys
import subprocess
from extend import source, D, original, data
from stars import closed, trim


def cxx():
    front=source().split('// Abstract labelled graph expansion.')[0]
    front=front.replace('int primary=0,rest=0;', 'int primary=0,rest=0; std::array<uint8_t,16> last{};')
    front=front.replace('w.used++;','for(int i=0;i<p.n;i++)last[i]=f[i]; w.used++;')
    return front+'\n'+(D/'frontier.cpp').read_text()


def key(a,c):
    z=0
    for v in a:z=(z<<len(a))|v
    return f'{len(a)}.'+''.join(str(c>>i&1)for i in range(len(a)))+f'.{z:x}'


def rank(a):
    d=len(a)-1
    return 100*d+sum((x.bit_count()-1)**2-10*(x.bit_count()-1)for x in a[1:])//2


def raw():
    first,second,rest=data().decode().split('END\n')
    special=[key((14,13,11,7),0),key((30,29,3,3,3),0)]
    special.extend(key(a,1) for a in closed if len(a)==4)
    special.extend(key(a,0) for a in closed if len(a)==8)
    special.extend(original('reduction/results/connectivity.txt').read_text().splitlines())
    forbidden='\n'.join(special)+'\n'+second
    stars='\n'.join(key(a,1)for a in sorted(trim(5)[0],key=rank))
    return (first+'END\n'+forbidden+'END\n'+stars+'\nEND\n').encode()


if __name__=='__main__':
    if sys.argv[1]=='source':print(cxx(),end='')
    elif sys.argv[1]=='data':sys.stdout.buffer.write(raw())

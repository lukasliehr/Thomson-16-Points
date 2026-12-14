"""Profile projection checks on a fixed sample from the verified prefix."""
from pathlib import Path
import subprocess,sys
from tail import source
from subset import seed

D=Path(__file__).parent
def modified():
    s=source()
    idx=s.index('struct Search {')
    s=s[:idx]+(D/'domtest.cpp').read_text()+'\n'+s[idx:]
    s=s.replace('//SPLIT',(D/'ring.cpp').read_text())
    s=s.replace('        int need=0,may=0;', '        if((mode&64)&&!ringValid(g))return; int need=0,may=0;')
    s=s.replace('if(d==hi)g.c|=bit(i);','''if(d==hi)g.c|=bit(i);
                if((mode&256)&&d==lo&&d<hi){
                    Graph p=g; p.c|=bit(i);
                    if(db.test(p,false)){lo++; lower[i]=lo;}
                }''')
    s=s.replace('M init=g.c,must;' , 'if(!valid(g))return; M init=g.c,must;')
    s=s.replace('dom.push_back(adj);','if(!accept(g,adj))continue; dom.push_back(adj);')
    s=s.replace('dom.push_back(adj);','''if(mode&512){
                Graph p=g;p.add(adj);
                EACH(i,adj)if(g.deg(i)+1==upper[i])p.c|=bit(i);
                if(p.c!=g.c&&db.test(p,false))continue;
            }
            dom.push_back(adj);''')
    s=s.replace('assert(db.patterns.size()==13258);','assert(db.patterns.size()>5000);')
    s=s.replace('int shard=stoi(argv[1])','mode=atoi(getenv("MODE")); int shard=stoi(argv[1])')
    aux=(D/'frontier.cpp').read_text()
    aux=aux[aux.index("using Map="):aux.index("int mode=0;")]+(D/'dominate.cpp').read_text()
    s=s.replace("bool emptyPair(",aux+"\nbool emptyPair(")
    s=s.replace("if(!accept(g,adj))continue;","if(!accept(g,adj)||dominated(g,adj))continue;")
    s=s.replace("Graph g=x.p;rmin=x.rank;", "Graph g=x.p;rootvalue=valuation(g);rmin=x.rank;")
    s=s.replace("db.load_links(links);db.load(block);","db.load_links(links);db.load(block);addKnown(section());")
    return s
def summarize(path, num):
    stats=[[0]*5 for _ in range(6)]
    for row in path.read_text().splitlines():
        if row.startswith('TOTAL'):print(path.name,row, flush=True)
        if not row.split()[0].isdigit() or int(row.split()[0])>=num:continue
        for i in range(6):
            for j in range(5):stats[i][j]+=int(row.split()[7+5*i+j])
    print('16,14,13,12,11',stats[0],*stats[2:],flush=True)
def run(num, modes):
    summarize(D/'front/tail.log',num)
    if -1 in modes:
        subprocess.run(["ssh","worldstream","cd ~/Thomson-16-Points; export PATH=$HOME/N16/env/py/bin:$PATH; nice -n19 g++ -x c++ -std=c++20 -O3 -march=native - -o scripts/graph/domtest"],input=modified().encode(),check=True)
    from suffix import broad
    left,lib,roots=seed("joint",num).decode().split('END\n')
    data=('END\n'.join([left,lib,'\n'.join(broad())+'\n',roots])).encode()
    for mode in modes:
        if mode<0:continue
        path=D/f'front/dom{mode}.log'
        with (D/f'front/dom{mode}.part').open('wb')as out,path.open('wb')as log:
            r=subprocess.run(["ssh","worldstream",f"cd ~/Thomson-16-Points; export LD_LIBRARY_PATH=$HOME/N16/env/py/lib MODE={mode}; nice -n19 timeout 80s scripts/graph/domtest 0 1"],input=data,stdout=out,stderr=log)
        summarize(path,num)
        if mode>0 and (D/'front/dom0.part').exists():
            base=set((D/'front/dom0.part').read_text().split())
            keys=set((D/f'front/dom{mode}.part').read_text().split())
            print('Dropped',len(base-keys),'added',len(keys-base),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),list(map(int,sys.argv[2:])))

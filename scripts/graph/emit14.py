"""Generate C++ support for Tail.check and for Fan's local board exclusions.

Call setup once with header() written before the application data. In C++,
    string links = Tail::setup();
    auto tickets = Tail::tail(g, dom);
The 96-bit entries of tickets are little-endian (low then high). A positive
db.test(g,true) result id maps directly to a blocker slot. Tail::blocker(id)
returns its 56-bit routing. Each witness is rechecked in Lean.
"""
from pathlib import Path
import gzip
import subprocess
import sys
import re
from subset import pool
from frontier import key
from extend import original, source
from paths import ROOT
D=Path(__file__).parent

def blockers():
    rows=sorted(pool('joint'))
    assert len(rows)==7706
    return rows+[key((14,13,11,7),0),key((30,29,3,3,3),0)]

def catalogue():
    keys=[]
    for p in ['Raw','Extras']:
        content=(ROOT/f'Certificates/Graph/{p}.lean').read_text()
        for n,b in re.findall(r'\((\d+), hex% "([a-f0-9]+)"\)',content):
            v=int(b,16)
            for _ in range(int(n)):
                keys.append(v%(1<<256));v>>=256
            assert v==0
    assert len(set(keys))==len(keys)==54425
    return keys

def header():
    return (original('reduction/links.txt').read_text()+'END\n'+'\n'.join(blockers())+
            '\nEND\n'+''.join(f'16.0000000000000000.{v:x}\n'for v in catalogue())+'END\n').encode()

def preamble():
    s=source()
    s=s[:s.index('int main(int argc')]
    s=s.replace('int primary=0,rest=0;', 'int primary=0,rest=0;std::array<uint8_t,16> last{};')
    s=s.replace('w.used++;','for(int i=0;i<p.n;i++)last[i]=f[i]; w.used++;')
    s=s.replace('void canon(const Graph &g', 'std::array<uint8_t,16> canonicalOrder;\nvoid canon(const Graph &g')
    s=s.replace('if(a<best)best=a;', 'if(a<best){best=a;for(int l=0;l<16;l++)canonicalOrder[l]=order[l];}')
    assert 'canonicalOrder[l]' in s and 'last[i]=f[i]' in s
    return s+'\n'+(D/'network.hpp').read_text().replace('#pragma once','')+'\n'+(D/'end14.hpp').read_text()

def trial(num=0):
    driver=r"""
int main(){
    Tail::setup();
    Graph g;g.n=14;
    int rank;
    while(cin>>rank){
        cin>>g.c;
        for(int i=0;i<14;++i)cin>>g.a[i];
        char colon;cin>>colon;assert(colon==':');
        string rest;getline(cin,rest);istringstream input(rest);
        vector<M> dom;M a;
        while(input>>a)dom.push_back(a);
        auto cards=Tail::tail(g,dom);
        uint32_t count=cards.size();
        cout.write(reinterpret_cast<const char*>(&count),4);
        for(const auto&t:cards)t.write(cout);
    }
    cerr<<"tasks "<<Tail::tasks<<" probes "<<Tail::probes<<" issued "<<Tail::issued<<" terminal "<<Tail::terminal<<" sec "<<clock()/1e6<<"\n";
}
"""
    raw=gzip.open(D/'front/m14.gz','rb').read()
    if num:raw=b''.join(raw.splitlines(keepends=True)[:num])
    subprocess.run(["ssh","worldstream","cd ~/Thomson-16-Points; export PATH=$HOME/N16/env/py/bin:$PATH; nice -n19 g++ -x c++ -std=c++20 -O3 -march=native - -o scripts/graph/emit14"],input=(preamble()+driver).encode(),check=True)
    p=subprocess.run(["ssh","worldstream","cd ~/Thomson-16-Points; export LD_LIBRARY_PATH=$HOME/N16/env/py/lib; nice -n19 scripts/graph/emit14"],input=header()+raw,stdout=subprocess.PIPE,check=True)
    with gzip.open(D/'front/emit14.gz','wb')as f:f.write(p.stdout)
if __name__=='__main__':trial(*map(int,sys.argv[1:]))

"""Experimental continuation of the twenty-seven-thousand rooted states."""
from pathlib import Path
import random,sys,subprocess
from compress import read,here
from frontier import key
from extend import data,source
from nocut import source as no_cut_source


def broad():
    out=[]
    for group in read(here/'front/trace11.gz'):
        for rows in group['layers'].values():
            for a,c,w in rows:
                if not w:
                    assert len(a)==11 and c&1
                    out.append(key(a,c))
    assert len(out)==27924
    return out


def inputs(k,offset=0):
    left,middle,_=data().decode().split('END\n')
    roots=broad()
    random.Random(1601).shuffle(roots)
    return (left+'END\n'+middle+'END\n'+'\n'.join(roots[offset:offset+k])+'\n').encode()


def modified():
    s=no_cut_source().replace('assert(cin.eof() && n==5733);','assert(cin.eof());')
    s=s.replace('EACH(i,g.c)r=min(r,getrank(g,i));','r=getrank(g,0);')
    s=s.replace('EACH(i,g.c)if(getrank(g,i)==rmin)roots|=bit(i);','roots=1;')
    s=s.replace('uint64_t visits=0,leaves=0,kept=0;','''uint64_t visits=0,leaves=0,kept=0;
    uint64_t stats[6][5]={};''')
    s=s.replace('M init=g.c,must;','++stats[s][0]; M init=g.c,must;')
    s=s.replace('if(!s){','++stats[s][1]; if(!s){')
    s=s.replace('if(cnt(must)>6)return;','++stats[s][2];if(cnt(must)>6)return;')
    s=s.replace('if(!seen)return;', 'stats[s][3]+=dom.size();if(!seen)return;')
    s=s.replace('if(lower[w]==g.deg(w)', 'stats[s][4]+=count[w];if(lower[w]==g.deg(w)')
    s=s.replace('<<fullcount<<" "<<clock()/1e6<<"\\n";','''<<fullcount<<" "<<clock()/1e6;
            for(int i=0;i<6;i++)for(auto x:s.stats[i])cerr<<" "<<x;
            cerr<<"\\n";''')
    return s


if __name__=="__main__":
    if sys.argv[1]=='source':print(modified(),end='')
    elif sys.argv[1]=='data':sys.stdout.buffer.write(inputs(int(sys.argv[2])))

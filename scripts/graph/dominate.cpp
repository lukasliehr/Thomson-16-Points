struct SeedOption{M closed;int64_t score;};
unordered_map<Key,vector<SeedOption>,Hash> known;
int64_t valuation(const Graph&g){
    int m=0,rough=0,t=0;
    for(int i=0;i<11;i++){m+=g.deg(i);rough+=g.deg(i)*g.deg(i); t+=triangle_count(g,i);}
    long long val=0;
    switch((mode>>11)&7){
    case 0:val=m*100000+rough*100+t;break;
    case 1:val=m*100000-rough*100+t;break;
    case 2:val=-m*100000+rough*100+t;break;
    case 3:val=-m*100000-rough*100+t;break;
    case 4:val=t*100000+m*100+rough;break;
    case 5:val=-t*100000+m*100+rough;break;
    case 6:val=t*100000-m*100+rough;break;
    case 7:val=rough*100000+m*100+t;break;
    }
    return val*32+cnt(g.c);
}
int64_t rootvalue;
Normal reduced(const Graph&g){
    int colors[16]={};
    for(int i=1;i<g.n;i++)colors[i]=1;
    Normal out{};out.state.a.fill(65535);
    sort_labels(g,colors,out);return out;
}
void addKnown(const string& chunk){
    if(!(mode&1024))return;
    istringstream input(chunk);string key;
    while(input>>key){
        Graph g(key);auto z=reduced(g);
        known[z.state.a].push_back({M(z.state.c),valuation(g)});
    }
}
bool dominated(const Graph&g,M m){
    if(g.n!=11||!(mode&1024))return false;
    EACH(i,g.all()&~(g.c|bit(0))){
        Graph p=g;
        if(g.a[i]&g.c)continue;
        M a=m&~bit(i);
        EACH(j,g.a[i])p.a[j]^=bit(i);
        p.a[i]=a;EACH(j,a)p.a[j]|=bit(i);
        if(valuation(p)<=rootvalue)continue;
        auto z=reduced(p);
        if(auto it=known.find(z.state.a);it!=known.end())for(auto &[c,v]:it->second){
            if((c&~z.state.c)==0&&v>rootvalue)return true;
        }
    }
    return false;
}

// Emit rows with explicit witness maps. No correctness relies on the
// canonicalizer: every relabelling is checked in the generated theorem.
using M=Mask;
using Map=array<uint8_t,16>;
struct State {
    int n,c;
    Key a;
    bool operator==(const State&)const=default;
};
struct SH {
    size_t operator()(const State&g)const {return Hash{}(g.a)*131071u+uint32_t(g.c);}
};
struct Normal {
    State state;
    Map order;
};
void sort_labels(const Graph&g,int *colors,Normal &out){
    int c[16],p[16];
    copy(colors,colors+g.n,c);iota(p,p+g.n,0);
    int groups=0;
    while(true){
        uint64_t sig[16]={};
        for(int i=0;i<g.n;i++){
            sig[i]=uint64_t(c[i])<<48;
            EACH(j,g.a[i])sig[i]+=1ull<<(3*c[j]);
        }
        sort(p,p+g.n,[&](int i,int j){return sig[i]<sig[j];});
        int t=0;
        for(int j=0;j<g.n;j++){
            if(!j||sig[p[j]]!=sig[p[j-1]])++t;
            c[p[j]]=t-1;
        }
        if(t==g.n){
            Key a={};
            for(int j=0;j<g.n;j++)EACH(i,g.a[p[j]])a[j]|=bit(c[i]);
            if(a<out.state.a){
                out.state.a=a;out.state.n=g.n;out.state.c=0;
                for(int j=0;j<g.n;j++){
                    out.order[j]=p[j];
                    if(g.c&bit(p[j]))out.state.c|=bit(j);
                }
            }
            return;
        }
        if(groups==t)break;
        groups=t;
    }
    int start=-1,len=17;
    for(int j=0;j<g.n;) {
        int l=j+1;
        while(l<g.n && c[p[j]]==c[p[l]])++l;
        if(l-j>1 && l-j<len)start=j,len=l-j;
        j=l;
    }
    assert(start>=0);
    for(int k=start;k<start+len;k++){
        int next[16];int x=p[k];
        for(int i=0;i<g.n;i++)next[i]=c[i]+(c[i]>=c[x] && i!=x);
        sort_labels(g,next,out);
    }
}
int mode=0;
Normal normalize(const Graph&g){
    int colors[16]={};
    M op=g.all()^g.c;
    int score[16]={},best=INT_MIN;
    int dist[16]={};
    for(int i=1;i<g.n;i++)dist[i]=30;
    for(int l=1;l<g.n;l++)for(int i=0;i<g.n;i++)
        EACH(j,g.a[i])dist[i]=min(dist[i],dist[j]+1);
    EACH(i,op){
        int d=g.deg(i),near=cnt(g.a[i]&g.c);
        score[i]=(mode==1?-100*dist[i]+10*near+d:
            mode==2?10*d+near:
            mode==3?-100*dist[i]+10*near-d:
            mode==4?10*near-d:10*near+d);
        if(d==6)score[i]=200;
        best=max(score[i],best);
    }
    for(int i=1;i<g.n;i++)colors[i]=(g.c&bit(i))?3:(score[i]==best?1:2);
    Normal out{};out.state.a.fill(65535);
    sort_labels(g,colors,out);
    assert(out.order[0]==0);
    assert(!op || !(out.state.c&2));
    return out;
}
string section(){
    string s,out;
    while(getline(cin,s)&&s!="END")out+=s+"\n";
    return out;
}
uint64_t packed(const Map& f,int n){
    uint64_t z=0;
    for(int i=0;i<n;i++)z|=uint64_t(f[i])<<(4*i);
    return z;
}
void printGraph(const Graph& g){
    cout<<g.n<<" "<<g.c;
    for(int i=0;i<g.n;i++)cout<<" "<<g.a[i];
}
int main(int argc,char**argv){
    int limit=stoi(argv[1]);mode=stoi(argv[2]);int emit=stoi(argv[3]);
    string links=section(),forbidden=section(),stars=section();
    istringstream input(stars);
    string key,earlier;
    int id=0;
    while(input>>key) {
        Graph root(key);
        if(argc>4 && id!=stoi(argv[4])){++id;earlier+=key+"\n";continue;}
        db=StarIndex<Graph>();
        db.load_links(links);db.load(earlier+forbidden);
        if(emit)cout<<"S "<<id<<" "<<key<<"\n";
        vector<Graph> layer{root};
        int t=root.n+1;
        uint64_t calls=0,terminal=0,blocked=0,tooSmall=0;
        while(!layer.empty()){
            vector<Graph> next;
            unordered_map<State,int,SH> indexes;
            if(emit)cout<<"L "<<t<<" "<<layer.size()<<"\n";
            for(const auto&g:layer){
                if(emit)printGraph(g);
                if(g.n>=limit || g.c==g.all()){
                    terminal++;
                    if(g.n<limit)++tooSmall;
                    if(emit)cout<<" E\n";
                    continue;
                }
                M options=g.all()^g.c;
                assert(options&2);
                for(int step=0;;) {
                    M m=step==0?0:(step|2);
                    Graph a=g;
                    if(step==0)a.c|=2;
                    else a.add(m);
                    ++calls;
                    if(int idx=db.test(a,true)){
                        ++blocked;
                        if(emit)cout<<" "<<-idx<<" "<<packed(db.last,db.patterns[idx].g.n);
                    }else{
                        auto z=normalize(a);
                        auto [it,ins]=indexes.try_emplace(z.state,next.size());
                        if(ins){
                            Graph b;b.n=a.n;b.c=z.state.c;
                            for(int j=0;j<a.n;j++)b.a[j]=z.state.a[j];
                            next.push_back(b);
                        }
                        if(emit)cout<<" "<<it->second<<" "<<packed(z.order,a.n);
                    }
                    if(!step)step=2;
                    else{
                        M p=(step&~2u),opt=options^2;
                        if(p==opt)break;
                        step=((p-opt)&opt)|2;
                    }
                }
                if(emit)cout<<"\n";
            }
            layer=move(next);++t;
            if(calls>5000000)abort();
        }
        int used=0;
        for(int i=1;i<int(db.patterns.size());i++)if(db.patterns[i].used){
            used++;
            if(emit)cout<<"B "<<i<<" "<<db.patterns[i].key<<"\n";
        }
        cerr<<id<<" "<<key<<" "<<calls<<" "<<blocked<<" "<<used<<" "<<terminal<<" "<<tooSmall<<" "<<clock()/1e6<<"\n";
        earlier+=key+"\n";++id;
    }
}

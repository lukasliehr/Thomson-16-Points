// Abstract labelled graph expansion. No embedding or crossing assumption in the search.
// The driver prepends graph and pattern utilities.
struct Item { Graph p; int rank; string key; int id; };
using U64=uint64_t;
struct Rule {
    M degrees=0;
    int lower=99,upper=-1;
    U64 next=0;
};
vector<Rule> table[7];
int getrank(const Graph& g,int i) {
    int t=200*g.deg(i);
    EACH(j,g.a[i]){int k=cnt(g.a[i]&g.a[j]);t+=k*k-10*k;}
    return t/2;
}
int triangle_count(const Graph& g,int i) {
    int t=0;
    EACH(j,g.a[i])t+=cnt(g.a[i]&g.a[j]);
    return t/2;
}
int code(const Graph& g,M b,M c) {
    M row=0;int shift=0,r=0;
    EACH(i,b){row|=pack(g.a[i]&low(i),b)<<shift;shift+=r++;}
    return row|(pack(c,b)<<shift);
}
void rules(const string& links,int rmin){
    for(int k=0;k<=6;k++)table[k].assign(bit(k*(k+1)/2),Rule());
    istringstream in(links);string line;
    while(getline(in,line)){
        Graph g(line.substr(0,line.find(' ')));
        int D=g.n-1;
        if(D<4 || D>6 || has_four(g))continue;
        int center=first(g.c); bool valid=true;
        EACH(i,g.a[center])if(g.deg(i)>3)valid=false;
        if(!valid || getrank(g,center)<rmin)continue;
        int cost=3*D-triangle_count(g,center);
        int p[6]={0,1,2,3,4,5};
        do {
            M row=0,past=0;
            for(int d=0;d<=D;d++) {
                M rest=g.a[center]^past,may=0,more=0;
                for(int j=0;j<d;j++) {
                    if(!(g.a[p[j]]&rest))may|=bit(j);
                    if(d<D && (g.a[p[d]]&bit(p[j])))more|=bit(j);
                }
                for(M z=may;;z=(z-1)&may){
                    auto &e=table[d][row|(z<<(d*(d-1)/2))];
                    e.degrees|=bit(D);
                    e.lower=min(e.lower,cost);
                    e.upper=max(e.upper,cost);
                    if(d<D)e.next|=1ull<<more;
                    if(!z)break;
                }
                if(d==D)break;
                row|=more<<(d*(d-1)/2);
                past|=bit(p[d]);
            }
        }while(next_permutation(p,p+D));
    }
}
static const int allowed[2][7]={{9,8,7,7,6,5,4},{-1,6,6,5,4,-1,-1}};
unordered_map<Key,int,Hash> memo;
size_t fullcount=0;
int status(const Graph &g){
    Key key;key.fill(65535);
    M colors[16];
    for(int i=0;i<16;i++)colors[i]=g.deg(i);
    canon(g,colors,key);
    if(auto it=memo.find(key);it!=memo.end())return it->second;
    if(db.test(g,true) || !connected4(g))return memo[key]=0;
    cout<<"16.0000000000000000."<<setfill('0')<<hex<<key[0];
    for(int i=1;i<16;i++)cout<<setw(4)<<key[i];
    cout<<dec<<"\n";
    ++fullcount;
    return memo[key]=1;
}

struct Search {
    int rmin,mind;M roots=0;
    uint64_t visits=0,leaves=0,kept=0;
    void rec(Graph &g,const vector<M>& parent,int w=-1,int base=0,M prev=0,bool newvertex=false) {
        ++visits;
        int n=g.n,s=16-n;
        int upper[16],lower[16]; Rule *links[16];
        M init=g.c,must;
        while(true){
            M old=g.c; must=0;
            int extra_deg=0,twice=0,mincost=s*2*mind,maxcost=s*14;
            int fours=0;
            for(int i=0;i<n;++i) {
                M a=g.a[i]; int d=cnt(a);
                if(d>6)return;
                twice+=d;
                if(g.c&bit(i)){
                    upper[i]=lower[i]=d;
                    int cost=3*d-triangle_count(g,i);
                    mincost+=cost;maxcost+=cost;
                    fours+=d==4;continue;
                }
                auto& r=table[d][code(g,a,g.c)];links[i]=&r;
                M ds=r.degrees&low(min(7,d+s+1));
                if(!ds)return;
                int lo=first(ds),hi=31-countl_zero(ds);
                upper[i]=hi;lower[i]=lo;
                mincost+=r.lower;maxcost+=r.upper;
                if(d==hi)g.c|=bit(i);
                if(d<lo && d+s==lo)must|=bit(i);
                fours+=hi==4;
                extra_deg+=hi-d;
            }
            if(fours>9 || twice>84 || twice+min(extra_deg+6*s,2*extra_deg+s*(s-1))<72)return;
            if(mincost>168 || maxcost<165 || (mincost>165&&maxcost<168))return;
            if(s && cnt(g.all()^g.c)<4)return;
            if(old==g.c)break;
        }
        int need=0,may=0;
        EACH(i,g.c){
            int r=getrank(g,i);
            if(r<rmin)return;
            if(r==rmin){
                int lo=0,hi=0;
                EACH(j,g.a[i])lo+=lower[j],hi+=upper[j];
                need=max(need,lo);
                if(roots&bit(i))may=max(may,hi);
            }
        }
        if(need>may)return;
        if(!s){
            int m=0,t=0,fours=0;
            for(int i=0;i<16;i++)m+=g.deg(i),t+=triangle_count(g,i),fours+=g.deg(i)==4;
            int H=t/3-m+56;
            if(H<0||H>1||fours>allowed[H][m/2-36])return;
            ++leaves;
            if(db.test(g,false))return;
            kept+=status(g);
            return;
        }
        if((!newvertex || init!=g.c) && db.test(g,false))return;
        if(cnt(must)>6)return;
        M open=g.all()^g.c,seen=0,joint=open;
        vector<M> dom;
        dom.reserve(2*parent.size());
        int count[16]={};
        const M step=bit(n-newvertex);
        for(M b:parent)for(M adj=b;adj<bit(n);adj+=step){
            int d=cnt(adj);
            if((adj&g.c)||(adj&must)!=must||d>6||d+s-1<mind)continue;
            if(w>=0&&(adj&bit(w))&&(adj&low(base))>prev)continue;
            bool ok=true;
            EACH(i,adj)if(!(links[i]->next>>pack(adj,g.a[i])&1)){ok=false;break;}
            if(!ok||!(table[d][code(g,adj,0)].degrees&low(min(7,d+s))))continue;
            dom.push_back(adj);seen|=adj;joint&=adj;
            EACH(i,adj)count[i]++;
        }
        if(cnt(seen)<4)return;
        if(s==1){
            for(M b:dom){Graph p=g;p.add(b);rec(p,dom);}
            return;
        }
        if(w<0 || (g.c&bit(w))){
            int best=INT_MAX;
            EACH(i,open){
                if(!count[i]&&lower[i]>g.deg(i))return;
                int val=count[i]*10-cnt(g.a[i]&g.c)-g.deg(i);
                if(best>val)best=val,w=i;
            }
            base=n;
        }
        if(lower[w]==g.deg(w)&&!(joint&bit(w))){
            Graph p=g;p.c|=bit(w);rec(p,dom);
            
        }
        for(M b:dom)if(b&bit(w)){
            Graph p=g;p.add(b);rec(p,dom,w,base,b&low(base),true);
            
        }
    }
    void run(Item &x) {
        Graph g=x.p;rmin=x.rank;mind=rmin/100+1;
        if(has_four(g)||db.test(g,true))return;
        EACH(i,g.c)if(getrank(g,i)==rmin)roots|=bit(i);
        vector<M> domain;
        M op=g.all()^g.c;
        for(M b=op;;b=(b-1)&op){
            if(cnt(b)<=6 && table[cnt(b)][code(g,b,0)].degrees){
                g.add(b);
                if(!db.test(g,false))domain.push_back(b);
                g.pop();
            }
            if(!b)break;
        }
        rec(g,domain);
    }
};
string section(){
    string s,out;
    while(getline(cin,s)&&s!="END")out+=s+"\n";
    return out;
}
int main(int argc,char **argv){
    assert(argc==3);
    int shard=stoi(argv[1]),workers=stoi(argv[2]);
    assert(shard>=0 && shard<workers);
    string links=section(),block=section();
    db.load_links(links);db.load(block);
    assert(db.patterns.size()==13258);
    map<int,vector<Item>> items;
    string k;int n=0,assigned=0;
    while(cin>>k){
        if((n++)%workers!=shard)continue;
        assigned++;
        Graph g(k);int r=999;
        assert(g.n==11 && g.c);
        EACH(i,g.c)r=min(r,getrank(g,i));
        if(!has_four(g))items[r].push_back({g,r,k,n-1});
    }
    assert(cin.eof() && n==5733);
    int done=0;
    Count v=0,l=0,kp=0;
    for(auto& [rank,group]:items){
        rules(links,rank);
        for(auto& x:group){
            Search s;s.run(x);
            ++done;v+=s.visits;l+=s.leaves;kp+=s.kept;
            cerr<<x.id<<" "<<rank<<" "<<s.visits<<" "<<s.leaves<<" "<<s.kept<<" "<<fullcount<<" "<<clock()/1e6<<"\n";
        }
    }
    int distinct=0;
    for(auto &p:db.patterns)if(p.used){cerr<<"W "<<p.key<<" "<<p.used<<"\n";distinct++;}
    cerr<<"TOTAL "<<assigned<<" "<<done<<" "<<v<<" "<<l<<" "<<kp<<" "<<fullcount<<" "<<distinct<<" "<<clock()/1e6<<"\n";
    cout.flush();
    if(!cout)abort();
}

// Build untrusted witnesses for N16.Graph.Fan.verify. The inputs, choice
// of vertex and search strategy have no role in the Lean soundness proof.
using big = __uint128_t;
struct Builder {
  int rank=0,mode=0;
  bool emit=false, skipTail=false;
  unsigned long long visits[16]{}, terms=0, blanks=0, forced=0, filters=0,
     impossible=0, blocked=0, special=0, rowdel=0, baddel=0, rawdel=0,
     split=0, close=0, projected=0, tickets=0;
  int maximum=0;
  void write(big x,int bytes)const{
    if(emit)cout.write(reinterpret_cast<const char*>(&x),bytes);
  }
  void cmd(int i)const{write(i,1);}
  big obstruction(int id)const{return (big(id)<<56)|Tail::blocker(id);}
  int rindex()const{
    switch(rank){case 368:return 0;case 375:return 1;case 382:return 2;
      case 383:return 3;case 391:return 4;case 460:return 5;}
    abort();
  }
  // Existing closure bits are sound hypotheses. Update all rows
  // simultaneously, precisely as in the verified one-step check.
  struct Rules {
    int l[16]{},h[16]{};
    Rule* entry[16]{};
    M full=0, must=0;
  };
  bool prepare(const Graph&g, Rules&z) const{
    const int left=16-g.n;
    int a=left*(rank==460?10:8), b=14*left;
    int hi=0,twice=0,fours=0;
    for(int i=0;i<g.n;i++){
      M m=g.a[i]; int d=cnt(m);
      if(d>6)return false;
      auto &k=table[d][code(g,m,g.c)];
      z.entry[i]=&k;
      M degrees=k.degrees&((g.c&bit(i))?bit(d):low(min(7,d+left+1)));
      if(!degrees)return false;
      z.l[i]=first(degrees); z.h[i]=31-countl_zero(degrees);
      if(z.h[i]==d){
        z.full|=bit(i);
        int cost=3*d-triangle_count(g,i);
        a+=cost;b+=cost;
      }else{a+=k.lower;b+=k.upper;}
      if(z.l[i]==d+left)z.must|=bit(i);
      hi+=z.h[i];twice+=d;fours+=z.h[i]==4;
    }
    if(twice>84||hi+6*left<72||2*hi+left*(left-1)<72+twice||fours>9)return false;
    if(!((a<=165&&b>=165)||(a<=168&&b>=168)))return false;
    if(z.full&1) {
      int upper=0;EACH(j,g.a[0])upper+=z.h[j];
      EACH(i,z.full)if(getrank(g,i)==rank){
        int lower=0;EACH(j,g.a[i])lower+=z.l[j];
        if(lower>upper)return false;
      }
    }
    return true;
  }
  void rec(Graph g,vector<M> raw, int prev=-1){
    const int n=g.n;
    visits[n]++;
    Rules r;
    for(;;){
      if(!prepare(g,r)){impossible++;cmd(0);return;}
      if(g.c==r.full)break;
      assert(!(g.c&~r.full));
      g.c=r.full;
      cmd(4);forced++;
      r=Rules();
    }
    if(auto w=linktable::invalidNow(g)){
      cmd(2); write(w,3);special++;return;
    }
    if(auto id=db.test(g,n<=12 || (mode&4))){
      cmd(1);write(obstruction(id),9);blocked++;return;
    }
    cmd(5);filters++;
    vector<M> dom;
    vector<big> prune;
    int incidence[16]={};
    for(M m:raw){
      int d=cnt(m);
      if((m&g.c)||(m&r.must)!=r.must||d>6||d<n-11)continue;
      bool ok=true;
      EACH(i,m)if(!(r.entry[i]->next>>pack(m,g.a[i])&1)){ok=false;break;}
      if(!ok)continue;
      if(n<14){
        M ds=table[d][code(g,m,0)].degrees&low(min(7,d+16-n));
        if(!ds){
          prune.push_back(m);rawdel++;continue;
        }
        if(auto w=linktable::invalid(g,m)){
          prune.push_back((big(w)<<14)|m);rowdel++;continue;
        }
        if(mode&bit(n-11)){
          Graph p=g;p.add(m);
          if(int id=db.test(p,true)){
            prune.push_back((obstruction(id)<<14)|m);
            baddel++;continue;
          }
        }
      }
      dom.push_back(m);
      EACH(i,m)incidence[i]++;
    }
    if(!prune.empty()){
      cmd(6);write(prune.size(),2);
      for(big q:prune)write(q,11);
    }
    if(dom.empty()){cmd(3);blanks++;return;}
    if(n==14){
      terms++;projected+=dom.size();
      maximum=max(maximum,int(dom.size()));
      if(skipTail)return;
      auto proofs=Tail::tail(g,dom);
      tickets+=proofs.size();
      cmd(9);
      write(dom.size(),2);for(auto m:dom)write(m,2);
      write(proofs.size(),4);if(emit)for(auto &u:proofs)u.write(cout);
      return;
    }
    M open=g.all()^g.c;
    if(!open){
      assert(n==11&&dom.size()==1&&dom[0]==0);
      cmd(10);g.add(0);rec(g,{0,bit(11)});return;
    }
    int w=-1,score=INT_MAX;
    EACH(i,open) {
      int v=incidence[i]*20-g.deg(i)-cnt(g.a[i]&g.c);
      if(prev==int(i))v-=2;
      if(v<score){w=i;score=v;}
    }
    vector<M> list;
    for(M m:dom)if(m&bit(w))list.push_back(m);
    sort(list.begin(),list.end(),greater<>());
    for(M m:list){
      cmd(8);write(w,1);write(m,2);split++;
      vector<M> child;
      for(M u:dom){child.push_back(u);child.push_back(u|bit(n));}
      Graph p=g;p.add(m);
      rec(p,std::move(child),w);
      dom.erase(find(dom.begin(),dom.end(),m));
    }
    cmd(7);write(w,1);close++;
    g.c|=bit(w);
    rec(g,std::move(dom));
  }
  void run(const Graph&g){
    rank=getrank(g,0);
    vector<M> raw;
    M open=g.all()^g.c;
    for(M m=open;;m=(m-1)&open){if(cnt(m)<=6)raw.push_back(m);if(!m)break;}
    rec(g,std::move(raw));
  }
};
int main(int argc,char**argv){
  string links=Tail::setup();
  int rmin=-1;
  int mode=stoi(argv[1]);
  int output=stoi(argv[2]);
  int i;string k;
  int jobs=0;
  while(cin>>i>>k){
    Graph g(k);
    int r=getrank(g,0);
    if(r!=rmin){rules(links,r);rmin=r;}
    Builder b;
    b.mode=mode;b.emit=output==1;b.skipTail=output==2;
    auto write=[&](uint32_t x){cout.write(reinterpret_cast<const char*>(&x),4);};
    if(b.emit)write(i);
    b.run(g);
    cerr<<i<<" "<<b.rindex();
    for(int n=11;n<=14;n++)cerr<<" "<<b.visits[n];
    cerr<<" "<<b.terms<<" "<<b.projected<<" "<<b.tickets<<" "<<b.maximum<<" "<<b.impossible
        <<" "<<b.blocked<<" "<<b.special<<" "<<b.blanks<<" "<<b.forced<<" "<<b.filters
        <<" "<<b.rowdel<<" "<<b.baddel<<" "<<b.rawdel<<" "<<b.split<<" "<<b.close<<"\n";
    jobs++;
  }
  cerr<<"TOTAL "<<jobs<<" "<<Tail::tasks<<" "<<Tail::issued<<" "<<Tail::terminal<<" "<<clock()/1e6<<"\n";
}

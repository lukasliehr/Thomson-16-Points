#include <bits/stdc++.h>
using namespace std;
using mask=uint32_t;
int pc(mask x){return __builtin_popcount(x);}
int ctz(mask x){return __builtin_ctz(x);}
mask bit(int i){return 1u<<i;}
#define FOREACH(i, m) for(mask _##i=(m), i; _##i && ((i=ctz(_##i)),true); _##i&=_##i-1)
struct Graph{
 int n=0;mask c=0,a[16]={};
 mask all()const{return bit(n)-1;}
 int deg(int v)const{return pc(a[v]);}

};
mask answer[16];
struct Node{
 vector<pair<int,int>> child;
 int leaf=0;
};
std::vector<std::array<int,16>> orders;
struct Trie{
 vector<Node> nodes{1};
 void put(const Graph& g,int id){
   int v=0;
   mask used=0;int vs[16];
   for(int t=0;t<g.n;t++){
     int best=-1,h=-1;
     FOREACH(i,g.all()^used){
       int val=pc(g.a[i]&used)*100+(bool(g.c&bit(i))?150:0)+10*pc(g.a[i]&g.c&~used)+g.deg(i);

       if(val>best)best=val,h=i;
     }
     int key=0;
     for(int s=0;s<t;s++) if(g.a[h]&bit(vs[s]))key|=bit(s);
     if(g.c&bit(h))key|=((g.deg(h)+1)<<16);
     int w=0;
     for(auto [k,j]:nodes[v].child) if(k==key)w=j;
     if(!w) {w=nodes.size();nodes[v].child.emplace_back(key,w);nodes.emplace_back();}
     v=w;
     vs[t]=h;used|=bit(h);
   }
   nodes[v].leaf=id;
   if(int(orders.size())<=id) orders.resize(id+1);
   for(int t=0;t<g.n;t++) orders[id][vs[t]]=t;
 }
 void order(){
   for(auto &node:nodes)sort(node.child.begin(),node.child.end(),[](auto p,auto q){
     int x=p.first,y=q.first;
     return (pc(x&65535)+100*(x>>16))>(pc(y&65535)+100*(y>>16));});
 }
 struct record{
   const Graph& g;
   mask deg[17]={}, images[16]={};
   const Node* nodes;
   record(const Graph&g,const Trie&tr):g(g),nodes(tr.nodes.data()){
     FOREACH(i,g.c)deg[g.deg(i)+1]|=bit(i);
     deg[0]=g.all();
   }
   int match(int u,int t,mask left){
     if(nodes[u].leaf){std::copy(images,images+t,answer);return nodes[u].leaf;}
     if(!left)return 0;
     for(auto [k,j]:nodes[u].child){
       mask allowed=left&deg[k>>16];
       if(!allowed)continue;
       mask pos=k&65535,neg=(bit(t)-1)^pos;
       FOREACH(b,pos)allowed&=g.a[images[b]];
       if(!allowed)continue;
       FOREACH(b,neg)allowed&=~g.a[images[b]];
       FOREACH(b,allowed){
         images[t]=b;
         if(int result=match(j,t+1,left^bit(b)))return result;
       }
     }
     return 0;
   }
 };
 int test(const Graph& g)const{
    record rec(g,*this);
    return rec.match(0,0,g.all());
 }
};
// This code is a search accelerator only. Python checks the full witness.
// A missed match adds work or leaves a pattern in the frontier.
Trie trie;
extern "C" void insert(int n, int c, const int* a, int id){
 Graph g;
 g.n=n;g.c=c;
 for(int i=0;i<n;++i)g.a[i]=a[i];
 trie.put(g,id);
}
extern "C" void ready(){trie.order();}
extern "C" int match(int n,int c,const int* a,int* img){
 Graph g;g.n=n;g.c=c;
 for(int i=0;i<n;++i)g.a[i]=a[i];
 int result=trie.test(g);
 if(result)for(int i=0;i<n;i++)img[i]=answer[orders[result][i]];
 return result;
}

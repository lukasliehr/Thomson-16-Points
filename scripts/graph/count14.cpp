struct Option { M a; int d,p,rank,lo; U64 row; };
int main(){
 vector<uint64_t> cts(16);
 string links=section(); rules(links,0);
 int rank;
 while(cin>>rank){
    Graph g;g.n=14;cin>>g.c;
    M deg2=0,deg3=0,deg4=0,deg5=0,deg6=0;
    for(int i=0;i<14;i++){
        cin>>g.a[i]; M u=bit(i);
        switch(cnt(g.a[i])){
        case 2:deg2|=u;break;
        case 3:deg3|=u;break;
        case 4:deg4|=u;break;
        case 5:deg5|=u;break;
        case 6:deg6|=u;break;
        default:abort();
        }
    }
    int t=0,m=0;
    EACH(i,g.all())t+=triangle_count(g,i),m+=g.deg(i);
    m/=2;t/=3; int H0=t-2*m+56;
    char sep;cin>>sep;assert(sep==':');
    string rest;getline(cin,rest);istringstream input(rest);
    M a;vector<Option> dom;
    while(input>>a){
        int k=cnt(a),e=0;
        EACH(i,a)e+=cnt(a&g.a[i]&low(i));
        auto& z=table[k][code(g,a,0)];
        dom.push_back({a,k,2*k-e,0,int(z.degrees),z.last});
    }
    cts[0]++;
    bool seen[16]={};
    for(auto u:dom)for(auto v:dom)if(u.a<=v.a){
      for(int q=0;q<2;q++){
        cts[1]++;
        M a=u.a,b=v.a;
        if(!((bit(u.d+q)&u.lo)&&(bit(v.d+q)&v.lo)))continue;
        cts[2]++;
        if((deg3&~(a|b))||(deg5&a&b))continue;
        cts[3]++;
        int M0=m+u.d+v.d+q;
        if(M0<36||M0>42)continue;
        int ncommon=q?cnt(a&b):0;
        if(ncommon>2)continue;
        int H=H0-u.p-v.p-2*q+ncommon;
        if(H<0||H>1)continue;
        int n4=cnt(deg2)+cnt(deg3&(a^b))+cnt(deg4&~(a|b))+(u.d+q==4)+(v.d+q==4);
        if(n4>allowed[H][M0-36])continue;
        cts[4]++;seen[4]=true;
        if(q&&(!((u.row>>pack(b,a))&1)||!((v.row>>pack(a,b))&1)))continue;
        cts[5]++;seen[5]=true;
        g.add(a);g.add(b|(q?bit(14):0));
        bool ok=true;
        EACH(i,g.all()){
           int d=g.deg(i);
           if(!(table[d][code(g,g.a[i],0)].degrees&bit(d))){ok=false;break;}
        }
        if(ok){cts[6]++;seen[6]=true;}
        if(ok)EACH(i,g.all())if(getrank(g,i)<rank){ok=false;break;}
        if(ok){cts[7]++;seen[7]=true;}
        g.pop();g.pop();
      }
    }
    for(int j=4;j<=7;j++)cts[j+4]+=seen[j];
 }
 for(auto x:cts)cout<<x<<" ";
 cout<<"\n";
}

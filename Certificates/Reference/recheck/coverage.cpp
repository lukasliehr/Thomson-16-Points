// Verify an explicit full isomorphism or induced closed pattern on every
// independently generated input. The match() helper is only a proposal
// engine. Validity does not require trusting its search order or any hash.
#include <cstdint>
#include <array>
#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
#include <bit>
#include <unordered_map>
#include <vector>
#include <sstream>
using namespace std;
#ifdef NDEBUG
#error assertions required
#endif
extern "C" void insert(int,int,const int*,int);
extern "C" void ready();
extern "C" int match(int,int,const int*,int*);
using Rows=array<int,16>;
struct Key{
    int n=16,closed=0;
    Rows rows{};
    explicit Key()=default;
    explicit Key(const string& s){
        auto x=s.find('.'),y=s.find('.',x+1);
        n=stoi(s.substr(0,x));
        assert(n>0&&n<=16&&y==x+1+n);
        for(int i=0;i<n;++i){
            char z=s[x+1+i];
            assert(z=='0'||z=='1'); closed|=(z-'0')<<i;
        }
        // Read the hexadecimal adjacency integer from the high end.
        int pos=n*n-int(s.size()-1-y)*4;
        for(char z:s.substr(y+1)){
            int val=z>='a'?z-'a'+10:z-'0';
            assert(val>=0&&val<16);
            for(int j=3;j>=0;--j,++pos)if(val&(1<<j)){
                assert(0<=pos&&pos<n*n);
                rows[pos/n]|=1<<(n-1-pos%n);
            }
        }
        assert(pos==n*n);
        for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
            assert(edge(i,j)==edge(j,i));
            if(i==j) assert(!edge(i,j));
        }
    }
    int degree(int i)const{return popcount(unsigned(rows[i]));}
    bool edge(int i,int j)const{return (rows[i]>>j)&1;}
};
void check(const Key& g,const Key& p,const Rows& image){
    for(int i=0;i<p.n;++i){
        int x=image[i];
        assert(0<=x&&x<16);
        if(p.closed&(1<<i))assert(g.degree(x)==p.degree(i));
        for(int j=0;j<i;++j){
            assert(x!=image[j]);
            assert(g.edge(x,image[j])==p.edge(i,j));
        }
    }
}
using Ids=array<uint64_t,16>;
Ids colors(const Key& g){
    Ids c{},prev{};
    for(int i=0;i<16;++i)c[i]=g.degree(i)+1;
    for(int r=0;r<4;++r){
        prev=c;
        for(int i=0;i<16;++i){
            uint64_t value=prev[i]*0xb06d9642be4ca77dULL;
            for(unsigned s=g.rows[i];s;s&=s-1){
                auto z=prev[countr_zero(s)]*0xee501cb2037170a7ULL;
                value+=(z^(z>>27))*0x5cfcba9e1573b335ULL;
            }
            c[i]=value^(value>>32);
        }
    }
    return c;
}
uint64_t id(const Ids& c){
    uint64_t h=0;
    for(auto x:c) h+=x*(x+7);
    return h;
}
bool iso(const Key&g,const Key&p,const Ids& a,const Ids& b,Rows& h,int i=0,int mask=0){
    if(i==16)return true;
    for(int j=0;j<16;++j)if(!(mask&(1<<j))&&a[j]==b[i]){
        int l=0;
        while(l<i&&g.edge(j,h[l])==p.edge(i,l))++l;
        if(l<i)continue;
        h[i]=j;
        if(iso(g,p,a,b,h,i+1,mask|(1<<j)))return true;
    }
    return false;
}
int main(int argc,char**argv){
    // rows file, list of possible patterns, complete graph list, first index, end index
    assert(argc==6);
    vector<Key> pat(1),whole;
    vector<Ids> cols;
    unordered_map<uint64_t,vector<int>> catalog;
    string s;
    ifstream pp(argv[2]),gg(argv[3]);
    while(getline(pp,s)){
        istringstream row(s);string key;row>>key;
        auto& p=pat.emplace_back(key);
        insert(p.n,p.closed,p.rows.data(),int(pat.size())-1);
    }
    assert(pp.eof()&&pat.size()>1);
    ready();
    while(gg>>s){
        auto& full=whole.emplace_back(s);assert(full.n==16&&!full.closed);
        cols.push_back(colors(full));
        catalog[id(cols.back())].push_back(int(whole.size())-1);
    }
    assert(gg.eof()&&whole.size()==53790);
    ifstream input(argv[1],ios::binary);
    int start=stoi(argv[4]),end=stoi(argv[5]);input.seekg(start*32LL);
    int known=0,excluded=0,unknown=0;
    for(int row=start;row<end;++row){
        Key g;
        uint16_t u[16];input.read((char*)u,32);assert(input);
        copy(u,u+16,g.rows.begin());
        Rows h{};
        auto c=colors(g);
        auto it=catalog.find(id(c));
        bool seen=false;
        if(it!=catalog.end())for(int k:it->second)if(iso(g,whole[k],c,cols[k],h)){
            check(g,whole[k],h);seen=true;
            cout<<k<<'\n';++known;break;
        }
        if(seen)continue;
        int k=match(16,65535,g.rows.data(),h.data());
        if(k){
            assert(k>0&&k<int(pat.size()));
            check(g,pat[k],h);
            ++excluded;
        }else{
            ++unknown;
            if(unknown<=5)cerr<<"NO WITNESS "<<row<<"\n";
        }
    }
    cerr<<"slice "<<start<<' '<<end<<" whole "<<known<<" patterns "<<excluded<<" missing "<<unknown<<"\n";
    assert(known+excluded==end-start&&!unknown);
}

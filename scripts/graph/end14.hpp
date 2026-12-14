// Final two labelled vertices. No C++ search result is used without a
// separate Lean coverage and permutation check.
namespace Tail {
struct Ticket {
    uint64_t low;
    uint32_t high;
    Ticket(uint64_t routing,uint32_t card,uint32_t lane,bool edge) {
        assert(!(routing>>56) && card>0 && card<(1u<<17) && lane<(1u<<22));
        low=routing|(uint64_t(card)<<56);
        high=(card>>8)|(uint32_t(edge)<<9)|(lane<<10);
    }
    void write(std::ostream& out) const {
        static_assert(std::endian::native==std::endian::little);
        out.write(reinterpret_cast<const char*>(&low),8);
        out.write(reinterpret_cast<const char*>(&high),4);
    }
};
static std::unordered_map<Key,int,Hash> listed;
static uint64_t tasks=0,probes=0,issued=0,terminal=0;

std::string setup() {
    std::string links=section(),block=section();
    db.load_links(links);db.load(block);
    assert(db.patterns.size()==7709);
    std::istringstream input(section());
    std::string key;
    int j=8192;
    while(input>>key) {
        Graph g(key);assert(g.n==16);
        Key k{};
        for(int i=0;i<16;++i)k[i]=g.a[i];
        if(!listed.emplace(k,j++).second)std::abort();
    }
    assert(listed.size()==54425);
    return links;
}

uint64_t blocker(int id) {
    return switches(completePerm(db.last,db.patterns[id].g.n));
}

// Send one ticket for the current full board. It either contains an
// excluded induced patch with all required closures or is a listed key.
Ticket ticket(Graph& g,int lane,int edge) {
    ++issued;
    if(int id=db.test(g,true))return Ticket(blocker(id),id,lane,edge);
    ++terminal;
    Key target;target.fill(65535);
    M colors[16];
    for(int i=0;i<16;++i)colors[i]=g.deg(i);
    canon(g,colors,target);
    auto it=listed.find(target);
    if(it==listed.end()){
        std::cerr<<"No card for terminal";
        for(auto x:target)std::cerr<<" "<<x;
        std::cerr<<"\n";
        std::abort();
    }
    return Ticket(switches(canonicalOrder),it->second,lane,edge);
}

struct Projection {
    M row;
    int weight;
    int tr;
};
std::vector<Ticket> tail(const Graph& old, const std::vector<M>& dom){
    ++tasks;
    Graph g=old;
    assert(g.n==14);
    g.c=65535;
    int n=int(dom.size());
    assert(n<=2047);
    M eq2=0,eq3=0,eq4=0,eq5=0,eq6=0;
    int m=0,t=0;
    for(int i=0;i<14;i++){
        int d=g.deg(i);
        m+=d;
        t+=triangle_count(g,i);
        switch(d){
        case 2:eq2|=bit(i);break;
        case 3:eq3|=bit(i);break;
        case 4:eq4|=bit(i);break;
        case 5:eq5|=bit(i);break;
        case 6:eq6|=bit(i);break;
        default:std::abort();
        }
    }
    m/=2;t/=3;
    std::vector<Projection> proj;
    proj.reserve(n);
    for(M a:dom){
        assert(a<bit(14));
        int d=cnt(a),e=0;
        EACH(i,a)e+=cnt(a&g.a[i]&low(i));
        proj.push_back({a,d,e});
    }
    std::vector<Ticket> result;
    for(int u=0;u<n;u++){
        const auto& p=proj[u];
        if(p.weight<3||p.weight>6)continue;
        for(int v=0;v<n;v++){
            const auto& q=proj[v];
            M a=p.row,b=q.row;
            if(a>b||q.weight<3||q.weight>6)continue;
            M un=a|b,sh=a&b;
            if((eq3&~un)||(eq5&sh))continue;
            int base=m+p.weight+q.weight;
            if(base<35||base>42)continue;
            int fourth=cnt(eq2&sh)+cnt(eq3&(a^b))+cnt(eq4&~un);
            int H0=t+p.tr+q.tr-2*base+56;
            for(int e=0;e<=1;e++) {
                if(p.weight+e<4||p.weight+e>6||q.weight+e<4||q.weight+e>6)continue;
                int M0=base+e;
                if(M0<36||M0>42)continue;
                int H=H0+(e?cnt(sh)-2:0);
                if(H<0||H>1)continue;
                ++probes;
                int n4=fourth+int(p.weight+e==4)+int(q.weight+e==4);
                if(n4>allowed[H][M0-36])continue;
                if((eq2&~sh)||(eq6&un))continue;
                if(e&&cnt(sh)>2)continue;
                int lane=u+n*((u+n+1-v)%(n+1));
                assert(lane%n==u&&lane%(n+1)==v);
                g.add(a);
                g.add(b|(e?bit(14):0u));
                result.push_back(ticket(g,lane,e));
                g.pop();g.pop();
            }
        }
    }
    return result;
}
} // namespace Tail

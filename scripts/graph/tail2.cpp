        if(s==2){
            // Evaluate all possible pairs of remaining projections simultaneously.
            // Degree of a new point is |a|+e. Its contribution to 2m-T before
            // the new edge is 2|a|-E(H[a]). The edge contributes 2-|a & b|.
            int m0=0,t0=0;
            M deg2=0,deg3=0,deg4=0;
            M demand=0,both=0,solo=0;
            for(int i=0;i<n;++i){
                int d=g.deg(i);
                m0+=d;t0+=triangle_count(g,i);
                if(d==2)deg2|=bit(i);
                if(d==3)deg3|=bit(i);
                if(d==4)deg4|=bit(i);
                if(lower[i]>d)demand|=bit(i);
                if(upper[i]<d+2)both|=bit(i);
                if(!(g.c&bit(i))&&!(links[i]->degrees&bit(d+1)))solo|=bit(i);
            }
            m0/=2;t0/=3;
            int H0=t0-2*m0+56;
            struct Record {M sites,include,exclude;int k,power;};
            vector<Record> choices[2][13];
            for(M a:dom){
                int k=cnt(a);
                int edges=0;
                M include=(demand&~a)|(solo&a);
                M exclude=(both&a)|(solo&~a);
                auto& z=table[k][code(g,a,0)];
                EACH(i,a){
                    edges+=cnt(a&g.a[i]&low(i));
                    auto key=pack(a,g.a[i]);
                    if(!(links[i]->last>>key&1))include|=bit(i);
                }
                if(include&exclude)continue;
                int power=2*k-edges;
                assert(power>=0&&power<=12);
                Record u{a,include,exclude,k,power};
                for(int e=0;e<2;e++)if(z.degrees&bit(k+e)){
                    auto check=[&](int p,int common){
                        if(p<0||p>12)return;
                        for(auto&v:choices[e][p]){
                            M b=v.sites;
                            if((b&include)!=include || (a&v.include)!=v.include||
                                (b&exclude)||(a&v.exclude))continue;
                            if(e&&cnt(a&b)!=common)continue;
                            int m=m0+k+v.k+e;
                            int H=H0-power-p-2*e+common;
                            assert(H==0||H==1);
                            if(m<36||m>42)continue;
                            int n4=cnt(deg2&a&b)+cnt(deg3&(a^b))+cnt(deg4&~(a|b))+
                                (k+e==4)+(v.k+e==4);
                            if(n4>allowed[H][m-36])continue;
                            Graph trial=g;
                            trial.add(a);
                            trial.add(b|(e?bit(n):0));
                            rec(trial,dom);
                        }
                    };
                    choices[e][power].push_back(u);
                    for(int common=0;common<=(e?2:0);common++) {
                        int p=H0-power-2*e+common;
                        check(p,common);
                        check(p-1,common);
                    }
                }
            }
            return;
        }

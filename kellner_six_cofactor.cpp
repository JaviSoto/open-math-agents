// Independent rank-six check. Four chosen small pairs restrict h in d=P*h.
// Beyond the complete Buhler--Harvey prefix this prints the exact rows to test.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
using Z=std::int64_t;
using W=__int128_t;
constexpr Z bound=4015923067008911116, cutoff=63917460;

// Solutions of a*y=b (mod m). The free variable returned has modulus m/gcd(a,m).
bool solve(Z a,Z b,Z m,Z& y,Z& period) {
    Z g=std::gcd(a,m);
    if(b%g) return false;
    Z c=a/g, v=m/g, u=1, w=0, d=v;
    while(d) {Z q=c/d,r=c%d;c=d;d=r;Z z=u-q*w;u=w;w=z;}
    if(c!=1) throw std::runtime_error("inverse failure");
    period=v;y=Z((W(b/g)*u%v+v)%v);
    return true;
}

struct Check {
    std::vector<std::uint64_t> keys;
    std::vector<std::pair<Z,Z>> small;
    std::vector<Z> trial;
    std::set<std::tuple<Z,Z,Z>> external;
    std::set<Z> hits;
    Z factored=0;

    void read() {
        std::string line;Z last=0;
        while(std::getline(std::cin,line)) {
            std::istringstream in(line);Z p,k;
            if(!(in>>p) || p<2 || p>cutoff) throw std::runtime_error("invalid BH prime");
            last=std::max(last,p);
            while(in>>k) {
                keys.push_back((std::uint64_t(p)<<28)|k);
                // Only a fourth chosen prime, with 2 larger primes left, is needed.
                if(W(37)*59*67*p*p*p<bound) small.emplace_back(p,k);
            }
        }
        if(last!=63917459) throw std::runtime_error("missing end of BH prefix");
        std::sort(keys.begin(),keys.end());keys.erase(std::unique(keys.begin(),keys.end()),keys.end());
        std::sort(small.begin(),small.end());small.erase(std::unique(small.begin(),small.end()),small.end());
        for(Z i=2;i<=600000;++i) {
            bool prime=true;
            for(Z p:trial) {if(p*p>i)break;if(i%p==0){prime=false;break;}}
            if(prime)trial.push_back(i);
        }
    }

    void test(Z h,Z product,Z p4) {
        ++factored;
        if(W(trial.back())*trial.back()<h) throw std::runtime_error("trial bound exceeded");
        Z n=h*product+1,small_hits=0;std::vector<Z> unknown;
        auto one=[&](Z q) {
            if(q<=p4) return;
            Z k=n%(q-1);
            if(q>cutoff) unknown.push_back(q);
            else if(std::binary_search(keys.begin(),keys.end(),(std::uint64_t(q)<<28)|k))
                ++small_hits;
        };
        for(Z v:trial) {
            if(v*v>h)break;
            if(h%v==0) {one(v);do{h/=v;}while(h%v==0);}
        }
        if(h>1) one(h);
        if(unknown.size()>1) throw std::runtime_error("two external factors");
        if(small_hits>=2) hits.insert(n);
        else if(small_hits==1 && !unknown.empty()) {
            Z q=unknown.front();
            external.emplace(q,n%(q-1),n);
        }
    }

    void visit(int level,int ix,Z prod,Z x,Z period,Z last) {
        if(level==4) {
            Z lower=last*last+1;
            if(x<lower) x+=((lower-x+period-1)/period)*period;
            for(;x<=(bound-1)/prod;x+=period) test(x,prod,last);
            return;
        }
        for(int i=ix;i<int(small.size());++i) {
            auto [p,k]=small[i];
            if(p==last) continue;
            W low=prod;for(int j=level;j<6;++j) low*=p;
            if(low>=bound) break;
            // The old cofactor becomes p*y, with p*y=x (mod period).
            Z a,v;
            if(!solve(p,x,period,a,v))continue;
            // At the new p the condition is prod*y=k-1 (mod p-1).
            Z w,s;
            if(!solve(prod%(p-1),k-1,p-1,w,s))continue;
            Z t,z;
            if(!solve(v%s,(w-a%s+s)%s,s,t,z))continue;
            Z start=a+v*t,mod=v*z,newprod=prod*p;
            if(start>(bound-1)/newprod) continue;
            visit(level+1,i+1,newprod,start,mod,p);
        }
    }
};
int main() {
    Check c;c.read();c.visit(0,0,1,0,1,1);
    for(Z n:c.hits) std::cout<<"verified "<<n<<"\n";
    for(auto [q,k,n]:c.external) std::cout<<"outside "<<q<<" "<<k<<" "<<n<<"\n";
    std::cout<<"factored "<<c.factored<<"\n";
}

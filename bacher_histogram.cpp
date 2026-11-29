// Exact counts of even N<=X by omega(Q(N)), given complete contributing
// first-order irregular pairs in ascending prime order (one row per prime).
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Z=std::int64_t;
struct Pair { Z p,k; };

// Solve a*x=b mod m for a reduced solution and its positive period.
bool linear(Z a,Z b,Z m,Z& x,Z& period) {
    Z g=std::gcd(a,m);
    if(b%g) return false;
    period=m/g;
    Z h=a/g,n=period,c=1,e=0;
    while(n) {
        Z j=h/n,r=h%n,f=c-j*e;
        h=n;n=r;c=e;e=f;
    }
    if(h!=1) throw std::logic_error("gcd after cancellation");
    Z coeff=(b/g)%period;
    x=((coeff*c)%period+period)%period;
    return true;
}

struct Census {
    Z X,split,incidences=0,smallSingles=0,largeSingles=0;
    std::vector<unsigned> spf;
    std::vector<std::uint64_t> earlier;
    std::vector<Pair> small;
    std::map<unsigned,Z> counts;
    explicit Census(Z x,Z b):X(x),split(b),spf((x-1)/b+1) {
        // An unset entry >=2 is prime; record the first prime divisor otherwise.
        for (Z p=2;p*p<static_cast<Z>(spf.size());++p)
            if (!spf[p]) for (Z v=p*p;v<static_cast<Z>(spf.size());v+=p)
                if (!spf[v]) spf[v]=static_cast<unsigned>(p);
        counts[0]=X/2;
    }
    unsigned prior_factors(Z t,Z p,Z d) const {
        unsigned hits=0;
        while(t>1) {
            Z q=spf.at(t); if(!q) q=t;
            auto tag=(std::uint64_t(q)<<32)|std::uint64_t((d+1)%(q-1));
            if(q<p && std::binary_search(earlier.begin(),earlier.end(),tag)) ++hits;
            do {t/=q;} while(t%q==0);
        }
        return hits;
    }
    void row(Z p,Z k) {
        if(k-1>(X-1)/p) return;
        Z total=1+(((X-1)/p)-(k-1))/(p-1);
        incidences+=total;
        if(p<=split) {
            small.push_back({p,k});smallSingles+=total;
        } else {
            largeSingles+=total;
            for(Z t=k-1;t<=(X-1)/p;t+=p-1) {
                Z d=t*p;
                unsigned h=prior_factors(t,p,d);
                --counts[h];++counts[h+1];
            }
        }
        // Any smaller qualifying q on a later input is in one of the
        // already contributing rows and divides a cofactor below spf.size().
        if(p<static_cast<Z>(spf.size())) earlier.push_back((std::uint64_t(p)<<32)|k);
    }
    void finish() {
        std::vector<Z> coincident;
        counts[0]-=smallSingles;counts[1]+=smallSingles;
        for(std::size_t i=0;i<small.size();++i) for(std::size_t j=0;j<i;++j) {
            auto [p,k]=small[j];auto [q,l]=small[i];
            if(p==q) continue;
            // d=p*q*h; intersect q*h=k-1 mod p-1, p*h=l-1 mod q-1.
            Z a,u,b,v,c,w;
            if(!linear(q,k-1,p-1,a,u) || !linear(p,l-1,q-1,b,v) ||
                    !linear(u,b-a,v,c,w)) continue;
            Z first=a+u*c,period=u*w,limit=(X-1)/(p*q);
            for(Z h=first?first:period;h<=limit;h+=period) coincident.push_back(p*q*h);
        }
        std::sort(coincident.begin(),coincident.end());
        for(std::size_t i=0;i<coincident.size();) {
            auto j=std::upper_bound(coincident.begin()+i,coincident.end(),coincident[i]);
            unsigned h=2;
            Z pairs=j-(coincident.begin()+i);
            while(h*(h-1)/2<pairs) ++h;
            if(h*(h-1)/2!=pairs) throw std::logic_error("nontriangular multiplicity");
            counts[0]+=h-1;counts[1]-=h;++counts[h];
            i=j-coincident.begin();
        }
        Z sum=0,weighted=0;
        for(auto [h,c]:counts) {
            if(c<0) throw std::logic_error("negative histogram");
            if(c) std::cout<<"omega "<<h<<" count "<<c<<"\n";
            sum+=c;weighted+=h*c;
        }
        if(sum!=X/2 || weighted!=incidences) throw std::logic_error("moment consistency");
        std::cout<<"even inputs "<<sum<<"; incidences "<<weighted<<"; split "<<split
                 <<"; small incidences "<<smallSingles<<"; small pair intersections "
                 <<coincident.size()<<"; large incidences "<<largeSingles<<"\n";
    }
};

int main(int argc,char**argv) {
    if(argc!=3) throw std::runtime_error("usage: bacher_histogram X split-prime");
    Z X=std::stoll(argv[1]),split=std::stoll(argv[2]);
    if(X<2 || X>1000000000000LL || split<2 || split>100000 || (X-1)/split>150000000)
        throw std::runtime_error("out of declared census range");
    Census scan(X,split);
    Z last=0;std::string line;
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    while(std::getline(std::cin,line)) {
        const char* ptr=line.data();const char* stop=ptr+line.size();
        Z p;auto num=std::from_chars(ptr,stop,p);
        if(num.ec!=std::errc() || p<=last)throw std::runtime_error("invalid prime ordering");
        ptr=num.ptr;last=p; Z prev=0;
        while(ptr<stop) {
            while(ptr<stop && *ptr==' ')++ptr;
            if(ptr==stop)break;
            Z k;auto index=std::from_chars(ptr,stop,k);
            if(index.ec!=std::errc() || k%2 || k<=prev || k<2 || k>=p-1)
                throw std::runtime_error("invalid irregular index");
            scan.row(p,k);prev=k;ptr=index.ptr;
        }
    }
    scan.finish();
}

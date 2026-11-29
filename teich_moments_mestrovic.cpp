// Three digits of the complete power sum, for every index e=k mod (p-1).
// Usage: teich_moments p k [primitive-root]; p is an odd prime below 2^31.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using U=std::uint64_t;
using Wide=__uint128_t;
struct Digits {U lo,mid,hi;};

struct Field {
    U p,recip;
    explicit Field(U modulus):p(modulus),recip((Wide(1)<<64)/p) {}
    // For a 64-bit input, one correction recovers the exact quotient/remainder.
    std::pair<U,U> split(U z) const {
        U q=Wide(z)*recip>>64,r=z-q*p;
        return {q+(r>=p),r>=p?r-p:r};
    }
    U reduce(U z) const {return split(z).second;}
    Digits mul(Digits a,Digits b) const {
        auto [carry,lo]=split(a.lo*b.lo);
        auto [next,mid]=split(a.lo*b.mid+a.mid*b.lo+carry);
        return {lo,mid,reduce(a.lo*b.hi+a.mid*b.mid+a.hi*b.lo+next)};
    }
    Digits pow(Digits a,U e) const {
        Digits z{1,0,0};
        while(e) {
            if(e&1) z=mul(z,a);
            a=mul(a,a);e>>=1;
        }
        return z;
    }
};

std::vector<U> prime_factors(U n) {
    std::vector<U> out;
    for(U p=2;p*p<=n;p+=(p==2?1:2)) if(n%p==0) {
        out.push_back(p);
        do {n/=p;} while(n%p==0);
    }
    if(n>1) out.push_back(n);
    return out;
}

struct State {Digits x;U y0,y1,v,c0=0,c1=0,d=0;};

int main(int argc,char** argv) {
    if(argc!=3&&argc!=4) throw std::invalid_argument("expected p k [g]");
    U p=std::stoull(argv[1]),k=std::stoull(argv[2]);
    if(p<5||p>=U(1)<<31||k<2||k>=p-1||k%2||prime_factors(p)!=std::vector<U>{p})
        throw std::invalid_argument("expected a prime 5<=p<2^31 and even 2<=k<p-1");
    Field f(p);
    auto factors=prime_factors(p-1);
    auto primitive=[&](U g) {
        for(auto q:factors) if(f.pow({g,0,0},(p-1)/q).lo==1) return false;
        return g>0&&g<p;
    };
    U g=argc==4?std::stoull(argv[3]):2;
    if(argc==3) while(!primitive(g)) ++g;
    if(!primitive(g)) throw std::invalid_argument("g does not generate the unit residues");
    auto G=f.pow({g,0,0},p*p);
    auto Y=f.pow(G,k-1);
    U V=f.pow(G,k-2).lo;
    auto start=[&](U j) {
        auto x=f.pow(G,j),y=f.pow(Y,j);
        return State{x,y.lo,y.mid,f.pow({V,0,0},j).lo};
    };
    auto visit=[&](State& a) {
        auto [c,l]=f.split(a.x.mid*a.y0);
        a.c0+=l;
        a.c1+=f.reduce(a.x.hi*a.y0+a.x.mid*a.y1+c);
        a.d+=f.reduce(f.reduce(a.x.mid*a.x.mid)*a.v);
        a.x=f.mul(a.x,G);
        auto [e,ylo]=f.split(a.y0*Y.lo);
        a.y1=f.reduce(a.y0*Y.mid+a.y1*Y.lo+e);
        a.y0=ylo;a.v=f.reduce(a.v*V);
    };
    constexpr U lanes=8;
    U length=(p-1)/lanes;
    std::array<State,lanes> group;
    for(U j=0;j<lanes;++j) group[j]=start(j*length);
    for(U i=0;i<length;++i) for(auto& a:group) visit(a);
    State rest=start(lanes*length);
    for(U i=lanes*length;i<p-1;++i) visit(rest);
    for(auto& a:group){rest.c0+=a.c0;rest.c1+=a.c1;rest.d+=a.d;}
    auto [carry,c0]=f.split(rest.c0);
    std::cout<<p<<' '<<k<<' '<<g<<' '<<c0<<' '<<f.reduce(rest.c1+carry)
             <<' '<<f.reduce(rest.d)<<'\n';
}

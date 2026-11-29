// Read HHO irregular indices in prime order. Find all distinct p<q for which
// n=(p*q)^2 meets both first-order local tests (separately for C13/C16).
// Build: c++ -std=c++17 -O3 square_root_irregular_join.cpp -o /tmp/square_join
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using I = std::int64_t;
using N = std::uint32_t;

U power(U a, U e, U m) {
    U out = 1;
    while (e) {
        if (e&1) out = out*a%m;
        a = a*a%m;
        e >>= 1;
    }
    return out;
}

U inverse(U a, U m) {
    I r=m, t=0, v=a%m, w=1;
    while (v) {
        I q=r/v;
        I nr=r-q*v, nt=t-q*w;
        r=v; v=nr; t=w; w=nt;
    }
    if (r!=1) throw std::logic_error("inverse of nonunit");
    return t<0 ? t+I(m) : t;
}

// Tonelli-Shanks, with the p=3 mod 4 shortcut; zero means a nonresidue.
U prime_root(U a, U l) {
    a %= l;
    if (!a) throw std::logic_error("nonunit passed to prime_root");
    if (l%4==3) {
        U r=power(a,(l+1)/4,l);
        return r*r%l==a ? r : 0;
    }
    if (power(a,(l-1)/2,l)!=1) return 0;
    U s=0,d=l-1;
    while (!(d&1)) {d/=2; ++s;}
    U z=2;
    while (power(z,(l-1)/2,l)==1) ++z;
    U c=power(z,d,l), r=power(a,(d+1)/2,l), v=power(a,d,l);
    while (v!=1) {
        U i=1, w=v*v%l;
        while (w!=1) {w=w*w%l; ++i;}
        if (i>=s) throw std::logic_error("invalid prime modulus");
        U b=c;
        for (U j=i+1;j<s;++j) b=b*b%l;
        r=r*b%l; c=b*b%l; v=v*c%l; s=i;
    }
    return r;
}

struct Factor { U prime, modulus; };

std::vector<U> unit_roots(U a, Factor factor) {
    U l=factor.prime, m=factor.modulus;
    if (l==2) {
        if (m==2) return {1};
        if (a%4!=1) return {};
        if (m==4) return {1,3};
        if (a%8!=1) return {};
        U r=1;
        for (U mod=8; mod<m; mod*=2)
            if ((r*r-a)&mod) r+=mod/2;
        return {r, m-r, (r+m/2)%m, (m-r+m/2)%m};
    }
    U r=prime_root(a,l);
    if (!r) return {};
    if (m!=l) {
        U inv=inverse(2*r,l);
        for (U mod=l; mod<m; mod*=l) {
            I d=(I(a)-I(r*r))/I(mod);
            U digit=U((d%I(l)+I(l))%I(l))*inv%l;
            r+=mod*digit;
        }
    }
    return {r,m-r};
}

std::vector<U> combine(U a, std::vector<Factor> const& factors) {
    U accumulated=1;
    std::vector<U> roots{0}, next;
    for (auto f : factors) {
        auto local=unit_roots(a,f);
        if (local.empty()) return {};
        U m=f.modulus, inv=inverse(accumulated,m);
        next.clear();
        for (U old : roots) for (U loc : local)
            next.push_back(old+accumulated*(((loc+m-old%m)*inv)%m));
        accumulated*=m;
        roots.swap(next);
    }
    return roots;
}

// Check every unit residue, including nonsquares, over all even moduli <= 1024.
void root_control() {
    for (U m=2; m<=1024; m+=2) {
        U leftover=m;
        std::vector<Factor> factors;
        for (U l=2;l<=leftover;++l) if (!(leftover%l)) {
            U mod=1;
            do {leftover/=l;mod*=l;} while (!(leftover%l));
            factors.push_back({l,mod});
        }
        std::vector<std::vector<U>> brute(m);
        for (U r=1;r<m;++r) if (std::gcd(r,m)==1) brute[r*r%m].push_back(r);
        for (U a=1;a<m;++a) if (std::gcd(a,m)==1) {
            auto roots=combine(a,factors);
            std::sort(roots.begin(),roots.end());
            if (roots!=brute[a]) throw std::logic_error("prime-power or CRT test failed");
        }
    }
    std::cout<<"All unit-root sets checked through modulus 1024\n";
}

struct Table {
    std::vector<U> rows;
    std::vector<std::size_t> buckets;
    void add(N p, N k) {
        while (buckets.size()<=p>>16) buckets.push_back(rows.size());
        rows.push_back(U(p)<<32|k);
    }
    bool contains(U p,U k) const {
        auto i=p>>16;
        if (i>=buckets.size()) return false;
        auto end=i+1==buckets.size()?rows.size():buckets[i+1];
        return std::binary_search(rows.begin()+buckets[i],rows.begin()+end,p<<32|k);
    }
};

struct Group {
    N q, residual;
    std::size_t first, stop;
    std::vector<Factor> factors;
};

struct Search {
    U first, last, queries=0;
    Table table;
    std::vector<N> sieving;
    std::vector<Group> groups;
    std::vector<N> indices;
    static constexpr U width=1<<18;
    U block=0;

    Search(U first, U last) : first(first), last(last) {
        std::vector<bool> composite(32769);
        for (N p=2;p<composite.size();++p) if (!composite[p]) {
            if (p>2) sieving.push_back(p);
            for (U j=U(p)*p;j<composite.size();j+=p) composite[j]=true;
        }
    }
    void check(int test, U q, U k, U p) {
        if (p<first || p>=q || !(p&1)) return;
        U other=test==13 ? (q*q-3)%(p-1) : ((q*q-1)/2)%(p-1);
        if (table.contains(p,other))
            std::cout<<test<<' '<<p<<' '<<q<<' '<<other<<' '<<k<<'\n';
    }
    void scan(Group& g, U k, int test) {
        ++queries;
        U q=g.q, modulus=(test==13 ? 1 : 2)*(q-1);
        U a=(test==13 ? k+3 : 2*k+1)%modulus;
        if (std::gcd(a,modulus)!=1) {
            // A prime root of a nonunit must itself divide the modulus.
            for (auto f : g.factors)
                if (f.prime*f.prime%modulus==a) check(test,q,k,f.prime);
            return;
        }
        if (test==16) g.factors.front().modulus*=2;
        for (U p : combine(a,g.factors)) check(test,q,k,p);
        if (test==16) g.factors.front().modulus/=2;
    }
    void finish() {
        if (groups.empty()) return;
        U lo=block*width, hi=(groups.back().q-1)/2;
        std::vector<int> positions(hi-lo+1,-1);
        for (std::size_t j=0;j<groups.size();++j) {
            auto& g=groups[j];
            positions[(g.q-1)/2-lo]=j;
            U two=1;
            while (!(g.residual&1)) {g.residual/=2; two*=2;}
            g.factors.push_back({2,two});
        }
        // Factor the odd part of (q-1)/2 for each irregular q in this block.
        for (U p : sieving) {
            if (p*p>hi) break;
            for (U h=lo+(p-lo%p)%p;h<=hi;h+=p) {
                int j=positions[h-lo];
                if (j<0) continue;
                auto& g=groups[j];
                U m=1;
                while (!(g.residual%p)) {g.residual/=p; m*=p;}
                if (m>1) g.factors.push_back({p,m});
            }
        }
        for (auto& g : groups) {
            if (g.residual>1) g.factors.push_back({g.residual,g.residual});
            for (auto i=g.first; i<g.stop; ++i) {
                scan(g,indices[i],13);
                scan(g,indices[i],16);
            }
        }
        groups.clear(); indices.clear();
    }
    void append(N q,std::vector<N> const& ks) {
        if (q<first || q>last || ks.empty()) return;
        U next=(q-1)/2/width;
        if (next!=block) {finish();block=next;}
        auto pos=indices.size();
        for (N k : ks) {indices.push_back(k);table.add(q,k);}
        groups.push_back({q,q-1,pos,indices.size(),{}});
    }
};

int main(int argc, char** argv) {
    if (argc==2 && std::string(argv[1])=="--root-control") { root_control(); return 0; }
    if (argc!=3) throw std::invalid_argument("usage: square_join first_prime last_prime");
    U first=std::stoull(argv[1]), last=std::stoull(argv[2]);
    if (first<5 || last>=1ULL<<31 || first>last) throw std::invalid_argument("bad prime range");
    std::ios::sync_with_stdio(false); std::cin.tie(nullptr);
    Search search(first,last);
    std::string line; std::vector<N> fields, ks; U prev=0;
    while (std::getline(std::cin,line)) {
        fields.clear();
        const char* ptr=line.data();
        const char* end=ptr+line.size();
        while (ptr!=end) {
            if (*ptr==' ' || *ptr=='\t' || *ptr=='\r') {++ptr;continue;}
            N n;
            auto result=std::from_chars(ptr,end,n);
            if (result.ec!=std::errc{}) throw std::runtime_error("invalid HHO input");
            fields.push_back(n);ptr=result.ptr;
        }
        if (fields.empty()) continue;
        N q=fields.front();
        if (q<=prev || (!(q&1) && q!=2)) throw std::runtime_error("invalid prime order");
        prev=q;
        ks.assign(fields.begin()+1,fields.end());
        if (!std::is_sorted(ks.begin(),ks.end())) throw std::runtime_error("HHO index order");
        search.append(q,ks);
    }
    if (!std::cin.eof() || prev<last) throw std::runtime_error("incomplete input");
    search.finish();
    std::cerr<<"last row "<<prev<<" queries "<<search.queries<<'\n';
}

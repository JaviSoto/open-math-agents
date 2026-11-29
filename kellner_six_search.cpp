// Hybrid CRT and exact cofactor factorization for Kellner's Bacher-quotient minima.
// Read an ascending HHO indices.txt prefix (one row per odd prime). C++17.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Z = std::int64_t;
using Wide = __int128_t;
using Row = std::pair<Z,Z>;
constexpr Z five_product = 14902666453;
constexpr Z six_cap = 4015923067008911116;

Z inverse(Z a,Z m) {
    Z x=1,y=0,n=m;
    while (n) {
        Z q=a/n,r=a%n,z=x-q*y;
        a=n;n=r;x=y;y=z;
    }
    if(a!=1) throw std::runtime_error("noninvertible residue");
    return (x%m+m)%m;
}

bool extend(Wide a,Wide m,Z p,Z k,Wide& residue,Wide& period) {
    Z mod=p*(p-1), c=Z(m%mod), b=(p*(k-1)-Z(a%mod)+mod)%mod;
    Z g=std::gcd(c,mod);
    if(b%g) return false;
    Z v=mod/g, t=Z(Wide(b/g)*inverse(c/g,v)%v);
    residue=a+m*t; period=m*v;
    return true;
}

// The smallest possible product of five compatible irregular primes can be
// checked from small rows: the fifth is <=five_product/(37*59*67*101).
Z compatible(const std::vector<Row>& rows,int start,int remaining,Z product,Wide a,Wide m,Z best) {
    if(remaining==0) return std::min(best,product);
    for(int i=start;i<int(rows.size());++i) {
        auto [p,k]=rows[i];
        if(start && p==rows[start-1].first) continue;
        Wide lower=product;
        for(int j=0;j<remaining;++j) lower*=p;
        if(lower>=best) break;
        Wide aa,mm;
        if(extend(a,m,p,k,aa,mm)) best=compatible(rows,i+1,remaining-1,product*p,aa,mm,best);
    }
    return best;
}

struct Search {
    Z rank,cap,best,max_prime,threshold;
    std::vector<std::uint64_t> keys;
    std::vector<Row> rows;
    std::vector<Z> sieve;
    std::array<Z,8> chosen{},visited{};
    Z factored=0;

    Search(Z r,Z ceiling,Z pmax,Z split) :
        rank(r),cap(ceiling),best(ceiling+1),max_prime(pmax),threshold(split) {}

    void read() {
        std::string line;
        Z last=0;
        while(std::getline(std::cin,line)) {
            auto ptr=line.data();const auto end=ptr+line.size();
            Z p;
            auto pr=std::from_chars(ptr,end,p);
            if(pr.ec!=std::errc() || p<=last) throw std::runtime_error("invalid prime row");
            last=p;
            if(p>max_prime) break;
            auto cur=pr.ptr;
            while(cur!=end) {
                while(cur!=end && *cur==' ') ++cur;
                if(cur==end) break;
                Z k;
                auto kr=std::from_chars(cur,end,k);
                if(kr.ec!=std::errc() || k<=0 || k>=p-1) throw std::runtime_error("invalid irregular index");
                cur=kr.ptr;keys.push_back((std::uint64_t(p)<<32)|k);
                if(p<=600000) rows.emplace_back(p,k);
            }
        }
        if(last<=max_prime || !std::is_sorted(keys.begin(),keys.end()))
            throw std::runtime_error("incomplete data prefix");
        // If a fifth selected prime exceeded 600000, already
        // 37*59*67*101*600000^2 > six_cap. Smaller ranks have smaller cutoffs.
        for(Z n=2;n<=600000;++n) {
            bool prime=true;
            for(Z p:sieve) { if(p*p>n) break;if(n%p==0){prime=false;break;} }
            if(prime) sieve.push_back(n);
        }
    }

    void factor(Z d,Z product,int depth) {
        Z h=d/product,last=chosen[depth-1];
        // Below either stopping threshold the cofactor is small enough for this sieve.
        if(Wide(sieve.back())*sieve.back()<h) throw std::runtime_error("cofactor exceeds trial sieve");
        ++factored;
        std::array<Z,24> found{};int size=0;
        auto check=[&](Z q){
            if(q>last && q<=max_prime && std::binary_search(keys.begin(),keys.end(),
                   (std::uint64_t(q)<<32)|((d+1)%(q-1)))) found[size++]=q;
        };
        for(Z p:sieve) {
            if(p*p>h) break;
            if(h%p==0) {check(p);do{h/=p;}while(h%p==0);}
        }
        if(h>1) check(h);
        if(depth+size>=rank) {
            best=d+1;
            std::cout<<"upper "<<best<<" :";
            for(int j=0;j<depth;++j) std::cout<<" "<<chosen[j];
            for(int j=0;j<size;++j) std::cout<<" "<<found[j];
            std::cout<<std::endl;
        }
    }

    void visit(int depth,int start,Z product,Wide a,Wide m) {
        ++visited[depth];
        int need=int(rank)-depth;
        if(depth>0 && (need==1 || Wide(best)/m<=threshold)) {
            Wide lower=product;
            for(int j=0;j<need;++j) lower*=chosen[depth-1]+1;
            Wide d=a;
            if(d<lower) d+=((lower-d+m-1)/m)*m;
            for(;d<best-1;d+=m) factor(Z(d),product,depth);
            return;
        }
        for(int i=start;i<int(rows.size());++i) {
            auto [p,k]=rows[i];
            if(depth && p==chosen[depth-1]) continue;
            Wide lower=product;
            for(int j=0;j<need;++j) lower*=p;
            if(lower>=best) break;
            Wide aa,mm;
            if(!extend(a,m,p,k,aa,mm) || aa>=best-1) continue;
            chosen[depth]=p;
            visit(depth+1,i+1,product*p,aa,mm);
        }
    }
};

int main(int argc,char**argv) {
    int rank=argc>1?std::atoi(argv[1]):6;
    if(rank<4 || rank>6) throw std::runtime_error("rank must be 4,5 or 6");
    Z cap=rank==6?six_cap:(rank==5?835170625766122:5642288296782);
    Z minprod=rank==6?five_product:(rank==5?Z(37)*59*67*101:37*59*67);
    Search s(rank,cap,(cap-1)/minprod,argc>2?std::atoll(argv[2]):4);
    s.read();
    if(compatible(s.rows,0,5,1,0,1,five_product+1)!=five_product)
        throw std::runtime_error("small-prime compatibility check failed");
    s.visit(0,0,1,0,1);
    if(s.best>cap) throw std::runtime_error("missing seed");
    std::cout<<"M"<<rank<<"="<<s.best<<"; factored "<<s.factored<<"; visited";
    for(int i=0;i<rank;++i) std::cout<<" "<<s.visited[i];
    std::cout<<"\n";
}

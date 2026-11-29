// Independent verification from Hart-Harvey-Ong's sorted irregular indices.
// Select three primes and solve their congruences in the remaining cofactor.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Z = std::int64_t;
using Wide = __int128_t;
constexpr Z cap = 835170625766122;
constexpr Z max_prime = (cap - 1) / (37 * 59 * 67 * 101);

Z inv(Z a, Z m) {
    Z x=1, y=0, n=m;
    while (n) {
        Z q=a/n, r=a%n, z=x-q*y;
        a=n; n=r; x=y; y=z;
    }
    if (a!=1) throw std::runtime_error("nonunit inverse");
    return (x%m+m)%m;
}

// Replace x+step*Z by its intersection with the single linear constraint.
bool impose(Z coeff, Z rhs, Z mod, Z& x, Z& step) {
    Z a=(coeff%mod)*(step%mod)%mod;
    Z b=(rhs-(coeff%mod)*(x%mod))%mod;
    Z g=std::gcd(a,mod);
    if (b%g) return false;
    Z v=mod/g;
    Z j=(b/g*inv(a/g,v)%v+v)%v;
    x+=step*j;
    step*=v;
    return true;
}

int main() {
    std::vector<std::pair<Z,Z>> small;
    std::vector<Z> keys,trial;
    Z last=0;
    std::string line;
    while (std::getline(std::cin,line)) {
        std::istringstream row(line);
        Z p,k;
        if (!(row>>p) || p<=last) throw std::runtime_error("invalid HHO row");
        last=p;
        if (p>max_prime) break;
        while (row>>k) {
            keys.push_back((p<<28)|k);
            if (Wide(37)*59*p*p*p<cap) small.emplace_back(p,k);
        }
    }
    if (last<=max_prime || !std::is_sorted(keys.begin(),keys.end()))
        throw std::runtime_error("incomplete/unsorted input");
    for (Z i=2; i*i<=(cap-1)/(37*59*67); ++i) {
        bool prime=true;
        for (Z p:trial) {
            if (p*p>i) break;
            if (i%p==0) { prime=false; break; }
        }
        if (prime) trial.push_back(i);
    }
    Z lookups=0,hits=0,first=cap+1;
    for (auto [p,k]:small) {
        if (Wide(p)*p*p*p*p>=cap) break;
        for (auto [q,l]:small) {
            if (q<=p) continue;
            if (Wide(p)*q*q*q*q>=cap) break;
            for (auto [r,s]:small) {
                if (r<=q) continue;
                if (Wide(p)*q*r*r*r>=cap) break;
                Z x=0,step=1;
                if (!impose(q*r,k-1,p-1,x,step) || !impose(p*r,l-1,q-1,x,step) ||
                    !impose(p*q,s-1,r-1,x,step)) continue;
                const Z primorial = p*q*r;
                const Z third = r;
                Z lower=r*r+1;
                if (x<lower) x+=((lower-x+step-1)/step)*step;
                for (Z h=x; h<=(cap-1)/primorial; h+=step) {
                    ++lookups;
                    Z n=primorial*h+1, rem=h;
                    std::vector<Z> matches;
                    auto test=[&](Z a) {
                        if (third<a && a<=max_prime &&
                            std::binary_search(keys.begin(),keys.end(),(a<<28)|(n%(a-1))))
                            matches.push_back(a);
                    };
                    for (Z a:trial) {
                        if (a*a>rem) break;
                        if (rem%a==0) {
                            test(a);
                            do { rem/=a; } while (rem%a==0);
                        }
                    }
                    if (rem>1) test(rem);
                    if (matches.size()>=2) {
                        ++hits;
                        first=std::min(first,n);
                        std::cout<<"witness "<<n<<" : "<<p<<" "<<q<<" "<<r;
                        for (Z a:matches) std::cout<<" "<<a;
                        std::cout<<"\n";
                    }
                }
            }
        }
    }
    if (!hits) throw std::runtime_error("missing initial seed");
    std::cout<<"factored "<<lookups<<"; witnesses "<<hits<<"; minimum "<<first<<"\n";
}

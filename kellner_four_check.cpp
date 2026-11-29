// Independent check of the first four-factor Bernoulli index using two
// chosen prime factors and direct factorization of every remaining cofactor.
// Feed the (ascending) HHO indices.txt prefix through the last required prime.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Int = std::int64_t;
constexpr Int bound = 2044551197868;
constexpr Int max_q = (bound-1)/(37*59*67);

Int inverse(Int a, Int m) {
    Int x=1, y=0, n=m;
    while (n) {
        Int q=a/n, r=a%n, z=x-q*y;
        a=n; n=r; x=y; y=z;
    }
    if (a!=1) throw std::logic_error("noninvertible");
    return (x%m+m)%m;
}

// For d=p*q*h reduce the two irregular congruences to equations in h.
// No product of large CRT moduli or d-interval arithmetic is needed.
bool linear(Int a, Int b, Int m, Int &x, Int &period) {
    Int g=std::gcd(a,m);
    if (b%g) return false;
    period=m/g;
    x=(b/g % period)*inverse(a/g,period)%period;
    return true;
}

int main() {
    std::vector<Int> indices;
    std::vector<std::pair<Int,Int>> small;
    std::vector<int> trial;
    for (int i=2; Int(i)*i <= (bound-1)/(37*59); ++i) {
        bool prime=true;
        for (int p:trial) {
            if (p*p>i) break;
            if (i%p==0) { prime=false; break; }
        }
        if (prime) trial.push_back(i);
    }
    int last=0;
    std::string line;
    while (std::getline(std::cin,line)) {
        std::istringstream row(line);
        Int p,k;
        if (!(row>>p) || p<=last) throw std::runtime_error("unordered HHO input");
        last=static_cast<int>(p);
        if (p>max_q) break;
        while (row>>k) {
            indices.push_back((p<<28)|k);
            if (p<=4000 && 37*p*p*p < bound) small.emplace_back(p,k);
        }
    }
    if (last<=max_q || !std::is_sorted(indices.begin(),indices.end()))
        throw std::runtime_error("missing or unordered prime indices");
    Int checked=0, hits=0;
    for (auto [p,k]:small) {
        if (p*p*p*p >= bound) break;
        for (auto [q,l]:small) {
            if (q<=p) continue;
            if (p*q*q*q >= bound) break;
            // q*h=k-1 mod p-1 and p*h=l-1 mod q-1.
            Int x,u,y,v,j,w;
            if (!linear(q,k-1,p-1,x,u) || !linear(p,l-1,q-1,y,v)) continue;
            if (!linear(u,((y-x)%v+v)%v,v,j,w)) continue;
            Int step=u*w, start=x+u*j;
            for (Int h=start; h<=(bound-1)/(p*q); h+=step) {
                if (h<=q*q) continue;
                ++checked;
                Int n=p*q*h+1, rem=h;
                int matches=0;
                const Int second_prime=q;
                auto test=[&](Int f) {
                    if (f>second_prime && std::binary_search(indices.begin(),indices.end(),
                            (f<<28)|(n%(f-1)))) ++matches;
                };
                for (Int f:trial) {
                    if (f*f>rem) break;
                    if (rem%f==0) {
                        test(f);
                        do {rem/=f;} while (rem%f==0);
                    }
                }
                if (rem>1) test(rem);
                if (matches>=2) {
                    std::cout << "witness " << n << " with first pair " << p << " " << q << "\n";
                    ++hits;
                }
            }
        }
    }
    std::cout << "independently factored " << checked << " cofactors; " << hits << " hits\n";
}

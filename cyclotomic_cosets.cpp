// Sum the least positive residues in each of the d multiplicative cosets
// determined by a supplied primitive root g of a prime p below 2^31.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Z=std::uint64_t;
int main(int argc,char** argv) {
    if(argc!=4) throw std::runtime_error("usage: cyclotomic_cosets p d primitive-root");
    Z p=std::stoull(argv[1]), d=std::stoull(argv[2]), g=std::stoull(argv[3]);
    if(p<3 || p>=2147483648 || !d || d>4096 || (p-1)%d || !g || g>=p)
        throw std::runtime_error("invalid orbit parameters");
    // floor(2^64*g/p) allows a fixed-multiplier modular step with one correction.
    Z multiplier=(static_cast<__uint128_t>(g)<<64)/p;
    Z x=1;
    std::vector<Z> sums(d);
    for(Z i=0;i<(p-1)/d;++i) for(Z j=0;j<d;++j) {
        sums[j]+=x;
        auto quotient=static_cast<Z>((static_cast<__uint128_t>(multiplier)*x)>>64);
        x=x*g-quotient*p;
        if(x>=p) x-=p;
    }
    Z sum=0;
    for(Z s : sums) {sum+=s;std::cout<<s<<" ";}
    if(x!=1 || sum!=p*(p-1)/2)throw std::runtime_error("incomplete or repeating orbit");
    std::cout<<"\n";
}

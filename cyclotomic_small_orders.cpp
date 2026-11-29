// Exact character orders (p-1)/gcd(p-1,k-1) of small-degree irregular branches.
// Read the Hart--Harvey--Ong complete prime rows from standard input.
#include <charconv>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>

int main(int argc,char** argv) {
    if(argc!=2) throw std::runtime_error("expected last prime");
    auto last_wanted=std::stoull(argv[1]);
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    std::string line;
    std::uint64_t last=0,pairs=0,rows=0;
    while(std::getline(std::cin,line)) {
        const char* ptr=line.data();const char* end=ptr+line.size();
        std::uint64_t p,k;
        auto read=std::from_chars(ptr,end,p);
        if(read.ec!=std::errc() || p<=last)throw std::runtime_error("bad prime row");
        if(p>last_wanted)break;
        ++rows;last=p;ptr=read.ptr;
        std::uint64_t prev=0;
        while(ptr<end) {
            while(ptr<end && *ptr==' ')++ptr;
            if(ptr==end) break;
            auto kr=std::from_chars(ptr,end,k);
            if(kr.ec!=std::errc() || k%2 || k<=prev || k>=p-1)throw std::runtime_error("bad index");
            ++pairs;ptr=kr.ptr;prev=k;
            auto deg=(p-1)/std::gcd(p-1,k-1);
            if(deg<=64)
                std::cout<<p<<" "<<k<<" "<<deg<<"\n";
        }
    }
    if(last!=last_wanted)throw std::runtime_error("truncated input");
    std::cout<<"last "<<last<<" rows "<<rows<<" irregular pairs "<<pairs<<"\n";
}

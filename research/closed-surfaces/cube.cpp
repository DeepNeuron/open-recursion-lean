// Independent direct cube replay. Evaluate each positive/negative channel
// from two physical signs, then measure every bit by adjacent input pairs.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using I = std::int64_t;
int main() {
    std::string tag;
    int n, count, target;
    while (std::cin >> tag >> n >> count >> target) {
        assert(n >= 4 && n <= 12 && count <= 72 && target > 0);
        std::vector<int> w(n*n);
        for (int k=0; k<count; ++k) {
            int i,j,c;
            std::cin >> i >> j >> c;
            assert(i>=0 && i<n && j>=0 && j<n && i!=j && std::abs(c)<=100000);
            w[n*i+j]=c;
        }
        const int N=1<<(2*n);
        std::vector<int> y(N);
        // Append one pair at a time, adding both directions to earlier sites.
        for (int i=0; i<n; ++i) {
            const int stride=1<<(2*i);
            for (int a=0; a<stride; ++a) {
                int out=0,in=0;
                for (int j=0; j<i; ++j) {
                    const int x=1-2*((a>>(2*j))&1), z=1-2*((a>>(2*j+1))&1);
                    out+=w[n*i+j]*((x-z)/2);
                    in+=w[n*j+i]*((x+z)/2);
                }
                const int v=y[a];
                y[a]=v+out;
                y[a+stride]=v-in;
                y[a+2*stride]=v+in;
                y[a+3*stride]=v-out;
            }
        }
        int R=0, contacts=0;
        I sum=0, sq=0, high=0;
        // The small surfaces have large weights. The 24-bit inputs use
        // only magnitudes up to 270. Bound the 64-bit accumulators.
        assert((n<=6 && target<=2400000) || (n>6 && target<=50000));
        for (I v:y) {
            assert(std::abs(v)<=target);
            R=std::max(R,int(std::abs(v)));
            contacts+=std::abs(v)==target;
            sum+=v;
            sq+=v*v;
        }
        assert(sum==0 && R==target);
        for (int step=1; step<N; step*=2) {
            I changes=0;
            for (int start=0;start<N;start+=2*step)
                for (int a=start;a<start+step;++a) {
                    I d=y[a]-y[a+step];
                    changes+=d*d;
                }
            high=std::max(high,changes);
        }
        // S=4E[f^2], D=8 max_i I_i before division by radius.
        assert(4*sq%N==0 && 4*high%N==0);
        std::cout << tag << ' ' << N << ' ' << R << ' ' << 4*sq/N << ' '
                  << 4*high/N << ' ' << contacts << std::endl;
    }
}

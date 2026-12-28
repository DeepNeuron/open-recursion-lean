#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;

// One ternary coefficient per channel pair per edge of K4. Bit order is
// 01, 02, 03, 12, 13, 23. For a fixed setting each edge selects one slot.
constexpr int u[6]={0,0,0,1,1,2}, v[6]={1,2,3,2,3,3};
int slot[6][16], active[16], loads[4], where[24];
uint64_t shapes[17], candidates[17], signedTests[17], valid[17], ties[17];
int bestN=0, bestM=1;
void signings(int n) {
    int cycles[16], count=0;
    for (int a=0;a<16;++a) {
        const int h=active[a];
        if (__builtin_popcount(h)<=2) continue;
        if (h!=30 && h!=45 && h!=51) return;
        cycles[count++]=a;
    }
    assert(n <= 16);
    ++shapes[n];
    // rho = 32*D/N². D cannot fall below the largest site load.
    if (16 * *max_element(loads,loads+4) > n*n) return;
    ++candidates[n];
    int neg[16]={};
    for(int j=0;j<count;++j) for(int r=0;r<n;++r){
        int e=where[r]/4;
        if(slot[e][cycles[j]]==where[r]%4) neg[j]|=1<<r;
    }
    for(int mask=0;mask<(1<<n);++mask){
        ++signedTests[n];
        bool ok=true;
        for(int j=0;j<count;++j) if(!__builtin_parity(mask&neg[j])){ok=false;break;}
        if(!ok) continue;
        ++valid[n];
        int w[24]={}, cross[4]={};
        for(int r=0;r<n;++r) w[where[r]]=(mask>>r&1)?-1:1;
        for(int e=0;e<6;++e){
            int *a=w+4*e;
            cross[u[e]]+=a[0]*a[2]+a[1]*a[3];
            cross[v[e]]+=a[0]*a[1]+a[2]*a[3];
        }
        int D=0;
        for(int i=0;i<4;++i) D=max(D,loads[i]+2*abs(cross[i]));
        if(16*D==n*n) ++ties[n];
        if(D*bestN*bestN<bestM*n*n){bestM=D;bestN=n;}
    }
}
void visit(int e,int n) {
    if(e==6){if(n) signings(n);return;}
    for (int word=0;word<16;++word) {
        bool ok=true;
        for(int a=0;a<16;++a) if(word>>slot[e][a]&1){
            int t=active[a]|(1<<e);
            // A partial graph with three edges must still fit a four-cycle.
            if(__builtin_popcount(t)>2 && (t&30)!=t && (t&45)!=t && (t&51)!=t){ok=false;break;}
        }
        if(!ok) continue;
        int r=n;
        for(int b=0;b<4;++b) if(word>>b&1) where[r++]=4*e+b;
        for(int a=0;a<16;++a) if(word>>slot[e][a]&1) active[a]|=1<<e;
        loads[u[e]]+=r-n; loads[v[e]]+=r-n;
        visit(e+1,r);
        loads[u[e]]-=r-n; loads[v[e]]-=r-n;
        for(int a=0;a<16;++a) active[a]&=~(1<<e);
    }
}
int main(){
    for(int e=0;e<6;e++) for(int a=0;a<16;++a)
        slot[e][a]=2*((a>>u[e])&1)+((a>>v[e])&1);
    visit(0,0);
    cout<<"N shapes candidates signs feasible score_two\n";
    for(int i=1;i<=16;++i)if(shapes[i])
        cout<<i<<' '<<shapes[i]<<' '<<candidates[i]<<' '<<signedTests[i]<<' '<<valid[i]<<' '<<ties[i]<<'\n';
    assert(bestN>0 && 16*bestM==bestN*bestN);
    cout<<"best "<<32*bestM/(bestN*bestN)<<'\n';
}

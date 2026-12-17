// Independent enumeration by in-place backtracking, with a strict grid guard.
// Count the five necessary cell constraints only. A zero count rules out entry.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <stdexcept>
using namespace std;
constexpr int stride=2048, origin=(stride+1)*(stride/2);
constexpr int step[4]={stride,1,-stride,-1};
static int tape[stride*stride];
vector<int> path, turns;
int n, K, horizon;
uint64_t nodes=0, leaves=0, tests=0;
vector<uint64_t> lengths;
vector<int> firstUse;

void tree(int t,int p,int h){
    const int start=t;
    for(;;){
        if(p%stride<12 || p%stride>=stride-12 || p/stride<12 || p/stride>=stride-12)
            throw runtime_error("outside the plane buffer");
        const int rank=tape[p], x=step[h], y=step[(h+3)%4];
        if(rank==n-2 && tape[p-3*x-4*y]==5*n-1){
            int a=4*n-6-tape[p-4*x-3*y], b=4*n-5-tape[p-2*x-5*y], c=n-2-tape[p+3*x-3*y];
            if(unsigned(a)<=n-5 && unsigned(b)<=n-4 && unsigned(c)<=n-2) ++tests;
        }
        if(t==horizon){
            ++lengths.at(turns.size()-K);
            ++leaves;
            break;
        }
        if(rank==int(turns.size())){
            firstUse.at(rank-K)=min(firstUse.at(rank-K),t);
            // Reverse the child order independently of early.py.
            turns.push_back(1);tree(t,p,h);
            turns.back()=3;tree(t,p,h);
            turns.pop_back();
            break;
        }
        path.at(t)=p;
        ++t; ++nodes; ++tape[p];
        h=(h+turns.at(rank))&3;
        p+=step[h];
    }
    while(t>start)--tape[path[--t]];
}

int main(int argc,char **argv){
    if(argc!=3 || (n=stoi(argv[1]))<5 || (horizon=stoi(argv[2]))<1 || horizon>16384) return 1;
    K=6*n-3;
    for(int i=0;i<K;i++)turns.push_back(i%n==n-2?1:3);
    path.resize(horizon);
    lengths.resize(horizon+1);
    firstUse.resize(horizon+1,horizon);
    tree(0,origin,0);
    while(!lengths.back())lengths.pop_back();
    if(any_of(begin(tape),end(tape),[](int x){return x!=0;}))return 1;
    cout<<n<<" "<<horizon<<" "<<nodes<<" "<<leaves<<" "<<tests<<"\n";
    for(auto t:firstUse)if(t<horizon)cout<<t<<" ";
    cout<<"\n";
    for(auto t:lengths)cout<<t<<" ";
    cout<<"\n";
}

// Read exact 412-turn targets, then test a bounded set of aligned starts in each provided word.
#include <iostream>
#include <string>
#include <vector>
#include <cstdint>
#include <stdexcept>
using namespace std;
const int size_=16384, mid=size_/2, origin=mid*size_+mid;
const int delta[4]={size_,1,-size_,-1};
static void need(bool a){if(!a) throw runtime_error("invalid input or boundary");}
int main(int argc,char**argv){
    need(argc==2);
    int limit=stoi(argv[1]);
    vector<string> targets(30);
    uint64_t start=0;
    for(string &t:targets){
        cin>>t;
        need(t.size()==412 && t.substr(0,40)==targets[0].substr(0,40));
    }
    for(int j=0;j<40;j++)start=2*start+(targets[0][j]=='R');
    string word;
    vector<uint8_t> board(size_*size_);
    vector<int> seen;
    while(cin>>word) {
        int n=word.size(),h=0,k=origin;
        need(n>0&&n<=120);
        uint8_t next[128],turn[128];
        for(int j=0;j<n;j++) {next[j]=128+(j+1)%n; turn[j]=word[j]=='R';}
        char path[512]={}; uint64_t bits=0;
        int hits=0,full=0,match=-1,first=-1,best=0;
        int end=limit+411;
        for(int t=0;t<end;t++) {
            int x=k&(size_-1);
            need(x!=0 && x!=size_-1 && k>=size_ && k<size_*(size_-1));
            int j=board[k];
            if(!j)seen.push_back(k);
            board[k]=next[j&127];
            int b=turn[j&127];
            bits=bits*2+b;
            h=(h+3+2*b)&3; k+=delta[h];
            path[t&511]=b?'R':'L';
            static bool starts[512];
            if(t>=39)starts[(t-39)&511]=(bits&((1ULL<<40)-1))==start;
            if(t<411||!starts[(t-411)&511])continue;
            hits++;
            int i=t-411;
            for(int c=0;c<30;c++){
                int a=40;
                while(a<412 && targets[c][a]==path[(i+a)&511])++a;
                if(a>best)best=a;
                if(a==412){
                    ++full;
                    if(match<0) {match=c;first=i;}
                }
            }
        }
        cout<<word<<','<<hits<<','<<best<<','<<full<<','<<first<<','<<match<<'\n';
        for(int p:seen)board[p]=0;
        seen.clear();
    }
}

// Search permanent replacements of positions 29..45 at the last suffix read.
// Input is the reference rule, switch time and four aligned cycle words.
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <stdexcept>
using namespace std;
constexpr int W=8192,O=W/2*W+W/2;
constexpr int D[]={W,1,-W,-1};
static void require(bool a){if(!a)throw runtime_error("input or board boundary");}
int main(int argc,char**argv){
    require(argc==5);
    int start=stoi(argv[1]),stride=stoi(argv[2]),lo=stoi(argv[3]),hi=stoi(argv[4]);
    bool skip[65536]={}; int clock;
    string ref,target[4];
    cin>>ref>>clock;
    for(string& t:target){cin>>t;require(t.size()==332);}
    require(ref.size()==46 && clock>0 && stride>0 && lo>=0 && hi>lo);
    uint64_t sig=0;
    for(int j=0;j<64;j++)sig=sig*2+(target[0][j]=='R');
    vector<unsigned char> g(W*W),seed(W*W);
    int z=O,h=0;
    auto inside=[](int p){require(p>=W&&p<W*(W-1)&&p%W!=0&&p%W!=W-1);};
    for(int t=0;t<clock;t++){
        inside(z);
        int v=g[z];
        h=(h+(ref[v]=='L'?3:1))&3;
        g[z]=(v+1)%46;z+=D[h];
    }
    inside(z);
    seed=g;
    int j=g[z];require(j>=29);
    vector<int> dirty;
    int exclude;while(cin>>exclude){require(0<=exclude&&exclude<65536);skip[exclude]=true;}
    for(int i=start;i<65536;i+=stride){
        if(skip[i])continue;
        string w=ref;
        for(int b=29,r=0;b<46;b++)if(b==j)w[b]=(ref[b]=='R'?'L':'R');
            else w[b]=((i>>r++)&1)?'R':'L';
        int q=z,d=h;
        unsigned char next[46],turn[46];
        for(int k=0;k<46;k++){next[k]=128+(k+1)%46;turn[k]=w[k]=='R';}
        uint64_t bits=0;
        char path[512]={};
        int prev[512]={};
        for(int t=0;t<hi+331;t++){
            inside(q);
            int v=g[q];
            if(v<128)dirty.push_back(q);
            g[q]=next[v&127];
            int right=turn[v&127];
            bits=bits*2+right;d=(d+3+2*right)&3;q+=D[d];
            path[t&511]=right?'R':'L';
            if(t>=63)prev[(t-63)&511]=bits==sig;
            if(t<331+lo||!prev[(t-331)&511])continue;
            for(int c=0;c<4;c++){
                int a=64;while(a<332 && target[c][a]==path[(t-331+a)&511])++a;
                if(a==332){
                    cout<<i<<','<<w<<','<<clock+t-331<<','<<c<<endl;
                    goto done;
                }
            }
        }
        done:
        for(int p:dirty)g[p]=seed[p];
        dirty.clear();
    }
}

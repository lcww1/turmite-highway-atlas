// All compatible continuations. A matched last segment must occur in a cyclic turn schedule.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

constexpr int N=512, H=4800, M=192;
struct Vertex {
    int next[2]={0,0};
    bool target=false;
};
vector<Vertex> tree(1);
int board[N*N],trace[H],dir[]={N,1,-N,-1};
int maxrank,longest,chosen;
uint64_t steps,leaves;
string word(H,'L'),actions(H,'L');

void extend(int t,int pos,int h,int depth){
    int start=t;
    while(t<H){
        if(pos%N==0 || pos%N==N-1 || pos/N==0 || pos/N==N-1)
            throw runtime_error("position guard");
        int j=board[pos];
        if(j==depth){
            word[j]='L';extend(t,pos,h,j+1);
            word[j]='R';extend(t,pos,h,j+1);
            break;
        }
        if(j>depth)throw runtime_error("rank skipped");
        actions[t]=word[j];
        board[pos]++;
        trace[t++]=pos;
        h=(h+(word[j]=='R'?1:3))&3;
        pos+=dir[h];
    }
    if(t==H){
        leaves++;
        maxrank=max(maxrank,depth);
        int v=0;
        for(int n=1;n<=M;n++){
            v=tree[v].next[actions[H-n]=='R'];
            if(!v)break;
            if(n==M)throw runtime_error("increase suffix length");
            longest=max(longest,n);
            if(tree[v].target)chosen=max(chosen,n);
        }
    }
    steps+=t-start;
    while(t>start)board[trace[--t]]--;
}
int main(){
    string prefix,u;
    if(!(cin>>prefix)||prefix.size()!=63)return 1;
    word.replace(0,63,prefix);
    for(int i=0;i<280;i++){
        if(!(cin>>u)||u.size()!=812||u.find_first_not_of("LR")!=string::npos)return 2;
        for(int r=0;r<812;r++){
            int v=0;
            for(int n=1;n<=M;n++){
                int a=u[(r+812-n)%812]=='R';
                if(!tree[v].next[a]){
                    tree[v].next[a]=tree.size();
                    tree.emplace_back();
                }
                v=tree[v].next[a];
                if(i==226)tree[v].target=true;
            }
        }
    }
    extend(0,N*N/2+N/2,0,63);
    cout<<H<<" "<<tree.size()<<" "<<maxrank<<" "<<leaves<<" "<<steps<<" "<<longest<<" "<<chosen<<endl;
}

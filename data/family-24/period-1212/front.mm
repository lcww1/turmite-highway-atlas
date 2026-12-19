// Enumerate the suffix tree reversibly. A lane handles all descendants of
// one fixed word. Any deadline, border or possible entrance goes to the
// scalar CPU walker. Only a first request for another letter closes a leaf.
#import <Metal/Metal.h>
#include <iostream>
#include <string>
#include <chrono>
#include <vector>
#include <iomanip>
#include <stdexcept>
using namespace std;
const char* code=R"msl(
#include <metal_stdlib>
using namespace metal;
inline uint letter(uint z,thread const uint* word,uint tail){
 if(z>=304)return (tail>>(z-304))&1u;
 uint a=z<128?(z<64?(z<32?word[0]:word[1]):(z<96?word[2]:word[3])):(z<256?(z<192?(z<160?word[4]:word[5]):(z<224?word[6]:word[7])):(z<288?word[8]:word[9]));
 return (a>>(z&31))&1u;
}
kernel void tree(device ushort* grids [[buffer(0)]],constant uint* C [[buffer(1)]],
   device uint4* stats [[buffer(2)]],device uint4* list [[buffer(3)]], device atomic_uint* size [[buffer(4)]],
   uint tid [[thread_position_in_grid]]){
 device ushort* g=grids+tid*S*S;
 uint word[10];for(int n=0;n<10;n++)word[n]=C[n];
 uint trail=reverse_bits(tid+C[10])>>(32-P);
 uint t=0,k=P,restore=0,n=0,m=0,maxTime=0,steps=0;
 int x=S/2,y=S/2,h=1;
 uint clock[D-P];
 for(;;){
    if(t==restore){
        restore=0;
        if(t>0)trail=(trail&((1u<<(k-1))-1u))|(1u<<(k-1));
    }
    if(restore>0){
        --t;
        if(t&1)y-=h;else x-=h;
    }
    uint pos=x+S*y;
    uint z=g[pos];
    if(restore>0){
        --z;
    } else {
        bool pending=t>=600000u || x<6 || x>=S-6 || y<6 || y>=S-6;
        if(!pending && z==15u && g[pos+h*((t&1)?-3-4*S:4-3*S)]==84u &&
            g[pos+h*((t&1)?-4-S:1-4*S)]==33u && g[pos+h*((t&1)?-5+S:-1-5*S)]==14u){
            int u=(t&1?1:S)*h,v=(t&1?S:-1)*h;
            uint X=g[pos-4*u-3*v],Y=g[pos-2*u-5*v],Z=g[pos+3*u-3*v];
            pending=X<=62 && X>=50 && Y<=63 && Y>=50 && Z<=15 &&
                    g[pos+u+v]==0 && g[pos-u]==31 && g[pos-u+v]==15 &&
                    g[pos-3*u-3*v]==X+4 && g[pos+2*u-3*v]==Z+16;
        }
        if(pending||z==304u+D){
            if(pending){
                uint off=atomic_fetch_add_explicit(size,1u,memory_order_relaxed);
                if(off<262144u)list[off]=uint4(trail,k,t,tid);
                m+=1u<<(D-k);
            }else{n++;maxTime=max(t,maxTime);}
            uint available=(~trail)&((1u<<k)-1u)&~((1u<<P)-1u);
            if(!available)break;
            k=32u-clz(available);
            restore=clock[k-1-P];
            continue;
        }
        if(z==304u+k){
           clock[k-P]=t;trail&=~(1u<<k);k++;
        }
    }
    int turn=int(letter(z,word,trail))*2-1;
    if(restore>0){
        g[pos]=ushort(z);
        h*=(t&1)?-turn:turn;
    }else{
        g[pos]=ushort(z+1);
        h*=(t&1)?-turn:turn;
        if(t&1)y+=h;else x+=h;
        t++;steps++;
    }
 }
 stats[tid]=uint4(n,m,maxTime,steps);
}
)msl";
int main(int argc,char**argv){@autoreleasepool{
 if(argc!=6)return 1;
 uint32_t D=stoul(argv[1]),P=stoul(argv[2]),start=stoul(argv[3]),batches=stoul(argv[4]),side=stoul(argv[5]),batch=8192;
 if(D>31||P>=D||P<13||D-P>15||start+batches>(1u<<(P-13)))return 1;
 string base;cin>>base;
 if(base.size()!=304||base.find_first_not_of("LR")!=string::npos)return 2;
 auto device=MTLCreateSystemDefaultDevice();
 NSError* err=nil;
 auto src=[NSString stringWithFormat:@"#define D %u\n#define P %u\n#define S %u\n%s",D,P,side,code];
 auto lib=[device newLibraryWithSource:src options:nil error:&err];
 if(!lib){fprintf(stderr,"%s\n",err.localizedDescription.UTF8String);return 3;}
 auto pipe=[device newComputePipelineStateWithFunction:[lib newFunctionWithName:@"tree"] error:&err];
 if(!pipe){fprintf(stderr,"%s\n",err.localizedDescription.UTF8String);return 4;}
 auto q=[device newCommandQueue];
 auto grid=[device newBufferWithLength:2ull*batch*side*side options:MTLResourceStorageModePrivate];
 auto stats=[device newBufferWithLength:16ull*batch options:MTLResourceStorageModeShared];
 auto list=[device newBufferWithLength:16ull*262144 options:MTLResourceStorageModeShared];
 auto count=[device newBufferWithLength:4 options:MTLResourceStorageModeShared];
 if(!grid||!stats||!list||!count||!q)return 5;
 uint32_t config[11]={};
 for(int j=0;j<304;j++)if(base[j]=='R')config[j/32]|=1u<<(j%32);
 for(int z=start;z<start+batches;z++){@autoreleasepool{
    auto t0=chrono::steady_clock::now();
    config[10]=z*batch;
    auto cmd=[q commandBuffer];
    auto clear=[cmd blitCommandEncoder];
    [clear fillBuffer:grid range:NSMakeRange(0,grid.length) value:0];
    [clear fillBuffer:count range:NSMakeRange(0,count.length) value:0];
    [clear fillBuffer:stats range:NSMakeRange(0,stats.length) value:255];
    [clear endEncoding];
    auto pass=[cmd computeCommandEncoder];
    [pass setComputePipelineState:pipe];
    [pass setBuffer:grid offset:0 atIndex:0];
    [pass setBytes:config length:sizeof(config) atIndex:1];
    [pass setBuffer:stats offset:0 atIndex:2];
    [pass setBuffer:list offset:0 atIndex:3];
    [pass setBuffer:count offset:0 atIndex:4];
    [pass dispatchThreads:MTLSizeMake(batch,1,1) threadsPerThreadgroup:MTLSizeMake(64,1,1)];
    [pass endEncoding];[cmd commit];[cmd waitUntilCompleted];
    if(cmd.status!=MTLCommandBufferStatusCompleted){fprintf(stderr,"%s\n",cmd.error.localizedDescription.UTF8String);return 6;}
    auto s=(uint32_t*)stats.contents,r=(uint32_t*)list.contents;
    uint32_t amount=*(uint32_t*)count.contents;
    if(amount>=262144)return 7;
    vector<uint32_t> weights(batch);
    for(uint32_t j=0;j<amount;j++){
       uint32_t bits=r[4*j],k=r[4*j+1],t=r[4*j+2],id=r[4*j+3];
       if(k<P||k>D||id>=batch)return 8;
       string word;
       for(int i=0;i<k;i++)word+=(bits>>i&1)?'R':'L';
       weights[id]+=1u<<(D-k);
       cout<<"defer "<<word<<" "<<t<<"\n";
    }
    uint64_t a=0,b=0,work=0;uint32_t last=0;
    for(int i=0;i<batch;i++){
       if(s[4*i+1]!=weights[i]||s[4*i]>(1u<<(D-P))||s[4*i]+s[4*i+1]!=(1u<<(D-P)))return 9;
       a+=s[4*i];b+=s[4*i+1];last=max(last,s[4*i+2]);work+=s[4*i+3];
    }
    double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    cout<<"batch "<<z<<" "<<a<<" "<<b<<" "<<last<<" "<<work<<endl;
    cerr<<z<<" "<<amount<<" "<<dt<<"s "<<work*1e-9/dt<<" G/s"<<endl;
 }}
}}

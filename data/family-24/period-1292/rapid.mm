// Optional randomised screening. Only independent replays can establish an entrance.
#include <iostream>
#include <fstream>
#import <Metal/Metal.h>
#include <cstdio>
#include <string>
#include <vector>
#include <chrono>
#include <stdexcept>
using namespace std;
const char* code=R"msl(
#include <metal_stdlib>
using namespace metal;
kernel void clone(device ushort* all [[buffer(0)]],device const ushort* patch [[buffer(1)]],
                   constant uint& reps [[buffer(2)]],uint tid [[thread_position_in_grid]]){
  all[tid]=patch[(tid/(S*S*reps))*S*S+tid%(S*S)];
}
kernel void watch(device ushort* all [[buffer(0)]],device uint* status [[buffer(1)]],
                   constant uint2& config [[buffer(2)]],device const uint* words [[buffer(3)]],constant uint* mask [[buffer(4)]],device const int* origin [[buffer(5)]],constant uint& reps [[buffer(6)]],uint tid [[thread_position_in_grid]]){
  uint j=config.x+tid, lim=config.y;
  device const uint* a=words+tid*B;
  uint m0=a[0],m1=a[1],m2=a[2],m3=a[3],m4=a[4],m5=a[5],m6=a[6],m7=a[7],m8=a[8],m9=a[9];
  #if B>=14
  uint m10=a[10],m11=a[11],m12=a[12],m13=a[13];
  #if B==18
  uint m14=a[14],m15=a[15],m16=a[16],m17=a[17];
  #endif
  #endif
  device ushort* g=all+tid*(S*S);
  device const int* init=origin+5*(tid/reps);
  int x=init[0],y=init[1],h=init[2];
  uint why=0,peak=uint(init[4]);
  for(uint i=uint(init[3]);i<lim;i+=2){
    #pragma unroll
    for(int d=0;d<2;d++){
      if(x<5||x>=S-5||y<5||y>=S-5){status[tid]=2;return;}
      int p=x+S*y;
      uint z=g[p];
      peak=max(peak,z+1);
      if(z==R-2 && g[p+h*(d==0?4-3*S:-3-4*S)]==5*R-1
         && g[p+h*(d==0?1-4*S:-4-S)]==2*R-1 && g[p+h*(d==0?-1-5*S:-5+S)]==R-3){
         int u=(d==0?S:1)*h,v=(d==0?-1:S)*h;
         uint X=g[p-4*u-3*v],Y=g[p-2*u-5*v],Z=g[p+3*u-3*v];
         if(X<=4*R-6 && X>=3*R-1 && Y<=4*R-5 && Y>=3*R-1 && Z<=R-2
             && g[p+u+v]==0 && g[p-u]==2*R-3 && g[p-u+v]==R-2
             && g[p-3*u-3*v]==X+4 && g[p+2*u-3*v]==Z+R-1){
             uint order=((4*R-6-X)*(R-3)+4*R-5-Y)*(R-1)+R-2-Z;
             status[tid]=mask[min(order,((R-4)*(R-3)*(R-1)-1)-order)]?0:(order<<12|peak<<2|1);return;
         }
      }
      if(z>=32*B){status[tid]=3;return;}
      g[p]=ushort(z+1);
      uint k=z;
      uint v=k<128?(k<64?(k<32?m0:m1):(k<96?m2:m3)):(k<256?(k<192?(k<160?m4:m5):(k<224?m6:m7)):(k<288?m8:m9));
      #if B>=14
      if(k>=320)v=k<384?(k<352?m10:m11):(k<416?m12:m13);
      #if B==18
      if(k>=448)v=k<512?(k<480?m14:m15):(k<544?m16:m17);
      #endif
      #endif
      int l=int((v>>(k&31))&1u)*2-1;
      h*=d==0?l:-l;
      if(d==0)x+=h;else y+=h;
    }
  }
  status[tid]=why;
}
)msl";
int main(int argc,char**argv){@autoreleasepool{
 if(argc!=7)return 1;
 uint32_t blocks=stoul(argv[6]);if(blocks!=10&&blocks!=14&&blocks!=18)return 2;
 uint32_t start=0,limit=stoul(argv[1]),batch=8192,side=184,seed=stoul(argv[2]),repeat=stoul(argv[3]);
 ifstream prefixes(argv[4]),seen(argv[5]);vector<string> heads;string h;
 while(prefixes>>h){if(h.size()>32*blocks||h.find_first_not_of("LR")!=string::npos)return 2;heads.push_back(h);}
 uint32_t n=repeat*heads.size();
 if(n!=uint64_t(repeat)*heads.size()||!seen||!n||!repeat||repeat%256||!limit||limit%2)return 2;
 id<MTLDevice> dev=MTLCreateSystemDefaultDevice();
 if(!dev)return 3;
 NSError* error=nil;
 auto source=[NSString stringWithFormat:@"#define R %d\n#define S %d\n#define B %u\n%s",REF,side,blocks,code];
 auto lib=[dev newLibraryWithSource:source options:nil error:&error];
 if(!lib){fprintf(stderr,"%s\n",error.localizedDescription.UTF8String);return 4;}
 auto pipe=[dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"watch"] error:&error];
 if(!pipe)return 5;
 auto copier=[dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"clone"] error:&error];
 if(!copier||repeat>batch||batch%repeat)return 8;
 auto patch=[dev newBufferWithLength:(batch/repeat)*side*side*2ull options:MTLResourceStorageModeShared];
 auto origin=[dev newBufferWithLength:(batch/repeat)*5*4 options:MTLResourceStorageModeShared];
 vector<int> take((REF-4)*(REF-3)*(REF-1));
 auto queue=[dev newCommandQueue];
 auto grid=[dev newBufferWithLength:2ull*batch*side*side options:MTLResourceStorageModePrivate];
 auto marks=[dev newBufferWithLength:batch*sizeof(uint32_t) options:MTLResourceStorageModeShared];
 if(!queue||!grid||!marks)return 6;
 auto words=[dev newBufferWithLength:batch*4*blocks options:MTLResourceStorageModeShared];
 auto mask=[dev newBufferWithLength:((REF-4)*(REF-3)*(REF-1)/2)*4 options:MTLResourceStorageModeShared];
 int k;while(seen>>k){if(k<0||k>=((REF-4)*(REF-3)*(REF-1)/2))return 2;((uint32_t*)mask.contents)[k]=1;}
 uint64_t counts[4]={};
 auto t0=chrono::steady_clock::now();
 for(uint32_t j=start;j<start+n;j+=batch){@autoreleasepool{
    uint32_t key[]={j,limit};
    auto data=(uint32_t*)words.contents;
    for(uint32_t i=0;i<batch;i++){
        auto &p=heads[min(j+i,n-1)/repeat];
        uint64_t key0=uint64_t(seed)<<32|(j+i);
        for(int u=0;u<blocks;u++){
            uint64_t q=(key0+=0x9e3779b97f4a7c15ULL);
            q=(q^(q>>30))*0xbf58476d1ce4e5b9ULL;
            q=(q^(q>>27))*0x94d049bb133111ebULL;
            data[blocks*i+u]=q^(q>>31);
        }
        for(int u=0;u<p.size();u++){
            auto &d=data[blocks*i+u/32];unsigned b=1u<<(u%32);
            if(p[u]=='R')d|=b;else d&=~b;
        }
    }
    // Simulate each fixed prefix once up to the last even clock
    // before an unknown letter. Discard out-of-frame heads.
    memset(patch.contents,0,patch.length);
    for(uint32_t i=0;i<batch/repeat;i++){
        auto &p=heads[min(j+i*repeat,n-1)/repeat];
        auto g=(uint16_t*)patch.contents+i*side*side;
        int x=side/2,y=x,h=1,t=0,m=0,S=side;
        while(t<limit){
            if(x<5||x>=S-5||y<5||y>=S-5){t=limit;break;}
            int u=x+S*y;
            if(g[u]>=p.size())break;
            int h1=h*(p[g[u]]=='R'?1:-1);
            int v=u+h1;
            if(g[v]>=p.size())break;
            m=max(m,max(g[v],g[u])+1);
            h=h1*(p[g[v]]=='R'?-1:1);
            x+=h1;y+=h;
            ++g[u];++g[v];
            t+=2;
        }
        auto q=(int*)origin.contents+5*i;
        q[0]=x;q[1]=y;q[2]=h;q[3]=t;q[4]=m;
    }
    auto call=[queue commandBuffer];
    auto clear=[call blitCommandEncoder];

    [clear fillBuffer:marks range:NSMakeRange(0,marks.length) value:255];
    [clear endEncoding];
    auto init=[call computeCommandEncoder];
    [init setComputePipelineState:copier];
    [init setBuffer:grid offset:0 atIndex:0];[init setBuffer:patch offset:0 atIndex:1];
    [init setBytes:&repeat length:sizeof(repeat) atIndex:2];
    [init dispatchThreads:MTLSizeMake(batch*side*side,1,1) threadsPerThreadgroup:MTLSizeMake(256,1,1)];
    [init endEncoding];
    auto pass=[call computeCommandEncoder];
    [pass setComputePipelineState:pipe];
    [pass setBuffer:grid offset:0 atIndex:0];
    [pass setBuffer:marks offset:0 atIndex:1];
    [pass setBytes:key length:sizeof(key) atIndex:2];
    [pass setBuffer:words offset:0 atIndex:3];[pass setBuffer:mask offset:0 atIndex:4];
    [pass setBuffer:origin offset:0 atIndex:5];[pass setBytes:&repeat length:sizeof(repeat) atIndex:6];
    [pass dispatchThreads:MTLSizeMake(batch,1,1) threadsPerThreadgroup:MTLSizeMake(64,1,1)];
    [pass endEncoding];
    [call commit];[call waitUntilCompleted];
    if(call.status!=MTLCommandBufferStatusCompleted){fprintf(stderr,"%s\n",call.error.localizedDescription.UTF8String);return 7;}
    auto out=(uint32_t*)marks.contents;
    for(int k=0;k<batch&&j+k<n;k++){
        unsigned id=out[k]>>12,kept=(out[k]>>2)&1023; out[k]&=3u;
        counts[out[k]]++;
        if(out[k]==1 && take.at(id)++<180){
            string v;for(int b=0;b<kept;b++)v+=((data[blocks*k+b/32]>>(b%32))&1)?'R':'L';
            printf("%s\n",v.c_str());
        }
    }
    if((j-start)/batch%64==63||j+batch>=start+n){
        fflush(stdout);
        double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
        fprintf(stderr,"%u %llu %llu %llu %llu %.4f %.2f nominal Gsteps/s\n",j+batch-start,
            counts[0],counts[1],counts[2],counts[3],sec,double(j+batch-start)*limit*1e-9/sec);
    }
 }}
}}

// Optional first pass for 106-letter words at reference thirteen.
// Return every candidate, large count and grid exit to an exact CPU replay.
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
kernel void watch(device uchar* all [[buffer(0)]],device uint* status [[buffer(1)]],
                   constant uint2& config [[buffer(2)]],uint tid [[thread_position_in_grid]]){
  uint j=config.x+tid, lim=config.y;
  uint word=(j*0x7f4a7c15u+0x85a308d3u)&0x7fffffffu;
  uint high=reverse_bits(word)>>1;
  const uint a=(1u<<11)|(1u<<24);
  const uint b=(1u<<5)|(1u<<18)|(1u<<31);
  const uint c=high<<11,e=high>>21;
  device uchar* g=all+tid*(S*S);
  int x=S/2,y=S/2,h=1;
  uint why=0;
  for(uint i=0;i<lim;i+=2){
    #pragma unroll
    for(int d=0;d<2;d++){
      if(x<5||x>=S-5||y<5||y>=S-5){status[tid]=2;return;}
      int p=x+S*y;
      uint z=g[p];
      if(z==11 && g[p+h*(d==0?4-3*S:-3-4*S)]==64
         && g[p+h*(d==0?1-4*S:-4-S)]==25 && g[p+h*(d==0?-1-5*S:-5+S)]==10){
         int u=(d==0?S:1)*h,v=(d==0?-1:S)*h;
         uint X=g[p-4*u-3*v],Y=g[p-2*u-5*v],Z=g[p+3*u-3*v];
         if(X<=46 && X>=38 && Y<=47 && Y>=38 && Z<=11
             && g[p+u+v]==0 && g[p-u]==23 && g[p-u+v]==11
             && g[p-3*u-3*v]==X+4 && g[p+2*u-3*v]==Z+12){
             status[tid]=1;return;
         }
      }
      if(z>=255){status[tid]=3;return;}
      g[p]=uchar(z+1);
      uint k=z>=212?z-212:(z>=106?z-106:z);
      uint v=k<32?a:(k<64?b:(k<96?c:e));
      int l=int((v>>(k&31))&1u)*2-1;
      h*=d==0?l:-l;
      if(d==0)x+=h;else y+=h;
    }
  }
  status[tid]=why;
}
)msl";
int main(int argc,char**argv){@autoreleasepool{
 if(argc!=6)return 1;
 uint32_t start=stoul(argv[1]), n=stoul(argv[2]),limit=stoul(argv[3]),batch=stoul(argv[4]),side=stoul(argv[5]);
 if(!n||!batch||batch%64||n%batch||side<16||side>320||!limit||limit%2||uint64_t(start)+n>(1ull<<31))return 2;
 id<MTLDevice> dev=MTLCreateSystemDefaultDevice();
 if(!dev)return 3;
 NSError* error=nil;
 auto source=[NSString stringWithFormat:@"#define S %d\n%s",side,code];
 auto lib=[dev newLibraryWithSource:source options:nil error:&error];
 if(!lib){fprintf(stderr,"%s\n",error.localizedDescription.UTF8String);return 4;}
 auto pipe=[dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"watch"] error:&error];
 if(!pipe)return 5;
 auto queue=[dev newCommandQueue];
 auto grid=[dev newBufferWithLength:uint64_t(batch)*side*side options:MTLResourceStorageModePrivate];
 auto marks=[dev newBufferWithLength:batch*sizeof(uint32_t) options:MTLResourceStorageModeShared];
 if(!queue||!grid||!marks)return 6;
 uint64_t counts[4]={};
 auto t0=chrono::steady_clock::now();
 for(uint32_t j=start;j<start+n;j+=batch){@autoreleasepool{
    uint32_t key[]={j,limit};
    auto call=[queue commandBuffer];
    auto clear=[call blitCommandEncoder];
    [clear fillBuffer:grid range:NSMakeRange(0,grid.length) value:0];
    [clear fillBuffer:marks range:NSMakeRange(0,marks.length) value:255];
    [clear endEncoding];
    auto pass=[call computeCommandEncoder];
    [pass setComputePipelineState:pipe];
    [pass setBuffer:grid offset:0 atIndex:0];
    [pass setBuffer:marks offset:0 atIndex:1];
    [pass setBytes:key length:sizeof(key) atIndex:2];
    [pass dispatchThreads:MTLSizeMake(batch,1,1) threadsPerThreadgroup:MTLSizeMake(64,1,1)];
    [pass endEncoding];
    [call commit];[call waitUntilCompleted];
    if(call.status!=MTLCommandBufferStatusCompleted){fprintf(stderr,"%s\n",call.error.localizedDescription.UTF8String);return 7;}
    auto out=(uint32_t*)marks.contents;
    for(int k=0;k<batch;k++){
        if(out[k]>3)return 8;
        counts[out[k]]++;
        if(out[k])printf("%u %u\n",j+k,out[k]);
    }
    if((j-start)/batch%64==63||j+batch==start+n){
        fflush(stdout);
        double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
        fprintf(stderr,"%u %llu %llu %llu %llu %.4f %.2f Gsteps/s\n",j+batch-start,
            counts[0],counts[1],counts[2],counts[3],sec,double(j+batch-start)*limit*1e-9/sec);
    }
 }}
}}

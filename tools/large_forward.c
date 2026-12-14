/* Independent blank replay for a long cycle. A second head follows the saved
   readings one period behind. Compare every translated departure and retain
   the last disagreement for each clock. No reverse steps or fitted drifts. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#define M 16384
static int gaps[4*M];
static uint8_t tape[2*M][2*M];
static void move(int *x,int *y,int *h,char turn){
    *h=(*h+(turn=='L'?3:1))%4;
    switch(*h){case 0:++*y;break;case 1:++*x;break;case 2:--*y;break;default:--*x;}
}
int main(int argc,char **argv){
    assert(argc==3);
    FILE *f=fopen(argv[1],"r");assert(f);
    int p,dx,dy,path,pose,full,witness,X,Y,H,fx,fy,fh,wind;
    char word[17];
    assert(fscanf(f,"%16s%d%d%d%d%d%d%d%d%d%d%d%d%d%d",word,&p,&dx,&dy,
        &path,&pose,&full,&witness,&X,&Y,&H,&fx,&fy,&fh,&wind)==15);
    fclose(f);
    assert(p>0 && p<=40000000 && witness>=p && witness<=500000000 && path>0 && pose>=path && full>=pose && full<=witness);
    const int length=(int)strlen(word);
    assert((length==15 || length==16) && strspn(word,"LR")==strlen(word) && abs(dx)<=p && abs(dy)<=p && (dx||dy));
    const int start=path-1,n=full+p-start;
    uint8_t *reads=malloc(n);assert(reads);
    f=fopen(argv[2],"rb");assert(f);
    assert(fread(reads,1,n,f)==(size_t)n && fgetc(f)==EOF);fclose(f);
    int slope=dx==dy ? 1 : -1;
    int x=0,y=0,h=0,first=0,second=0,third=0,net=0;
    for(int i=0;i<full+2*p;i++){
        assert(abs(x)<M && abs(y)<M);
        uint8_t *c=&tape[y+M][x+M];
        if(i==start)assert(x==X && y==Y && h==H);
        if(i==full)assert(x==fx && y==fy && h==fh);
        if(i>=start && i<full+p)assert(*c==reads[i-start]);
        if(i>=full && i<full+p)net+=word[*c]=='R'?1:-1;
        if(i>=start+p){
            int k=i-p;
            int bad=x!=X+dx || y!=Y+dy;
            if(bad)first=k+1;
            bad|=h!=H;
            if(bad)second=k+1;
            if(bad || *c!=reads[k-start])third=k+1;
            move(&X,&Y,&H,word[reads[k-start]]);
        }
        char turn=word[*c];
        *c=(*c+1)%length;
        int u=y-slope*x;
        move(&x,&y,&h,turn);
        if(i>=full && i<full+p){
            int v=y-slope*x;
            int k=(u<v?u:v)+2*M;
            assert(k>=0 && k<4*M);
            ++gaps[k];
        }
    }
    assert(x==fx+2*dx && y==fy+2*dy && h==fh && net==4*wind);
    assert(first==path && second==pose && third==full);
    printf("%s %d %d %d %d %d %d %d\n",word,first,second,third,x,y,h,wind);
    int sum=0;
    for(int i=0;i<4*M;++i)if(gaps[i]){
        printf("%d,%d\n",i-2*M,gaps[i]);
        sum+=gaps[i];
    }
    assert(sum==p);
    free(reads);
}

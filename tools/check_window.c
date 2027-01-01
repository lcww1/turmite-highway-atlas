/* Independent forward walk. Write readings at onset and a complete rectangular
   tape image at the chosen block origin. Cells outside the rectangle are zero. */
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#ifdef LARGE_BOARD
#define MID 40960
#else
#define MID 16384
#endif
#ifdef WIDE_TAPE
typedef uint16_t Colour;
#define COLOUR_LIMIT 2048
#else
typedef uint8_t Colour;
#define COLOUR_LIMIT 255
#endif

int main(int argc,char **argv) {
    if (argc!=7) return 2;
    const char *word = argv[1];
    const size_t n = strlen(word);
    if (!n || n>COLOUR_LIMIT || strspn(word,"LR")!=n) return 2;
    const int64_t start = atoll(argv[2]), end = atoll(argv[3]), snapshot = atoll(argv[4]);
    if (start<0 || end<=start || end>INT64_C(100000000000) ||
        (snapshot!=-1 && (snapshot<start || snapshot>=end))) return 2;
    Colour (*field)[2*MID] = calloc(2*MID, sizeof(*field));
    if (!field) return 7;
    int x=0,y=0,h=0,xmin=0,ymin=0,xmax=0,ymax=0;
    const int ex[]={0,1,0,-1},ny[]={1,0,-1,0};
    FILE *out=fopen(argv[5],"w");
    if (!out) return 1;
    fputs("step,x,y,incoming_heading,read\n",out);
    for (int64_t step=0;step<end;++step) {
        if (abs(x)>=MID || abs(y)>=MID) return 3;
        if (step==snapshot) {
            FILE *f=fopen(argv[6],"wb");
            if (!f) return 4;
            printf("step %" PRId64 " head %d %d %d bounds %d %d %d %d\n",step,x,y,h,xmin,ymin,xmax,ymax);
            size_t width=xmax-xmin+1;
            for (int j=ymin;j<=ymax;++j)
                if (fwrite(&field[j+MID][xmin+MID],sizeof(Colour),width,f)!=width) return 5;
            if (fclose(f)) return 6;
        }
        if(x<xmin)xmin=x;
        if(x>xmax)xmax=x;
        if(y<ymin)ymin=y;
        if(y>ymax)ymax=y;
        Colour *s=&field[y+MID][x+MID];
        if(step>=start)fprintf(out,"%" PRId64 ",%d,%d,%d,%d\n",step,x,y,h,*s);
        h=(h+(word[*s]=='R' ? 1:3))&3;
        *s=*s+1==n ? 0 : *s+1;
        x+=ex[h];
        y+=ny[h];
    }
    free(field);
    return fclose(out);
}

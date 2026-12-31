#include "base.h"
extern int clock(void);
typedef U V __attribute__((vector_size(32)));
typedef V Unaligned __attribute__((aligned(1),may_alias));
typedef struct {int a,b;} Pair;
static Pair *graph(int m,int *p) {
    int *f=calloc(m,sizeof(int)),*g=calloc(m,sizeof(int));
    for(int c=0;c<m;c++) g[c]=1;
    for(int i=3;i<=m;i++){
        U inv=((1ULL<<32)+i-1)/i;
        // ceil reciprocal exact since i*(2*m) < 2^32
        for(int j=0;j<m;j++){
            unsigned a=f[j]+j+1,b=g[j]+j+1;
            f[j]=a-(unsigned)((a*inv)>>32)*i;
            g[j]=b-(unsigned)((b*inv)>>32)*i;
        }
    }
    Pair *e=calloc(m+16,sizeof(Pair));
    for(int j=0;j<m;j++) e[j]=(Pair){p[f[j]],p[g[j]]};
    free(f);free(g);return e;
}
static inline V edge(unsigned char *x,Pair e) {
    return *(Unaligned*)(x+e.a)&*(Unaligned*)(x+e.b);
}
static inline V plus(V *a,V b,V c) {
    V u=*a^b,v=(*a&b)|(c&u);
    *a=u^c;return v;
}
#define L1(t) plus(&w[0],edge(x,e[j+t]),edge(x,e[j+t+1]))
#define L2(t) plus(&w[1],L1(t),L1(t+2))
#define L3(t) plus(&w[2],L2(t),L2(t+4))
#define L4(t) plus(&w[3],L3(t),L3(t+8))

static U used,exact;
static void stats(unsigned char *x,Pair *e,int m,U base,int threshold) {
    V w[4]={0},sat={0};
    for(int j=0;j<m;j+=16) {
        sat|=L4(0);
        if((j+16)%1024==0 || j+16>=m) {
            V lt={0};
            for(int i=0;i<4;i++)
                lt=((threshold>>i)&1) ? ~w[i]|lt : ~w[i]&lt;
            lt&=~sat;
            if(!(lt[0]|lt[1]|lt[2]|lt[3])) {
                used+=j+16<m?j+16:m;
                if(j+16>=m) exact++;
                return;
            }
            if(j+16>=m) {
                for(int i=0;i<4;i++) if(lt[i]) {
                    int bit=__builtin_ctzll(lt[i]);
                    int cnt=0;
                    for(int b=0;b<4;b++) cnt+=((w[b][i]>>bit)&1)<<b;
                    printf("CANDIDATE n=%llu W=%d\n",base+2*(64*i+bit),cnt);
                    fflush(0);exit(2);
                }
            }
        }
    }
}
enum {CHUNK=1<<20};
int main(int argc,char **argv) {
  for(int t=1;t<argc;t++){
    int k=atoi(argv[t]),m=k*k*k,tm=clock();
    if(k<18||k>36||2ULL*m*m>=(1ULL<<32)) exit(1);
    int *p=first_primes(m);
    Pair *raw=graph(m,p),*e=calloc(m+16,sizeof(Pair));
    int pad=(p[m-1]+1)/2, size=pad+CHUNK+512, stride=size/8+64;
    unsigned char *good=calloc(size,1),*map=calloc(stride*9,1);
    for(int j=0;j<m;j++){
        int a=pad-(raw[j].a+1)/2,b=pad-(raw[j].b+1)/2;
        e[j]=(Pair){a/8+(a%8)*stride,b/8+(b%8)*stride};
    }
    for(int j=m;j%16;j++) e[j]=(Pair){8*stride,8*stride};
    printf("START k=%d M=%d pmax=%d\n",k,m,p[m-1]);fflush(0);
    used=exact=0;
    U begin=1ULL<<k,end=begin*2;
    int chunk=begin/2<CHUNK?(int)(begin/2):CHUNK;
    int *div=first_primes(30000);
    for(U lo=begin;lo<end;lo+=2*chunk){
        U first=lo-2*pad+1;
        __builtin_memset(good,1,size);
        for(int j=0;j<30000;j++) {
            U q=div[j];if(q*q>=first+2*size)break;
            U a=(first+q-1)/q;if(a<q)a=q;a|=1;
            for(U i=(q*a-first)/2;i<size;i+=q)good[i]=0;
        }
        for(int i=0;i<size-8;i+=8){
            U z;__builtin_memcpy(&z,good+i,8);
            map[i/8]=__builtin_ia32_pext_di(z,0x0101010101010101ULL);
        }
        for(int r=1;r<8;r++) for(int i=0;i<size/8;i++)
            map[r*stride+i]=(map[i]>>r)|(map[i+1]<<(8-r));
        for(int i=0;i<chunk;i+=256)stats(map+i/8,e,m,lo+2*i,k/3);
        if(((lo-begin)/(2*chunk))%64==63 || lo+2*chunk==end){
            printf("k=%d start=%llu through=%llu lower=%d complete256=%llu meanSteps=%llu ms=%d\n",k,begin,lo+2*chunk-2,k/3,exact,used/((lo+2*chunk-begin)/512),clock()-tm);fflush(0);
        }
    }
    free(div);free(p);free(e);free(raw);free(good);free(map);
  }
}

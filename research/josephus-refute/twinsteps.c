extern int printf(const char*,...);
extern long long atoll(const char*);
typedef unsigned long long U;
static unsigned p[150000],a[100001],b[100001];
static char mark[1600001];
static inline unsigned step(unsigned x,unsigned i,U inv){
 // q below equals floor(x/i) or is exactly one lower, since x<2^32.
 unsigned q=(x*inv)>>32, rem=x-q*i;
 if(rem>=i) rem-=i;
 return rem+1;
}
int main(int argc,char **argv){
 int len=0;
 for(int i=3;i<=1600000;i+=2)if(!mark[i]){
   p[++len]=i;
   for(int y=3*i;y<=1600000;y+=2*i)mark[y]=1;
 }
 int prev=0;
 for(int t=1;t<argc;t++){
   U n=atoll(argv[t]);
   if(n%2||n<262144||n>=(1ULL<<47))return 1;
   int k=63-__builtin_clzll(n),m=k*k*k;
   if(prev!=k){
     for(int c=1;c<=m;c++){a[c]=1;b[c]=2;}
     for(int i=3;i<=m;i++){
       U inv=(1ULL<<32)/i;
       for(int c=1;c<=m;c++){
         a[c]=step(a[c]+c-1,i,inv);
         b[c]=step(b[c]+c-1,i,inv);
       }
     }
     prev=k;
   }

   for(int c=1;c<=m;c++){
     {

       printf("%llu %d %d %u %u %u %u\n",n,k,c,a[c]-1,b[c]-1,p[a[c]],p[b[c]]);
     }
   }

 }
}

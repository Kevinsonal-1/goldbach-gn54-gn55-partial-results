extern int printf(const char*,...);
extern long long atoll(const char*);
typedef unsigned long long U;
static int prime(U n){
  if(n%2==0)return n==2;
  if(n%3==0)return n==3;
  for(U i=5;i*i<=n;i+=6) if(n%i==0 || n%(i+2)==0)return 0;
  return n>1;
}
static int label[65537];
int main(int argc,char **argv){
  for(int j=1,p=3;j<=65536;p+=2)if(prime(p))label[j++]=p;
  for(int t=1;t<argc;t++){
    U n=atoll(argv[t]);
    if(n<262144 || n%2 || n>=(1ULL<<41))return 1;
    int k=63-__builtin_clzll(n),m=k*k*k,W=0;
    printf("n=%llu k=%d M=%d lastPrime=%d\n",n,k,m,label[m]);
    for(int c=m;c>=1;c--){
      unsigned a=1,b=2;
      for(unsigned i=3;i<=(unsigned)m;i++){a=1+(a+c-1)%i;b=1+(b+c-1)%i;}
      if(prime(n-label[a])&&prime(n-label[b])){
        ++W;printf("%d %u %u %d %d\n",c,a-1,b-1,label[a],label[b]);
      }
    }
    printf("W=%d threshold=%d\n",W,k/3);
  }
}

extern int printf(const char*,...);
extern void *calloc(unsigned long long,unsigned long long);
extern int atoi(const char*);
extern void free(void*);
extern int fflush(void*);
extern void exit(int);
typedef unsigned long long U;
static int *first_primes(int m) {
    int B = 24*m+100;
    char *no=calloc(B,1);
    int *p=calloc(m,sizeof(int)),j=0;
    for (int i=3;i<B&&j<m;i+=2) if (!no[i]) {
        p[j++]=i;
        for (int a=i;a<= (B-1)/i && a*i<B;a+=2) no[a*i]=1;
    }
    if (j<m) exit(1);
    free(no);
    return p;
}

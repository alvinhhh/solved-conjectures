/* Positive control, part 2: runs the UNMODIFIED functions of inner.c (main renamed) along the deletion chains of one 9-point family U. */
#define main a_main
#include "inner.c"
#undef main
static u128 tgt; static int tu,tN; static long next_,hit; static int in9=0;
static int has(S*s,u128 c){for(long i=0;i<s->cap;i++)if(s->k[i]==(c|B(127)))return 1;return 0;}
static u128 del(int n,u128 U,int v){u128 r=0;for(u128 x=U;x;x&=x-1){int i=ctz(x),a[3],k=1;for(int j=0;j<3;j++){a[j]=tv[i][j];if(a[j]==v)k=0;if(a[j]>v)a[j]--;}if(k)r|=B(T(a[0],a[1],a[2]));}return r;}
static void w9(u32 L){next_++;u128 U=base|((u128)L<<C3(m));if(pc(U)!=tu||Nof(9,U)!=tN)return;long a;if(canon(9,U,&a)!=tgt)return;hit++;em9(L);}
static int th[10]={0,0,0,0,0,0,13,24,40,0};
/* is canonical n-family c reached through inner.c's filters, using only its own minimal-deletion parents? */
static int reach(int n,u128 c){int f0=Nof(n,c)+2*pc(c);if(f0>th[n]){printf("  n=%d f=%d > %d PRUNED\n",n,f0,th[n]);return 0;}
 if(n==6)return 2*pc(c)<=13;
 int f[9],mn=999,ok=0;dels(n,c,f);for(int v=0;v<n;v++)if(f[v]<mn)mn=f[v];
 for(int v=0;v<n;v++)if(f[v]==mn){long a;u128 p=canon(n-1,del(n,c,v),&a);int r=reach(n-1,p),e=0;long ex=0;
  if(r){S s=mk(1<<18);out=&s;ecount=0;extend(n-1,p,th[n]-Nof(n-1,p)-2*pc(p),1,2,emC);ex=ecount;e=has(&s,c);free(s.k);free(s.aut);}
  printf("  n=%d f%d=%d<=%d, delete v=%d -> f%d=%d<=%d; parent reached %d; ext+emC %ld extensions, target emitted %d\n",n,n,f0,th[n],v,n-1,mn,th[n-1],r,ex,e);ok|=r&&e;}
 return ok;}
int main(int ac,char**av){init();FILE*fp=fopen(av[1],"r");u128 U=0;int x,y,z;while(fscanf(fp,"%d %d %d",&x,&y,&z)==3)U|=B(T(x,y,z));
 long a;tu=pc(U);tN=Nof(9,U);tgt=canon(9,U,&a);printf("u=%d N=%d 5N+12u=%d (<=368: %d) aut=%ld\n",tu,tN,5*tN+12*tu,5*tN+12*tu<=368,a);
 int f[9];dels(9,U,f);for(int v=0;v<9;v++)printf("f8[%d]=%d ",v,f[v]);puts("");
 u128 sh=0;for(int q=0;q<126;q++)if(!(qt[q]&U))sh|=qt[q];u128 R=(B(84)-1)&~sh;int b=45-tu-tN;
 for(int d=0;d<3;d++){nodes=0;int r=cover(R,b-d,0,0);printf("direct cover(|R|=%d,b=%d)=%d nodes %ld\n",pc(R),b-d,r,nodes);}
 int all=0;for(int v=0;v<9;v++){if(f[v]>40){printf("v=%d: f8=%d>40, not a chain\n",v,f[v]);continue;}long a8;u128 p=canon(8,del(9,U,v),&a8);printf("v=%d chain:\n",v);int r=reach(8,p);
  if(!r){puts("  8-class NOT reached");continue;}
  for(TOT=45;TOT>=44;TOT--){s9=mk(1<<12);next_=hit=n9=nq1=nB=sol=nodes=ecount=0;extend(8,p,368-5*Nof(8,p)-12*pc(p),5,12,w9);
   printf("  8->9 TOT=%d: %ld extensions, %ld are target; em9 budget>=0 %ld prefilter %ld unique %ld SOLUTIONS %ld nodes %ld\n",TOT,next_,hit,nB,nq1,n9,sol,nodes);if(TOT==45)all+=sol>0;free(s9.k);free(s9.aut);}}
 printf("deletion vertices whose full chain ends in an accepted 45 solution: %d\n",all);}

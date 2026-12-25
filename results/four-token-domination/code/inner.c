#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef unsigned __int128 u128; typedef unsigned u32;
#define C2(b) ((b)*((b)-1)/2)
#define C3(c) ((c)*((c)-1)*((c)-2)/6)
static int P(int a,int b){return a<b?C2(b)+a:C2(a)+b;}
static int T(int a,int b,int c){int t; if(a>b){t=a;a=b;b=t;} if(b>c){t=b;b=c;c=t;} if(a>b){t=a;a=b;b=t;} return C3(c)+C2(b)+a;}
static int tv[84][3],pv[36][2],qv[126][4]; static u128 qt[126],pt[36]; static u64 tp[84]; static int nq[10];
#define B(i) ((u128)1<<(i))
static int pc(u128 x){return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64));}
static int ctz(u128 x){return (u64)x?__builtin_ctzll((u64)x):64+__builtin_ctzll((u64)(x>>64));}
static void init(){for(int c=0;c<9;c++)for(int b=0;b<c;b++){pv[P(b,c)][0]=b;pv[P(b,c)][1]=c;for(int a=0;a<b;a++){int i=T(a,b,c);tv[i][0]=a;tv[i][1]=b;tv[i][2]=c;tp[i]=1ull<<P(a,b)|1ull<<P(a,c)|1ull<<P(b,c);}}
 int k=0;for(int d=0;d<9;d++){for(int c=0;c<d;c++)for(int b=0;b<c;b++)for(int a=0;a<b;a++){qv[k][0]=a;qv[k][1]=b;qv[k][2]=c;qv[k][3]=d;qt[k]=B(T(a,b,c))|B(T(a,b,d))|B(T(a,c,d))|B(T(b,c,d));k++;}nq[d+1]=k;}
 for(int i=0;i<84;i++)for(int p=0;p<36;p++)if(tp[i]>>p&1)pt[p]|=B(i);}
static int Nof(int n,u128 U){int r=0;for(int i=0;i<nq[n];i++)r+=!(qt[i]&U);return r;}
/* f of deletion of each vertex */
static void dels(int n,u128 U,int*f){int d[9]={0},m[9]={0},N=0,u=pc(U);for(u128 x=U;x;x&=x-1){int i=ctz(x);d[tv[i][0]]++;d[tv[i][1]]++;d[tv[i][2]]++;}
 for(int i=0;i<nq[n];i++)if(!(qt[i]&U)){N++;for(int j=0;j<4;j++)m[qv[i][j]]++;} for(int v=0;v<n;v++)f[v]=(N-m[v])+2*(u-d[v]);}
/* canonical form: invariant-ordered vertices, all consistent orders */
static u64 mix(u64 x){x^=x>>31;x*=0x9E3779B97F4A7C15ull;x^=x>>29;x*=0xBF58476D1CE4E5B9ull;return x^x>>32;}
static int cn,cls[9],lab[9]; static u128 cU,best; static long cnt; static int first;
static void rec(int pos,int used){ if(pos==cn){u128 I=0;for(u128 x=cU;x;x&=x-1){int i=ctz(x);I|=B(T(lab[tv[i][0]],lab[tv[i][1]],lab[tv[i][2]]));} if(first||I<best){best=I;cnt=1;first=0;}else if(I==best)cnt++;return;}
 for(int v=0;v<cn;v++)if(!(used>>v&1)&&cls[v]==pos){lab[v]=pos;/*class positions*/ }
 /* class whose block contains pos */
 int c=-1;for(int v=0;v<cn;v++)if(cls[v]<=pos&&cls[v]>c)c=cls[v];
 for(int v=0;v<cn;v++)if(!(used>>v&1)&&cls[v]==c){lab[v]=pos;rec(pos+1,used|1<<v);}}
static u128 canon(int n,u128 U,long*aut){int cd[9][9]={{0}};u64 h[9],g[9];for(u128 x=U;x;x&=x-1){int i=ctz(x);int a=tv[i][0],b=tv[i][1],c=tv[i][2];cd[a][b]++;cd[b][a]++;cd[a][c]++;cd[c][a]++;cd[b][c]++;cd[c][b]++;}
 int f[9];dels(n,U,f);for(int v=0;v<n;v++){int d=0;for(int w=0;w<n;w++)d+=cd[v][w];h[v]=mix(1000*f[v]+d);}
 for(int r=0;r<3;r++){for(int v=0;v<n;v++){g[v]=mix(h[v]*3);for(int w=0;w<n;w++)if(w!=v)g[v]+=mix(h[w]*7+cd[v][w]);}
  for(u128 x=U;x;x&=x-1){int i=ctz(x);u64 s=mix(h[tv[i][0]]+h[tv[i][1]]+h[tv[i][2]]);for(int j=0;j<3;j++)g[tv[i][j]]+=mix(s+11);} memcpy(h,g,sizeof h);}
 for(int v=0;v<n;v++){cls[v]=0;for(int w=0;w<n;w++)cls[v]+=h[w]<h[v];} cn=n;cU=U;first=1;cnt=0;rec(0,0);*aut=cnt;return best;}
/* hash set */
typedef struct{u128*k;int*aut;long cap,n;}S; static S mk(long c){S s={calloc(c,16),calloc(c,4),c,0};return s;}
static int add(S*s,u128 U,int a){u64 h=mix((u64)U^mix((u64)(U>>64)+5))&(s->cap-1);u128 K=U|B(127);while(s->k[h]){if(s->k[h]==K)return 0;h=(h+1)&(s->cap-1);}s->k[h]=K;s->aut[h]=a;s->n++;if(s->n*2>s->cap){puts("FULL");exit(1);}return 1;}
/* link extension DFS */
static int m,np,wN,wU,bud; static u128 base; static void(*emit)(u32); static u32 trs[36][8]; static int ntr[36];
static u64 et[28];
/* complete enumeration of link graphs L with wU*|L|+wN*#(independent non-U triples)<=bud.
   Lower bound: a chosen edge's cost is shared by the <=h(e) live triples it hits. */
static void ext(u64 al,u32 und,u32 L,int cost){ if(cost>bud)return; if(!und){emit(L);return;}
 int w[28],bh=-1,be=-1;for(u32 x=und;x;x&=x-1){int e=__builtin_ctz(x),h=__builtin_popcountll(al&et[e]);w[e]=h?wU*840/h:1<<28;if(h>bh){bh=h;be=e;}}
 long lb=0;for(u64 x=al;x;x&=x-1){int t=__builtin_ctzll(x);int mnw=wN*840;for(u32 y=(u32)tp[t]&und;y;y&=y-1){int e=__builtin_ctz(y);if(w[e]<mnw)mnw=w[e];}lb+=mnw;}
 if(lb>(long)(bud-cost)*840)return;
 u32 u2=und&~(1u<<be); ext(al&~et[be],u2,L|1u<<be,cost+wU);
 int c=cost;u64 a2=al;for(u64 x=al&et[be];x;x&=x-1){int t=__builtin_ctzll(x);if(!((u32)tp[t]&u2)){c+=wN;a2&=~(1ull<<t);}} ext(a2,u2,L,c);}
static void extend(int mm,u128 U,int b,int a,int c,void(*e)(u32)){m=mm;np=C2(m);wN=a;wU=c;bud=b;base=U;emit=e;memset(et,0,sizeof et);u64 al=0;for(int i=0;i<C3(m);i++)if(!(U>>i&1)){al|=1ull<<i;for(int p=0;p<np;p++)if(tp[i]>>p&1)et[p]|=1ull<<i;}ext(al,(1u<<np)-1,0,0);}
static S s6,s7,s8; static S*out; static int thr; static long ecount;
static void emC(u32 L){ecount++;int n=m+1;u128 U=base|((u128)L<<C3(m));int f[9];dels(n,U,f);for(int v=0;v<m;v++)if(f[v]<f[m])return;long a;u128 c=canon(n,U,&a);add(out,c,a);}
static long fact(int n){return n<2?1:n*fact(n-1);}
static void inc(S*small,S*big,int n,int tsm,long*lhs,long*lab_){*lhs=0;*lab_=0;for(long i=0;i<big->cap;i++)if(big->k[i]){u128 U=big->k[i]&~B(127);int f[9];dels(n,U,f);int k=0;for(int v=0;v<n;v++)k+=f[v]<=tsm;long o=fact(n)/big->aut[i];*lhs+=o*k;*lab_+=o;}}
static long l7;static void lab7(int i,u128 U,int c){ if(c>24)return; if(i==35){l7++;return;} int d=0; for(int q=0;q<nq[7];q++)if((qt[q]>>i&1)&&!(qt[q]>>(i+1))&&!(qt[q]&U))d++; lab7(i+1,U,c+d); lab7(i+1,U|B(i),c+2);}
/* stage 9 */
static long n9,nB,sol,nodes; static int TOT=44; static long hist[60][60];
static int cover(u128 R,int b,u32 nop,u128 noq){nodes++;if(!R)return 1;if(b<=0||pc(R)>7*b)return 0;int mx=0;int cp[36],cq[126];
 for(int p=0;p<36;p++){cp[p]=pc(pt[p]&R);if(cp[p]>mx)mx=cp[p];}for(int q=0;q<126;q++){cq[q]=pc(qt[q]&R);if(cq[q]>mx)mx=cq[q];}
 if(pc(R)>mx*b)return 0;(void)noq;
 int bt=-1,bs=1<<30;for(u128 x=R;x;x&=x-1){int t=ctz(x),s=0;for(int p=0;p<36;p++)if(tp[t]>>p&1)s+=cp[p]*cp[p];for(int q=0;q<126;q++)if(qt[q]>>t&1)s+=cq[q]*cq[q];if(s<bs){bs=s;bt=t;}}
 for(int k=7;k>=1;k--){for(int p=0;p<36;p++)if(cp[p]==k&&(pt[p]>>bt&1))if(cover(R&~pt[p],b-1,0,0))return 1;for(int q=0;q<126;q++)if(cq[q]==k&&(qt[q]>>bt&1))if(cover(R&~qt[q],b-1,0,0))return 1;}
 return 0;}
static S s9;
static long nq1;
static void em9(u32 L){ecount++;u128 U=base|((u128)L<<C3(m));int u=pc(U),N=0;u128 sh=0;for(int q=0;q<126;q++)if(!(qt[q]&U)){N++;sh|=qt[q];}
 if(5*N+12*u>368){puts("BUG");exit(1);}hist[u][N]++;int b=TOT-u-N;if(b<0)return;nB++;u128 R=(B(84)-1)&~sh;int r=pc(R);if(r>7*b)return;
 int mx=4;for(int p=0;p<36;p++){int k=pc(pt[p]&R);if(k>mx)mx=k;}if(r>mx*b)return; /* 4-sets hit <=4; mx>=4 whenever r>4b */
 nq1++;long a;u128 c=canon(9,U,&a);if(!add(&s9,c,a))return;n9++;
 if(cover(R,b,0,0)){sol++;if(sol<20)printf("SOL u=%d N=%d B=%d U=%016llx%016llx\n",u,N,b,(u64)(U>>64),(u64)U);}}
int main(int ac,char**av){init();if(ac>1)TOT=atoi(av[1]);setvbuf(stdout,0,_IOLBF,0);
 s6=mk(1<<14);for(u32 U=0;U<1u<<20;U++){int u=__builtin_popcount(U);if(2*u>13)continue;if(Nof(6,U)+2*u<=13){long a;u128 c=canon(6,U,&a);add(&s6,c,a);}}printf("6pt f<=13 classes %ld\n",s6.n);
 s7=mk(1<<16);out=&s7;for(long i=0;i<s6.cap;i++)if(s6.k[i]){u128 U=s6.k[i]&~B(127);extend(6,U,24-Nof(6,U)-2*pc(U),1,2,emC);}
 long l,la;inc(&s6,&s7,7,13,&l,&la);lab7(0,0,0);printf("7pt f<=24 classes %ld labelled(orbits) %ld labelled(direct DFS) %ld\n",s7.n,la,l7);
 s8=mk(1<<20);out=&s8;long rhs=0;int mn=99;for(long i=0;i<s7.cap;i++)if(s7.k[i]){u128 U=s7.k[i]&~B(127);ecount=0;extend(7,U,40-Nof(7,U)-2*pc(U),1,2,emC);rhs+=ecount*(fact(7)/s7.aut[i]);}
 inc(&s7,&s8,8,24,&l,&la);printf("8pt f<=40 classes %ld labelled %ld; incidence %ld vs %ld\n",s8.n,la,l,8*rhs);
 int h8[60]={0};for(long i=0;i<s8.cap;i++)if(s8.k[i]){u128 U=s8.k[i]&~B(127);h8[pc(U)*0+Nof(8,U)+2*pc(U)]++;}for(int i=0;i<60;i++)if(h8[i])printf("  f8=%d: %d classes\n",i,h8[i]);
 long di=0;s9=mk(1<<22);ecount=0;for(long i=0;i<s8.cap;i++)if(s8.k[i]){u128 U=s8.k[i]&~B(127);extend(8,U,368-5*Nof(8,U)-12*pc(U),5,12,em9);if(++di%100==0){fprintf(stderr,"class %ld ext %ld budget %ld passed %ld uniq %ld nodes %ld sol %ld\n",di,ecount,nB,nq1,n9,nodes,sol);}}
 printf("9pt 5N+12u<=368: extensions %ld; classes needing cover search %ld; extensions with budget>=0 at %d: %ld; cover nodes %ld, SOLUTIONS %ld\n",ecount,n9,TOT,nB,nodes,sol);
 for(int u=0;u<60;u++)for(int N=0;N<60;N++)if(hist[u][N])printf("  u=%d N=%d: %ld\n",u,N,hist[u][N]);
 printf("done %d\n",TOT);}

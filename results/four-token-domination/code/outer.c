/* outer region: all graphs G on 9 vertices, g<=13 edges; is tau(G)<=(159-12g)/7 ? tau=min #4-sets covering all G-independent triples */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef unsigned __int128 W;
static int pi[9][9],pa[36],pb[36],tr[84][3],qd[126]; static u64 tm[84],qm[126]; static W qt[126],one=1;
static int pc(W x){return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64));}
static int adj[9],inv[9],cl[9],ord[9]; static u64 best;
static void rec(int pos,int used,u64 cur){if(pos==9){if(cur<best)best=cur;return;}
 int c=-1;for(int v=0;v<9;v++)if(cl[v]<=pos&&cl[v]>c)c=cl[v]; int tried=0;
 for(int v=0;v<9;v++)if(!(used>>v&1)&&cl[v]==c){int tw=0;for(int w=0;w<v;w++)if(tried>>w&1){int k=~(1<<v|1<<w);if((adj[v]&k)==(adj[w]&k)){tw=1;break;}}
  if(tw)continue;tried|=1<<v;ord[pos]=v;u64 n=cur;for(int i=0;i<pos;i++)if(adj[v]>>ord[i]&1)n|=1ull<<pi[i][pos];rec(pos+1,used|1<<v,n);}}
static u64 mix(u64 x){x^=x>>30;x*=0xBF58476D1CE4E5B9ull;x^=x>>27;x*=0x94D049BB133111EBull;return x^x>>31;}
static u64 canon(u64 G){memset(adj,0,sizeof adj);for(int p=0;p<36;p++)if(G>>p&1){adj[pa[p]]|=1<<pb[p];adj[pb[p]]|=1<<pa[p];}
 u64 h[9],n[9];for(int v=0;v<9;v++){int t=0;for(int w=0;w<9;w++)if(adj[v]>>w&1)t+=__builtin_popcount(adj[v]&adj[w]);h[v]=mix(100*__builtin_popcount(adj[v])+t+1);}
 for(int r=0;r<5;r++){for(int v=0;v<9;v++){n[v]=mix(h[v]+17);for(int w=0;w<9;w++)if(adj[v]>>w&1)n[v]+=mix(h[w]*5+3);}memcpy(h,n,sizeof h);}
 for(int v=0;v<9;v++){cl[v]=0;for(int w=0;w<9;w++)cl[v]+=h[w]<h[v];}best=~0ull;rec(0,0,0);return best;}
static int cmp(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b;return x<y?-1:x>y;}
static long nodes; static W ban;
static int cov(W R,int b){nodes++;if(!R)return 1;if(pc(R)>4*b)return 0;int c[126],mx=0;for(int q=0;q<126;q++){c[q]=pc(qt[q]&R);if(c[q]>mx)mx=c[q];}if(pc(R)>mx*b)return 0;
 /* pair-degree bound: triples containing v, as link edges, need ceil(d/2) blocks per pair */
 {int d[9][9]={{0}};for(int t=0;t<84;t++)if(R>>t&1){int x=tr[t][0],y=tr[t][1],z=tr[t][2];d[x][y]++;d[y][x]++;d[x][z]++;d[z][x]++;d[y][z]++;d[z][y]++;}int s=0;for(int v=0;v<9;v++){int e=0;for(int w=0;w<9;w++)e+=(d[v][w]+1)/2;s+=(e+2)/3;}if((s+3)/4>b)return 0;}
 int bt=-1,bs=1<<30;for(int t=0;t<84;t++)if(R>>t&1){int s=0;for(int q=0;q<126;q++)if(qt[q]>>t&1)s+=c[q]*c[q];if(s<bs){bs=s;bt=t;}}
 for(int k=4;k;k--)for(int q=0;q<126;q++)if(c[q]==k&&(qt[q]>>bt&1)&&cov(R&~qt[q],b-1))return 1;return 0;}
int main(){setvbuf(stdout,0,_IOLBF,0);int k=0;for(int b=0;b<9;b++)for(int a=0;a<b;a++){pi[a][b]=pi[b][a]=k;pa[k]=a;pb[k++]=b;}k=0;for(int a=0;a<9;a++)for(int b=a+1;b<9;b++)for(int c=b+1;c<9;c++){tr[k][0]=a;tr[k][1]=b;tr[k][2]=c;tm[k++]=1ull<<pi[a][b]|1ull<<pi[a][c]|1ull<<pi[b][c];}
 k=0;for(int a=0;a<9;a++)for(int b=a+1;b<9;b++)for(int c=b+1;c<9;c++)for(int d=c+1;d<9;d++){int z[4]={a,b,c,d};for(int i=0;i<4;i++)for(int j=0;j<i;j++)qm[k]|=1ull<<pi[z[i]][z[j]];for(int t=0;t<84;t++)if(!(tm[t]&~qm[k]))qt[k]|=one<<t;k++;}
 u64*L=calloc(1,8),*M;long n=1;
 for(int g=0;g<=13;g++){int q=(159-12*g)/7;long sv=0;nodes=0;for(long i=0;i<n;i++){W R=0;for(int t=0;t<84;t++)if(!(tm[t]&L[i]))R|=one<<t;
   if(cov(R,q)){sv++;int i4=0;for(int j=0;j<126;j++)i4+=!(qm[j]&L[i]);printf("  SURVIVOR g=%d qmax=%d i3=%d i4=%d tau(q-1)ok=%d edges",g,q,pc(R),i4,q>0?cov(R,q-1):0);for(int p=0;p<36;p++)if(L[i]>>p&1)printf(" %d%d",pa[p],pb[p]);puts("");}}
  printf("g=%d graphs=%ld qmax=%d survivors=%ld nodes=%ld\n",g,n,q,sv,nodes);if(g==13)break;
  M=malloc(8*n*36);long m=0;for(long i=0;i<n;i++)for(int p=0;p<36;p++)if(!(L[i]>>p&1))M[m++]=canon(L[i]|1ull<<p);qsort(M,m,8,cmp);long u=0;for(long i=0;i<m;i++)if(!i||M[i]!=M[u-1])M[u++]=M[i];free(L);L=M;n=u;}
}

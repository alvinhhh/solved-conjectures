// Exact order-eight saturation search. Compile with a C++17 compiler.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;

constexpr int MAX = 20;
using Bits = unsigned;
using Vec = array<int, MAX>;
using Masks = array<Bits, MAX>;
constexpr Bits bit(int i) {return 1u << i;}
int pop(Bits s) {return __builtin_popcount(s);}
int first(Bits s) {return __builtin_ctz(s);}
void require(bool ok) {if (!ok) abort();}

int n, e, group, H, N, L, leaf, F, peaks, b, rows, singles;
// High vertices first, then cubics. Labels on vertices outside this core are set later.
Masks edge;
Vec deg, pre, freehigh, low, take, g, suffix, part, shape;
Masks assigned, allowed;
bool found;
unsigned long long graphs, shapes, attempts, cores, checks;
void flip(int i, int j) {edge[i] ^= bit(j); edge[j] ^= bit(i);}

bool path(const Masks& up, int i, Bits used, int size) {
    if (size >= 8) return true;
    for (Bits s = up[i] & ~used; s; s &= s-1) {
        int j = first(s);
        if (path(up,j,used|bit(j),size+1)) return true;
    }
    return false;
}
bool long_path(int m, bool marked) {
    Masks up{};
    for (int i=0; i<m; ++i) {
        for (Bits s=edge[i]; s; s &= s-1) {
            int j=first(s);
            if (deg[j]>=deg[i]) up[i]|=bit(j);
        }
    }
    for (int i=m-1; i>=0; --i)
        if (path(up,i,bit(i),1+(marked?pre[i]:0))) return true;
    return false;
}
bool insertions(int m, bool marked) {
    for (int j=0; j<m; ++j) for (int i=0; i<j; ++i) if (!(edge[i]&bit(j))) {
        flip(i,j); ++deg[i]; ++deg[j];
        bool ok=long_path(m,marked);
        flip(i,j); --deg[i]; --deg[j];
        if (!ok) return false;
    }
    return true;
}
void full() {
    ++checks;
    int sum=0;
    for (int i=0; i<n; ++i) {
        require(pop(edge[i])==deg[i]);
        sum+=deg[i];
    }
    require(sum==2*e && !long_path(n,false));
    if (!insertions(n,false)) return;
    found=true;
    printf("witness %d %d",n,e);
    for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j)
        if (edge[i]&bit(j)) printf(" %d-%d",i,j);
    puts("");
}
// Pair stubs at different core vertices by adding a separate degree-two vertex.
void match_low(int v) {
    if (v==n) {full(); return;}
    int i=0;
    while (i<F && low[i]==0) ++i;
    require(i<F);
    --low[i];
    for (int j=i+1; j<F && !found; ++j) if (low[j]) {
        --low[j]; flip(i,v); flip(j,v);
        match_low(v+1);
        flip(i,v); flip(j,v); ++low[j];
    }
    ++low[i];
}
void match_pairs(int v, Bits ends) {
    if (!ends) {match_low(v); return;}
    int i=first(ends);
    ends^=bit(i);
    for (Bits s=ends; s && !found; s &= s-1) {
        int j=first(s);
        flip(i,v); flip(v,v+1); flip(v+1,j);
        match_pairs(v+2,ends^bit(j));
        flip(i,v); flip(v,v+1); flip(v+1,j);
    }
}
void test_core() {
    ++attempts;
    for (int u=0; u<H; ++u) {
        low[u]=freehigh[u];
        pre[u]=(u==0 && b ? 2 : int(low[u]>0 || (u==0 && leaf)));
        if (low[u]>singles) return;
    }
    if (long_path(F,true) || !insertions(F,true)) return;
    ++cores;
    int v=F;
    if (leaf) {deg[v]=1; flip(0,v); ++v;}
    for (int i=v; i<n; ++i) deg[i]=2;
    if (b) {flip(0,v); flip(0,v+1); flip(v,v+1); v+=2;}
    Bits ends=0;
    for (int i=H; i<F; ++i) if (pre[i]==2) ends|=bit(i);
    match_pairs(v,ends);
    if (b) {flip(0,v-2); flip(0,v-1); flip(v-2,v-1);}
    if (leaf) flip(0,F);
}

struct Piece {int len, left, right, h, cost; bool cycle;};
vector<Piece> pieces;
// Keep a lexicographically first representative under component symmetries.
bool canonical(int offset) {
    int t=shape[offset];
    auto p=pieces[t];
    auto a=assigned.begin()+offset;
    int m=p.len;
    if (offset>=H+m && shape[offset-m]==t &&
        lexicographical_compare(a,a+m,a-m,a)) return false;
    if (p.left!=p.right) return true;
    for (int shift=0; shift<(p.cycle?m:1); ++shift) {
        for (int sign: {-1,1}) for (int i=0; i<m; ++i) {
            int j=(shift + (sign<0?m-1-i:i))%m;
            if (a[i]!=a[j]) {if (a[j]<a[i]) return false; break;}
        }
    }
    return true;
}

// A core insertion raises one cubic i into the high graph. Replace i by a
// temporary last vertex, using the old cubic prefix bounds for the others.
vector<Bits> links[MAX];
bool prepare() {
    Vec fixed{};
    fixed[0]=leaf+b;
    for (int u=0;u<H;++u) {
        pre[u]=max(fixed[u],int(singles && freehigh[u]));
        for (int j=H;j<F;++j) if (allowed[j]&bit(u)) pre[u]=max(pre[u],g[j]);
    }
    if (!insertions(H,true)) return false;
    Bits saved=edge[H]; int label=pre[H];
    for (int i=H;i<F;++i) {
        links[i].clear();
        Vec incoming{};
        for (int u=0;u<H;++u) {
            incoming[u]=max(fixed[u],int(singles && freehigh[u]));
            for (int j=H;j<F;++j) if (j!=i && (allowed[j]&bit(u)))
                incoming[u]=max(incoming[u],g[j]);
        }
        pre[H]=g[i]-1;
        deg[H]=4;
        for (Bits z=allowed[i];z;z=(z-1)&allowed[i]) {
            if (pop(z)!=take[i]) continue;
            for (int u=0;u<H;++u) {
                pre[u]=((z&bit(u)) && freehigh[u]==1 ? fixed[u] : incoming[u]);
                if (z&bit(u)) edge[u]|=bit(H);
            }
            edge[H]=z;
            bool good=true;
            for (int j=0; j<H && good; ++j) if (!(z&bit(j))) {
                flip(j,H); ++deg[j];
                good=long_path(H+1,true);
                flip(j,H); --deg[j];
            }
            for (int u=0;u<H;++u) edge[u]&=~bit(H);
            if (good) links[i].push_back(z);
        }
        edge[H]=saved; pre[H]=label; deg[H]=3;
        if (links[i].empty()) return false;
    }
    return true;
}

void attach(int i, Bits available) {
    if (i==F) {test_core(); return;}
    for (Bits z: links[i]) {
        if (found) return;
        if (z&~available) continue;
        assigned[i]=z;
        if ((i+1==F || part[i+1]!=part[i]) && !canonical(part[i])) continue;
        Bits next=available;
        for (Bits s=z; s; s &= s-1) {
            int j=first(s);
            flip(i,j);
            if (--freehigh[j]==0) next^=bit(j);
        }
        attach(i+1,next);
        for (Bits s=z; s; s &= s-1) {
            int j=first(s);
            flip(i,j); ++freehigh[j];
        }
    }
}
void generate(int i, int start, int need) {
    if (i==F) {
        if (need) return;
        ++shapes;
        Bits ready=0;
        for (int j=0;j<H;++j) {
            int possible=0;
            for (int k=H;k<F;++k) possible+=bool(allowed[k]&bit(j));
            if (possible+singles<freehigh[j]) return;
            if (freehigh[j]) ready|=bit(j);
        }
        if (prepare()) attach(H,ready);
        return;
    }
    if (need<-(F-i) || need>3*(F-i)) return;
    const bool force_row=(i<H+4*rows);
    for (int t=force_row?0:start; t<(force_row?1:int(pieces.size())) && !found; ++t) {
        auto p=pieces[t]; int m=p.len;
        if (i+m>F) continue;
        bool ok=true;
        for (int j=0; j<m; ++j) {
            int v=i+j;
            part[v]=i; shape[v]=t;
            pre[v]=(j==0?p.left:j==m-1?p.right:0);
            take[v]=(m==1?p.h:1+int(!p.cycle && !pre[v] && (j==0 || j==m-1)));
            low[v]=(m==1?3-p.h:int(pre[v]==1));
            if (low[v]>singles) {ok=false; break;}
            g[v]=(p.cycle?m:max(j+1+p.left,m-j+p.right));
            allowed[v]=0;
            for (int u=0;u<H;++u) {
                if (!freehigh[u] || g[v]+suffix[u]>7) continue;
                if (take[v]==1 && deg[u]>4 && !(peaks==1 && u==0)) continue;
                allowed[v]|=bit(u);
            }
            if (pop(allowed[v])<take[v]) {ok=false; break;}
        }
        if (!ok) continue;
        for (int j=1;j<m;++j) flip(i+j-1,i+j);
        if (p.cycle) flip(i+m-1,i);
        generate(i+m,max(1,t),need-p.cost);
        for (int j=1;j<m;++j) flip(i+j-1,i+j);
        if (p.cycle) flip(i+m-1,i);
    }
}

int high_path(int v, Bits used) {
    int best=1;
    for (Bits s=edge[v]&~used; s; s &= s-1) {
        int u=first(s);
        if (deg[u]>=deg[v]) best=max(best,1+high_path(u,used|bit(u)));
        if (best>=8) break;
    }
    return best;
}
void high_graph() {
    peaks=0;
    int room=0;
    for (int i=0; i<H; ++i) {
        bool peak=true;
        for (Bits s=edge[i];s;s &= s-1) if (deg[first(s)]>deg[i]) peak=false;
        peaks+=peak;
        freehigh[i]=deg[i]-pop(edge[i]);
        if (freehigh[i]>n-H) return;
        room+=freehigh[i];
    }
    if (group && group!=(peaks<=2?1:deg[0]==4?2:3)) return;
    if (leaf && peaks!=1) return;
    if (room<N+leaf || room>3*N+2*L+leaf) return;
    for (int i=0; i<H; ++i) {
        suffix[i]=high_path(i,bit(i));
        if (suffix[i]+(freehigh[i]!=0)>=8) return;
        pre[i]=freehigh[i]?min(7-suffix[i],min(6,N+min(2,L+leaf))):0;
    }
    if (!insertions(H,true)) return;
    ++graphs;
    for (b=0; b<=(peaks==1 && !leaf?min(2,L):0); b+=2) {
        if (freehigh[0]<leaf+b) continue;
        freehigh[0]-=leaf+b;
        for (rows=0; 4*rows<=N && 2*rows+b<=L && !found; ++rows) {
            singles=L-b-2*rows;
            generate(H,1,room-leaf-b-2*singles);
        }
        freehigh[0]+=leaf+b;
    }
}

void high_row(int i);
void high_group(int i, int j, int capacity) {
    if (found || capacity<0 || capacity>n-j) return;
    if (j==H) {high_row(i+1);return;}
    int end=j+1;
    while (end<H && deg[end]==deg[j] && edge[end]==edge[j]) ++end;
    for(int a=0;a<=min(end-j,capacity);++a) {
        for(int v=j;v<j+a;++v) flip(i,v);
        high_group(i,end,capacity-a);
        for(int v=j;v<j+a;++v) flip(i,v);
    }
}
void high_row(int i) {
    if (i==H) {high_graph();return;}
    for (int j=i;j<H;++j) {
        int r=deg[j]-pop(edge[j]);
        if (r<0 || r>=n-i) return;
    }
    high_group(i,i+1,deg[i]-pop(edge[i]));
}
void labels(int i,int cap,int excess) {
    if (excess<0 || excess>(cap-4)*(H-i) || found) return;
    if (i==H) {high_row(0);return;}
    for(int d=4;d<=cap && d<=4+excess;++d) {
        deg[i]=d; labels(i+1,d,excess-d+4);
    }
}
void solve() {
    found=false; graphs=shapes=attempts=cores=checks=0;
    for (leaf=0;leaf<=1 && !found;++leaf)
        for (H=1;H<=n-leaf && !found;++H) for (N=0;N<=n-H-leaf && !found;++N) {
            L=n-H-N-leaf;
            int excess=2*e-4*H-3*N-2*L-leaf;
            if (excess<0 || (group==1 && H>2 && !excess)) continue;
            F=H+N;
            for(int i=H;i<F;++i) deg[i]=3;
            labels(0,n-1,excess);
        }
    printf("%d %d %d %llu %llu %llu %llu %llu %d\n",n,e,group,graphs,shapes,attempts,cores,checks,int(found));
    fflush(stdout);
}

int main(int argc,char** argv) {
    require(argc==5);
    n=atoi(argv[1]); int lo=atoi(argv[2]), hi=atoi(argv[3]); group=atoi(argv[4]);
    require(n>=8 && n<MAX && lo>=0 && hi<=n*(n-1)/2 && lo<=hi && group>=0 && group<=3);
    pieces.push_back({4,2,2,0,4,false});
    for (int h=1;h<=3;++h) pieces.push_back({1,int(h<3),int(h<3),h,2*h-3,false});
    for (int m=2;m<=6;++m) {
        if (m>=3) pieces.push_back({m,0,0,0,m,true});
        for (int l=0;l<=1;++l) for (int r=l;r<=1;++r)
            pieces.push_back({m,l,r,0,m+2-2*l-2*r,false});
    }
    for(e=lo;e<=hi;++e) {solve();if(found)break;}
}

/* C11, standalone. Bits of the witness are a,b,c,w1[2],w2[2],w3[2],z. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define CHECK(x) do { if (!(x)) {fprintf(stderr, "failed at %d\n", __LINE__);exit(1);} } while(0)
static int pair(int x, int y) { return x | (y << 1); }
static int proj(int x, int i) {
    int a=x&1,b=(x>>1)&1,c=(x>>2)&1;
    return pair(a,i==0?b:(i==1?c:b^c)) | (((x>>(3+2*i))&3)<<2);
}
/* An independent table implementation. Find division by reversing each row. */
static uint8_t sm[32][32], sd[32][32];
static uint16_t m[1024][1024], d[1024][1024];
static int iso(int u,int v,int x,int y) {return sm[sd[u][x]][sd[v][y]];}
static int build(int x,int y) {
    int a=x&3,b=y&3;
    int r=x^y;
    if(a!=b)return r;
    int w=(r>>2)&3;
    int t= ((a&1)&(w>>1)) ^ ((a>>1)&(w&1)) ^ (a==2);
    return r ^ (a<<2) ^ (t<<4);
}
static int pack(int x,int y,int divide) {
    int z=(x^y)&519;
    for(int i=0;i<3;i++) {
        int a=proj(x,i),b=proj(y,i);
        int r=divide ? sd[a][b] : sm[a][b];
        CHECK((r&3)==(proj(z,i)&3));
        z ^= ((r>>2)&3)<<(3+2*i);
        z ^= (r>>4)<<9;
    }
    return z;
}
static int inv(int x) {
    int r=x;
    for(int i=0;i<3;i++)r^=(proj(x,i)&3)<<(3+2*i);
    return r;
}
int main(void) {
    for(int x=0;x<32;x++){
        uint32_t seen=0;
        for(int y=0;y<32;y++) {
            int v=build(x,y);
            sm[x][y]=v;sd[x][v]=y;seen|=UINT32_C(1)<<v;
            CHECK(build(x,y)==build(y,x));
        }
        CHECK(seen==UINT32_MAX);
    }
    unsigned uf=0;
    for(int u=0;u<32;u++)for(int v=0;v<32;v++)
    for(int x=0;x<32;x++)for(int y=0;y<32;y++) {
        CHECK(iso(u,v,x,iso(u,v,y,x))==iso(u,v,iso(u,v,x,y),x));
        ++uf;
    }
    printf("order 32: %u isotope-flexibility checks passed\n",uf);
    for(int x=0;x<1024;x++) {
        int seen[1024]={0};
        for(int y=0;y<1024;y++) {
            int t=pack(x,y,0);
            CHECK(!seen[t]++);
            m[x][y]=t;d[x][t]=y;
        }
        CHECK(m[x][0]==x && m[x][inv(x)]==0);
    }
    for(int x=0;x<1024;x++)for(int y=0;y<1024;y++) {
        CHECK(m[x][y]==m[y][x]);
        CHECK(d[x][y]==pack(x,y,1));
        CHECK(m[x][d[x][y]]==y && d[x][m[x][y]]==y);
        CHECK(inv(m[x][y])==m[inv(y)][inv(x)]);
    }
    printf("order 1024: all %d pairs pass loop, commutativity, division, AAIP\n",1024*1024);
    int x=4,y=1,z=2;
    int left=m[x][d[m[y][z]][x]], right=m[d[z][x]][d[y][x]];
    printf("middle Bol at (%d,%d,%d): left %d, right %d\n",x,y,z,left,right);
    CHECK(left==27 && right==539);
    /* The isotope r * s = r (x \ s) has identity x. Its right inverse of r
       is x (r \ x). Check the failure of its inverse law at (y, xz). */
    int s=m[x][z], t=m[y][d[x][s]];
    int jy=m[x][d[y][x]], js=m[x][d[s][x]], jt=m[x][d[t][x]];
    CHECK(m[y][d[x][jy]]==x && m[s][d[x][js]]==x && m[t][d[x][jt]]==x);
    int rhs=m[js][d[x][jy]];
    CHECK(jt==left && rhs==right);
    printf("isotope with identity %d at (%d,%d): left %d, right %d\n",x,y,s,jt,rhs);
}

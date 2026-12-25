#!/usr/bin/env python3
"""Independent check. Part A: brute-force outcomes on heap
multisets, no CGT values. Part B: separate value engine, comparisons by <= both ways."""
import sys
from functools import lru_cache
sys.setrecursionlimit(1000000)

def heap_moves(h, digits):
    # paper Sec 2.1: d_k = b0 + 2 b1 + 4 b2 ; remove k tokens
    res = []
    for k, d in enumerate(digits, start=1):
        rem = h - k
        if rem < 0: continue
        if (d & 1) and rem == 0: res.append(())
        if (d & 2) and rem >= 1: res.append((rem,))
        if (d & 4) and rem >= 2:
            for i in range(1, rem // 2 + 1): res.append((i, rem - i))
    return res

def make_brute(LD, RD):
    @lru_cache(maxsize=None)
    def wins(pos, left):  # does player to move win?
        dg = LD if left else RD
        seen = set()
        for idx, h in enumerate(pos):
            if h in seen: continue
            seen.add(h)
            rest = pos[:idx] + pos[idx+1:]
            for m in heap_moves(h, dg):
                nxt = tuple(sorted(rest + m))
                if not wins(nxt, not left): return True
        return False
    def out(pos):
        pos = tuple(sorted(pos))
        l, r = wins(pos, True), wins(pos, False)
        return "N" if l and r else "L" if l else "R" if r else "P"
    return out

# ---- Part B: value engine
class Eng:
    def __init__(s):
        s.L=[]; s.R=[]; s.tab={}; s.lec={}; s.addc={}
        s.zero=s.mk((),())
    def mk(s,l,r):
        key=(tuple(sorted(set(l))),tuple(sorted(set(r))))
        if key not in s.tab:
            s.tab[key]=len(s.L); s.L.append(key[0]); s.R.append(key[1])
        return s.tab[key]
    def le(s,a,b):
        if a==b: return True
        k=(a,b)
        if k in s.lec: return s.lec[k]
        ok = all(not s.le(b,x) for x in s.L[a]) and all(not s.le(y,a) for y in s.R[b])
        s.lec[k]=ok; return ok
    def simp(s,l,r):
        l=set(l); r=set(r)
        changed=True
        while changed:
            changed=False
            l={a for a in l if not any(b!=a and s.le(a,b) and not (s.le(b,a) and b>a) for b in l)}
            r={a for a in r if not any(b!=a and s.le(b,a) and not (s.le(a,b) and b>a) for b in r)}
            g=s.mk(l,r)
            for a in list(l):
                rv=[x for x in s.R[a] if s.le(x,g)]
                if rv:
                    l.discard(a); l|=set(s.L[rv[0]]); changed=True; break
            if changed: continue
            for b in list(r):
                rv=[x for x in s.L[b] if s.le(g,x)]
                if rv:
                    r.discard(b); r|=set(s.R[rv[0]]); changed=True; break
        return s.mk(l,r)
    def add(s,a,b):
        if a==s.zero: return b
        if b==s.zero: return a
        k=(a,b) if a<b else (b,a)
        if k not in s.addc:
            s.addc[k]=s.simp([s.add(x,b) for x in s.L[a]]+[s.add(a,x) for x in s.L[b]],
                             [s.add(x,b) for x in s.R[a]]+[s.add(a,x) for x in s.R[b]])
        return s.addc[k]
    def neg(s,a):
        return s.mk([s.neg(x) for x in s.R[a]],[s.neg(x) for x in s.L[a]])
    def eq(s,a,b): return s.le(a,b) and s.le(b,a)
    def out(s,a):
        ge,le=s.le(s.zero,a),s.le(a,s.zero)
        return "P" if ge and le else "L" if ge else "R" if le else "N"
    def heaps(s,LD,RD,H):
        g=[s.zero]
        def pos(m):
            v=s.zero
            for c in m: v=s.add(v,g[c])
            return v
        for h in range(1,H+1):
            g.append(s.simp([pos(m) for m in heap_moves(h,LD)],[pos(m) for m in heap_moves(h,RD)]))
        return g

def report(name, ok):
    print(("PASS " if ok else "FAIL ")+name);
    if not ok: BAD.append(name)
BAD=[]
E=Eng(); Z=E.zero
star=E.simp([Z],[Z]); up=E.simp([Z],[star]); dn=E.neg(up)
upstar=E.add(up,star); dnstar=E.neg(upstar)

# convention calibration against values the PAPER states
g=E.heaps((1,4),(1,2),8)
report("paper Ex5.2: 0.14:0.12 G(6)=up, G(5)=down", E.eq(g[6],up) and E.eq(g[5],dn))
g=E.heaps((7,2),(3,1),8)
report("paper Ex5.3: 0.72:0.31 G(6)=2up, G(2)=down", E.eq(g[6],E.add(up,up)) and E.eq(g[2],dn))
g=E.heaps((4,5),(2,2),14)
report("paper Prop8.4: 0.45:0.22 single-heap outcomes P,N,N,L..", "".join(E.out(g[h]) for h in range(1,15))=="PNN"+"L"*11)

G=E.heaps((5,1),(1,7),50)
u=E.neg(G[6])
OUT="".join(E.out(G[h]) for h in range(1,51))
print("outcomes 1..50:",OUT)
F1="NNLNNRNNLNLPNNLNLLNNLNLLNNLNLLLLLNLLLLLNLLLLLN"
report("F1", OUT[:46]==F1)
report("heaps 47..50 are L", OUT[46:]=="LLLL")
NH=[h for h in range(1,47) if F1[h-1]=="N"]
lfw=lambda v: not E.le(v,Z)
report("F2", all(lfw(E.add(G[x],G[y])) for x in NH for y in NH if x<=y and x+y>=45))
report("F3", all(lfw(E.add(G[6],G[y])) for y in range(39,47)))
report("F4", E.eq(G[9],up) and E.eq(G[12],Z) and E.eq(E.add(G[18],G[6]),Z) and E.eq(E.add(G[24],E.add(G[6],G[6])),Z))
report("F5", all(not E.le(G[a],up) for a in [11,17,23,29,32,38,44,50]) and not E.le(E.add(G[30],G[30]),up))
report("F6", not any(E.out(E.add(G[h],G[6]))=="R" and E.out(E.add(E.add(G[h],G[h]),G[6]))=="R" for h in NH))
report("u == {0 | down*} (up-second), u>0, u<up strictly", E.eq(u,E.simp([Z],[dnstar])) and E.out(u)=="L" and E.out(E.add(up,G[6]))=="L")
# u is not n.up or n.up+* for small n ; and not G(a)=k.up/number for any heap
def mul(k,v):
    r=Z
    for _ in range(k): r=E.add(r,v)
    return r
report("u != n.up, n.up+* (n<=6)", all(not E.eq(u,mul(n,up)) and not E.eq(u,E.add(mul(n,up),star)) for n in range(0,7)))
# every L heap a<=50: is G(a) in Z.u ?  list all heaps with G(h) = k u, |k|<=6
ZU=[(h,k) for h in range(1,51) for k in range(-6,7) if E.eq(G[h], mul(k,u) if k>=0 else E.neg(mul(-k,u)))]
print("heaps <=50 with G(h)=k.u, |k|<=6:",ZU)
# alternative generators: is there another pair {a,b} with G(a)>0>G(b) -- only R heap is 6
print("R heaps <=50:",[h for h in range(1,51) if OUT[h-1]=="R"], " P heaps:",[h for h in range(1,51) if OUT[h-1]=="P"])
# grid test as in the paper (m,n<=4) for pairs {18,6},{24,6}
for a,(fa,fb) in ((18,(1,-1)),(24,(2,-1))):
    ok=True
    for m in range(5):
        for n in range(5):
            v=E.add(mul(m,G[a]),mul(n,G[6])); s=m*fa+n*fb
            ok&= E.out(v)==("L" if s>0 else "R" if s<0 else "P")
    report("grid m,n<=4 on {%d,6} f=%s"%(a,(fa,fb)), ok)
# would paper's search range b<a<=13 see anything? any pair within heaps<=13
print("heaps<=13 outcomes:",OUT[:13])
print("canonical sizes: games interned",len(E.L))
# Part A brute force, value-free
out=make_brute((5,1),(1,7))
bo="".join(out((h,)) for h in range(1,31))
report("BRUTE outcomes heaps 1..30 agree with F1", bo==F1[:30])
report("BRUTE (18,6)=P, (12)=P, (24,6,6)=P, (18,18,6)=L, (18,6,6)=R",
       out((18,6))=="P" and out((12,))=="P" and out((24,6,6))=="P" and out((18,18,6))=="L" and out((18,6,6))=="R")
if BAD:
    raise SystemExit("Failed checks: %s" % BAD)
print("All checks passed")

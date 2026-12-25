#!/usr/bin/env python3
"""Finite checks for the partizan octal game 0.51:0.17 (facts F0-F6 of PROOF.md).

Standard library only, single process, a few seconds.  No assert statements are
used, so the checks also run under "python3 -O".  Exit status 0 iff all pass.

    python3 -I -B verify.py
    python3 -I -B -O verify.py

Method: short games are stored as interned ids with their Left and Right option
lists; le(g, h) is the recursive definition of g <= h; canonical forms are
obtained by removing dominated options and bypassing reversible ones.
"""
import sys

sys.setrecursionlimit(100000)
LEFT, RIGHT = (5, 1), (1, 7)          # octal digits d1 d2 of 0.51 and e1 e2 of 0.17
HMAX = 50


def moves(h, digits):
    """Options of one heap h for a code 0.d1d2, as tuples of heaps."""
    out = []
    for k, d in enumerate(digits, 1):
        r = h - k
        if r < 0:
            continue
        if d & 1 and r == 0:
            out.append(())
        if d & 2 and r >= 1:
            out.append((r,))
        if d & 4 and r >= 2:
            out.extend((c, r - c) for c in range(1, r // 2 + 1))
    return out


LO, RO, INTERN = [], [], {}           # game id -> tuple of option ids


def node(ls, rs):
    key = (tuple(sorted(set(ls))), tuple(sorted(set(rs))))
    i = INTERN.get(key)
    if i is None:
        i = len(LO)
        INTERN[key] = i
        LO.append(key[0])
        RO.append(key[1])
    return i


LE = {}


def le(g, h):
    """g <= h iff no Left option of g is >= h and no Right option of h is <= g."""
    if g == h:
        return True
    key = (g << 32) | h
    r = LE.get(key)
    if r is None:
        r = True
        for x in LO[g]:
            if le(h, x):
                r = False
                break
        if r:
            for y in RO[h]:
                if le(y, g):
                    r = False
                    break
        LE[key] = r
    return r


def undominated(opts, left):
    opts = list(opts)
    if left:
        return [a for a in opts if not any(b != a and le(a, b) for b in opts)]
    return [a for a in opts if not any(b != a and le(b, a) for b in opts)]


def canon(ls, rs):
    """Canonical id of {ls | rs}; ls, rs are canonical ids."""
    ls, rs = set(undominated(set(ls), True)), set(undominated(set(rs), False))
    while True:
        g = node(ls, rs)
        hit = False
        for a in ls:
            for ar in RO[a]:
                if le(ar, g):               # a is reversible through ar
                    ls.discard(a)
                    ls.update(LO[ar])
                    hit = True
                    break
            if hit:
                break
        if not hit:
            for b in rs:
                for bl in LO[b]:
                    if le(g, bl):
                        rs.discard(b)
                        rs.update(RO[bl])
                        hit = True
                        break
                if hit:
                    break
        if not hit:
            break
    return node(undominated(ls, True), undominated(rs, False))


ADD, NEG = {}, {}


def add(g, h):
    if g == ZERO:
        return h
    if h == ZERO:
        return g
    if g > h:
        g, h = h, g
    key = (g << 32) | h
    r = ADD.get(key)
    if r is None:
        r = canon([add(x, h) for x in LO[g]] + [add(g, x) for x in LO[h]],
                  [add(x, h) for x in RO[g]] + [add(g, x) for x in RO[h]])
        ADD[key] = r
    return r


def neg(g):
    r = NEG.get(g)
    if r is None:
        r = node([neg(x) for x in RO[g]], [neg(x) for x in LO[g]])
        NEG[g] = r
    return r


def mult(k, g):
    r = ZERO
    for _ in range(k):
        r = add(r, g)
    return r


ZERO = node([], [])
STAR = canon([ZERO], [ZERO])
UP = canon([ZERO], [STAR])
DOWN = neg(UP)
UPSTAR = add(UP, STAR)
DOWNSTAR = neg(UPSTAR)


def position(heaps, g):
    v = ZERO
    for c in heaps:
        v = add(v, g[c])
    return v


def heap_values(hmax):
    g = [ZERO]
    for h in range(1, hmax + 1):
        g.append(canon([position(m, g) for m in moves(h, LEFT)],
                       [position(m, g) for m in moves(h, RIGHT)]))
    return g


def outcome(v):
    ge, le0 = le(ZERO, v), le(v, ZERO)
    return "P" if ge and le0 else "L" if ge else "R" if le0 else "N"


def left_first_wins(v):
    return not le(v, ZERO)


FAILED = []


def check(name, ok):
    print("%-4s %s" % ("PASS" if ok else "FAIL", name))
    if not ok:
        FAILED.append(name)


G = heap_values(HMAX)
U = neg(G[6])
F1 = "NNLNNRNNLNLPNNLNLLNNLNLLNNLNLLLLLNLLLLLNLLLLLN"
OUT = "".join(outcome(G[h]) for h in range(1, 47))
NH = [h for h in range(1, 47) if F1[h - 1] == "N"]
LH = [h for h in range(1, 47) if F1[h - 1] == "L"]
F5 = [11, 17, 23, 29, 32, 38, 44, 50]

check("F0  G(1)=G(2)=*, G(3)=up, G(4)=down+*, G(5)={0,up+*|0}, G(6)={up+*|0}",
      G[1] == STAR and G[2] == STAR and G[3] == UP and G[4] == DOWNSTAR
      and G[5] == canon([ZERO, UPSTAR], [ZERO]) and G[6] == canon([UPSTAR], [ZERO]))
check("F0  u = -G(6) = {0 | down+*}", U == canon([ZERO], [DOWNSTAR]))
check("F1  outcomes of heaps 1..46: " + OUT, OUT == F1)
PAIRS = [(x, y) for x in NH for y in NH if x <= y and x + y >= 45]
check("F2  Left moving first wins (x)+(y) for all %d pairs of N heaps "
      "x <= y <= 46, x+y >= 45" % len(PAIRS),
      len(PAIRS) == 58 and all(left_first_wins(add(G[x], G[y])) for x, y in PAIRS))
check("F3  Left moving first wins (6)+(y), y = 39..46",
      all(left_first_wins(add(G[6], G[y])) for y in range(39, 47)))
check("F4  G(9)=up, G(12)=0, G(18)+G(6)=0, G(24)+2G(6)=0",
      G[9] == UP and G[12] == ZERO and add(G[18], G[6]) == ZERO
      and add(G[24], mult(2, G[6])) == ZERO)
check("F5  Left moving first wins G(a)-up for a = %s" % F5,
      all(not le(G[a], UP) for a in F5))
check("F5  Left moving first wins 2G(30)-up",
      not le(mult(2, G[30]), UP))
check("F6  for no N heap h <= 46 do (h,6) and (h,h,6) both have outcome R",
      not any(outcome(add(G[h], G[6])) == "R"
              and outcome(add(mult(2, G[h]), G[6])) == "R" for h in NH))
REST = [a for a in LH if a not in (3, 9, 18, 24, 30) and a not in F5]
check("cases of Proposition 2: every L heap <= 46 other than 3, 9, 18, 24, 30 and "
      "the F5 list has a-4 of outcome L or P: %s" % REST,
      all(a >= 5 and F1[a - 5] in "LP" for a in REST))
print("-- not needed for the proof (consistency checks)")
check("G(30) <= up (so heap 30 needs the doubled test)", le(G[30], UP))
check("k.u <= up for k = 0..40 (Lemma 2 is proved by hand for all k)",
      all(le(mult(k, U), UP) for k in range(41)))
check("u > 0, up - u > 0, u != k.up for k = 1..12",
      outcome(U) == "L" and outcome(add(UP, G[6])) == "L"
      and all(U != mult(k, UP) for k in range(1, 13)))
check("2G(a) is not <= up for every L heap a <= 50 except 18, 24",
      all(not le(mult(2, G[a]), UP) for a in LH + [47, 48, 49, 50] if a not in (18, 24)))
check("G(h) >= 0 for h = 47..50", all(le(ZERO, G[h]) for h in range(47, 51)))
print("Checks failed" if FAILED else "All checks passed")
sys.exit(1 if FAILED else 0)

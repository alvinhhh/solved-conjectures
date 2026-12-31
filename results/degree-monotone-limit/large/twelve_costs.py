"""Exact checks for the order-twelve bills and the maximum-degree-four bound."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as combos


def require(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


def schedule(q, g, h):
    if h >= 2:
        if g == q-1:
            return -320
        if g >= q-4:
            return -244
        return 0 if g >= 5 else 120
    if g == q-1:
        return -43
    if g == q-2:
        return 6
    if g == q-3:
        return 170
    return 145 if g >= 5 else 175


def paths():
    count = 0
    # The written proof treats all q. This is the finite regression range.
    for q in range(11, 51):
        for m in range(1, q):
            for left in range(2):
                for right in range(2):
                    lows = left+right
                    if (m <= 2 and lows == 2) or (m == q-1 and lows):
                        continue
                    bal = m*43-lows*(283 if m == 1 else 323)
                    for i in range(m):
                        g = max(i+1+left, m-i+right)
                        h = 3-(i > 0)-(i < m-1)-left*(i == 0)-right*(i == m-1)
                        price = schedule(q,g,h)
                        require(g < q and 1 <= h <= 3, "profile")
                        require(price <= 175 and (g < q-3 or price <= 170)
                                and (g < q-2 or price <= 6), "ordinary")
                        if h >= 2:
                            require(price <= 120 and (g < 5 or price <= 0)
                                    and (g < q-4 or price <= -244), "refund")
                        bal += h*price
                    require(bal >= 0 and (bal == 0) == (m == 1 and lows == 1),
                            "ordinary balance",q,m,left,right,bal)
                    count += 1
        m = q-3
        bill = {q-1:Q(-37,2), q-2:6, q-3:170}
        row = [bill.get(max(i+3, m-i+2),115) for i in range(m)]
        require(m*43+sum(row) > 886 and row.count(115) == m-6, "row",q)
    print("ordinary path profiles",count,"rows",40)


def weights():
    a, A, H, L = 43, 529, 203, 443
    require([486*d-1415 for d in range(2,6)] == [-L,a,A,5*H],"weights")
    B, C = 283,400
    W = A+H
    S, F = 2*C-A, 3*C-A
    M = 2*F-W
    N = 2*M-W
    O = 2*N-W
    require((S,F,M,N,O,W) == (271,671,610,488,244,732) and 3*O==W,"tree")
    require(Q(1415,972) == Q(60*22+95,41*22+70) and Q(935,644) < Q(1415,972), "density")
    require(a+B == 2*163 and L-163 == 280 and 280-a == 237
            and B+L-326 == C and 2*C-B == 517 and L-160 == B and L-120==323,"lows")
    require(8*a+2*(Q(-37,2)+6+170+115)==889>2*L,"row")
    require(min(3*a+3*175,4*a+4*145,5*a+3*145)>646,"short")
    require(6*a+4*145>323+488 and 7*a+5*145>976,"two-ended")
    require(9*a+5*145>max(646+86,323+640,976) and 10*a+6*145>1280,"long")
    require(max(6+2*B,360)<W and A+350>3*280 and 4*280-5*H==105,"extra")
    require(3*280<5*H and 120<H and 160<H,"direct")
    for j in range(2,6):
        require(350*(5-j)+105*(j-1)<=1155==5*H+140,"shortfall")
    require(max(203*6,280*5)<486*6-1415 and 486>280,"high")
    require(2*B-37==3*B-320==2*B+6-43==A and 2*B-2*a<A,"isolated")
    require(max(2*B-244,B+12,B+237)<A and 5*B+170<3*A,"pair and triangle")
    require(3*B-A==320 and 2*B-A==37 and 320+74<W,"small")
    require(F+S-W==210 and A-C==129 and S-129==142,"splits")
    require(210+2*142<A and 280+210<A and 3*280-A==311 and 311+142<W,"recipients")
    require(4*C-3*A==13 and (C-B)/2>13,"triangle")
    require(max(6+640,3*(170+2*B-A),630,F+26,320+74,517+210)<W,"large prefix")
    require(F-(175+2*B-A)==459 and min(N,M)>459 and F-175==496,"prefix")
    require(C-237==163 and min(N,M)>326 and F-(145+2*B-A)==489>N,"prefix")
    require(max(3*N-918,2*N-459+120)<W and 2*N-244==W,"two attachments")
    require(4*N-2*W==488<min(459+163,3*163,496),"center pair")
    require(2*517-W==302,"direct branch")
    require(max(560,280+420,630,O+240,O+280,O+420,2*O+120,
                M+74,M+120,302+280,N+240,N+74,N+120,N+O-163+120)<W,"outside")
    require(max(N+74,2*S+13,S+420)<W,"exceptional")
    lower = [280,Q(443,2),160,120]
    slots = lower+[B,C,Q(683,2),Q(357,2),237,-43]
    require(all(sum(t) != A for t in combos(slots,2)),"peak equality")
    require(all(sum(t) != W for t in combos(lower,3)),"nonpeak equality")
    require(5*(1+3+6+12+24)==230 and 5*24*3==360 and 5*22//5==22,"counts")
    require(360+360+230+22==972 and 2*360+3*360+4*230+5*22==2830,"edges")
    print("density",Q(1415,972),"root balance",W-3*O)
def bounded_degree():
    require([79*d-232 for d in range(2,5)] == [-74,5,84], "finite")
    price = {"4":21,"Z":13,"Y":26,"M":39,"Q":52,"T":47,"other":65}
    length = {"4":0,"Z":1,"Y":2,"M":3,"Q":4,"T":1}
    table = {}
    for x,y in combos(price,2):
        if x == y == "4":
            continue
        cost = 74-price[x]-price[y]
        if cost > 0:
            table[x+y] = cost, 10-length[x]-length[y]
    require(table == {"4Z":(40,9),"4Y":(27,8),"4M":(14,7),"4Q":(1,6),"4T":(6,9),
                      "ZZ":(48,8),"ZY":(35,7),"ZM":(22,6),"ZQ":(9,5),"ZT":(14,8),
                      "YY":(22,6),"YM":(9,5),"YT":(1,7)}, "table",table)
    require(3*7==21 and 2*9<42 and 2*48-42==54,"senders")
    require(max(48+15,7+27)<=63 and 2*(54-15)<84,"recipients")
    require(43*57>2430 and Q(116,79)>Q(60,41)>Q(1415,972),"comparison")
    print("maximum degree four", Q(116,79), "positive cases",len(table))


if __name__ == "__main__":
    paths()
    weights()
    bounded_degree()

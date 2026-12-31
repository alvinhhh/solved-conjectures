"""Arithmetic tests for the diameter-nine bound, in units of half a bill."""
from fractions import Fraction
from itertools import combinations_with_replacement


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def price(q, g, h, row=False):
    if h > 1:
        return -976 if g >= q-4 else (0 if g >= 5 else 243)
    if g == q-1:
        return -15 if row else -110
    return {q-2:80, q-5:364}.get(g,576)


def paths():
    count, smallest = 0, None
    for q in range(12,66):
        for m in range(1,q):
            for left in range(2):
                for right in range(2):
                    l = left+right
                    if (l == 2 and m <= 2) or (m == q-1 and l):
                        continue
                    bal = m*110 - l*(596 if m == 1 else 947)
                    for x in range(1,m+1):
                        h = 3-(x>1)-(x<m)-left*(x==1)-right*(x==m)
                        g = max(x+left, m+1-x+right)
                        p = price(q,g,h)
                        check(1<=g<q and 1<=h<=3,"ordinary profile",q,m,x)
                        check(p<=576 and (g<q-2 or p<=80),"input cap")
                        if h>1:
                            check(p<=243 and (g<5 or p<=0) and (g<q-4 or p<=-976),
                                  "multiple high neighbors")
                        bal += h*p
                    if m==1 and l==1:
                        check(bal==0,"T")
                    else:
                        check(bal>0,"path",q,m,left,right,bal)
                        if smallest is None or bal<smallest[0]:
                            smallest = bal,q,m,left,right
                    count += 1
        m = q-3
        bills = [price(q,max(i+2,m+3-i),1,row=True) for i in range(1,m+1)]
        check(m*110+sum(bills)>2*1190 and bills.count(364)<=2,"row",q)
    check(smallest==(8,12,8,0,0),"minimum surplus",smallest)
    print("ordinary profiles",count,"rows",54,"least positive surplus",smallest[0]//2)


def bills():
    L,a,A,H = 1190,110,1410,542
    B,C,U = 720,1080,243
    P = (a+B)//2
    W = A+H
    S,F = 2*C-A,3*C-A
    M = 2*F-W
    N = 2*M-W
    O = 2*N-W
    check([2*(650*d-1895) for d in range(2,6)]==[-L,a,A,5*H],"weights")
    check((W,S,F,M,N,O)==(1952,750,1830,1708,1464,976) and 2*O==W,"levels")
    check((P,L-P,L-P-a,L//2-a)==(415,775,665,485),"inputs")
    check(a+2*U==596 and L-596==594 and L-596-P==179,"T")
    check(L-2*P==C-B==360 and 179<180 and U+179==422<H,"extras")
    check(min(9*a+2*(-15+80+364)+3*576-2*L,
              2*a+576+2*U-947,3*a+3*576-1894,5*a+3*576-1894,
              7*a+2*364+3*576-947-2*976,8*a+2*364+4*576-4*976)>0,"paths")
    check(10*a+2*364+4*576>max(1894+220,947+110+1952,3904),"long paths")
    check(max(80+2*B,3*422)<W and A+920>3*775,"special transfer")
    check(4*775-5*H==390 and 3*775<5*H,"degree five")
    check(max(920*(5-j)+390*(j-1) for j in range(2,6))==5*H+440,"degree five")
    check(max(6*H,5*775)<2*(650*6-1895) and max(440,390)<H,"degree six")
    check(2*B-30==2*B+80-a==A and max(3*B-976,B+160,B+665,2*B-2*a)<A,
          "isolated")
    check(5*B+576<3*A and 3*B-A==750 and 2*B-A==30,"small triangles")
    check(F+S-W==628 and A-C==330 and S-330==420,"splits")
    check(max(775+628,628+S,2*628)<A and 3*775-A+420<W,"recipients")
    check(4*C-3*A==90 and max(80+2*750,3*(576+30),3*628,750+180,1440+420,
              F+90,1440+180)<W,"largest prefix")
    d = F-(576+2*B-A)
    check(d==1224 and M>N>d>O and F-364==1466>N,"savings")
    check(min(2*(F-364),M+d)>4*M-2*W and 2*d>4*N-2*W,"pooled pairs")
    check(max(3*N-2*d,2*N-d+U,M+N-d)<W and 2*N-976==W,"attachments")
    saving = C-665
    check(F-576>O and 2*saving<O<3*saving and saving>U,"supplies")
    check(2*1440-W==928 and 3*775-A<1440 and 2*775<W,"long continuations")
    check(max(2*775,775+628+90,3*628,O+2*U,O+775,O+2*90,
              M+2*90,M+U,928+775,N+2*U,N+2*90,N+U)<W,"lower prefix")
    check(max(N+60,2*S+90,S+2*420)<W,"full shares")
    print("branch, double, center",M//2,N//2,O//2,"root balance",W-2*O)


def equality():
    high = [243,422,775,595,594]
    z = {720+a+b for a,b in combinations_with_replacement([0,179,180],2)}
    peak = high+[-110,485,665]+sorted(z)
    check(all(sum(t)!=1410 for t in combinations_with_replacement(peak,2)),"peak")
    check(all(sum(t)!=1952 for t in combinations_with_replacement(high,3)),"nonpeak")
    check(all(sum(t)!=3*1410 for t in combinations_with_replacement(peak,4)),"triangle")
    check(11*60>650 and Fraction(116,79)>Fraction(60,41)>Fraction(379,260)
          >Fraction(1415,972),"finite")
    check(Fraction(379,260)==Fraction(60*30+95,41*30+70),"tree bound")
    four = 2+4+8+16+32
    counts = (32*3,32*3,four,(four-32)//5)
    check(counts==(96,96,62,6) and sum(counts)==260 and
          sum(d*n for d,n in enumerate(counts,2))==2*379,"tree")
    print("per tree",*counts,"density",Fraction(379,260))


if __name__=="__main__":
    paths()
    bills()
    equality()

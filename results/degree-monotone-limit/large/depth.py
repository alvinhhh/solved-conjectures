"""Exact budget checks for the three weight choices. No graph assumptions tested."""
from fractions import Fraction as Q

def check(condition, name):
    if not condition:
        raise ArithmeticError(name)

for r in [Q(0), Q(410,219)]:
    a,L,A,H = 50+r,430-r,530+r,202+r/5
    W = A+H
    B = (A+a)/3 if r else Q(190)
    C = L-a
    P = (a+B)/2
    R = L-2*P
    E = L/2-a+R/2
    delta = C-E
    J = 115
    F = 3*C-A
    M = 2*F-W
    N = 2*M-W
    small = 195 if r else 190
    middle = 290 if r else 285
    check((1390-r)/960 == (Q(950,657) if r else Q(139,96)), "density")
    check(R == C-B and 0<R and max(B,L/2-a,190) <= small, "low")
    check(L-P<=310 and L/2<=215 and L-120<=310, "direct")
    check(B+R/2 <= middle and E<=middle and B+R==C, "peak shares")
    check(max(B+2*R,L/2-a+R,C)<=570, "other shares")
    check(6*a+4*140>=2*L and 140+2*B<=A, "row")
    check(3*a+3*190>=620 and 5*a+570>=620 and 7*a+570>=620+4*a, "paths")
    check(3*B-(a if r else 40)<=A and 8*a>=10*40, "isolated peak")
    check(5*H==1010+r and H>=small and A+400>=930, "high transfers")
    check(4*310<=1010+230 and 5*310<=1490+60, "high leaf")
    for j in range(2,6):
        check(400*(5-j)+230*(j-2)<=1200 and 310*(5-j)+230*(j-1)<=1160, "five")
    check(6*230<=1490 and 4*310+120<=1490 and 6*310<=1970, "six and seven")
    check(2*C-A<=2*J and C+J<=A and 4*J<=A, "peak")
    check(F>=570 and 3*small<=W and 2*(3*middle-A)<=W, "branch")
    check(120<N<=244 and M>2*delta and delta>=120, "second level")
    check(max(F+J, M+2*J, M+215, N+310+J, N+2*small,
              2*N+small, 3*N, M+N, M+N-240+small)<=W, "remaining")
    if r:
        check(194<B<195 and 376<C<377 and 252<E<254 and 122<delta<124, "ten caps")
        check(F>596 and F-190>3*delta and M>3*delta, "ten savings")
        check(4*M-2*W==3*delta, "ten center")
    else:
        check(min(F-190,F-(190+2*middle-A),M)>=380, "long prefix")
        check(4*M-2*380<=2*W, "large center")
    print("OK", "r", r, "F", F, "M", M, "N", N, "W", W)

r=-Q(730,293)
a,L,A,H=50+r,430-r,530+r,202+r/5
W=A+H
B=(A+a)/3
C=L-a
P=(a+B)/2
E=L/2-a+(C-B)/2
F=3*C-A
M=2*F-W
N=2*M-W
S=2*C-A
share=A-C
check((1390-r)/960==Q(425,293), "third density")
check(C-E==P and 3*N-2*P==W, "third center")
check(all(x<y for x,y in zip([B,C,E,2*C-B,L-P,L/2,F,M,N,P,H],
                            [192,385,266,579,313,217,628,526,323,120,202])), "third caps")
check(A>527 and W>729 and a>47 and H>201 and F>627 and P>119 and N>P, "third minima")
check(7*a+700>2*L and 3*a+570>626 and 4*a+570>626 and 2*B+140<A, "third cubic")
check(3*B-a==A and 3*B-A<49 and (C+B)/2<289, "third peak")
check(A+412>939 and 5*H>1007 and 4*313-1007<=245, "third special")
for j in range(2,6):
    check(412*(5-j)+245*(j-2)<=1236 and 313*(5-j)+245*(j-1)<=1184, "third five")
check(6*245<=1487 and 5*313-1487<=78 and 4*313+2*78<=1487, "third six")
check(max(245*7,313*6)<480*7-1390+r, "third seven")
check(S<243 and 142<share<143 and F+S-share<W and share+3*S/2<A, "third sharing")
check(579+143<W and F-241>380 and 4*M-760<2*W and N<380, "third branches")
check(max(626,313+286,429,N+384,N+313,N+286,2*N-2*P+192,2*N,
          M+192,M+143,2*579-W+217)<W, "third remaining")
print("OK", "r", r, "F", F, "M", M, "N", N, "W", W)

# An internal-degree-two peak with an adjacent short peak never has to pay it.
check(max(3*230,2*230+244) <= 732, "first two exceptional cases")
check(3*S == Q(213120,293) and W-3*S == Q(480,293), "three full shares")
check(2*(2*289-527)+323 < W, "triangle with a double attachment")
print("Exceptional payment margins checked.")

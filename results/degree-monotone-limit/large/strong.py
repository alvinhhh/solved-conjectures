"""Exact arithmetic checks in thousandths of the weights in STRONG.md."""
checks = 0


def cover(budget, cost, case):
    global checks
    checks += 1
    if budget < cost:
        raise ArithmeticError((case, budget, cost))


def weight(d):
    return 40000*d - 114960


low, cubic, A = -weight(2), weight(3), weight(4)
H = weight(5)//5
W = A + H
B = 15120
z, y = (cubic+B)//2, low//2
ZZ, ZY = low-2*z, low-z-y
C, F = B+ZZ, B+2*ZZ
S, M, D = 2*C-A, 2*F-W, C-(y-cubic+ZY)
if (low, cubic, z, y, ZZ, ZY, C, F, S, M, D, W) != (
        34960,5040,10080,17480,14800,7400,29920,44720,14800,27392,10080,62048):
    raise ArithmeticError("weights")
cover(25000, max(low-z, low-10000, low-y), "ordinary low")
cover(B, max(15000, y-cubic), "short continuation")
for peak in (False, True):
    divisor = 1+int(peak)
    for s, bound in [(4,22520 if peak else C), (5,C if peak else F)]:
        cover(bound, max(B+2*(ZZ if s==5 else ZY)//divisor,
                         y-cubic+2*ZY//divisor, 25000 if s==5 else 15000),
              ("charges", peak, s))
for q in range(8, 41):
    m = q-3
    cover(cubic*m+(m-2)*14800+320, 2*low, ("row",q))
    cover(cubic*(q-1), 320*(q+1), ("no low",q))
    for m in range(1,q-1):
        if m <= 3:
            cover(cubic*m + 15000*max(m,2), 25000*(1+(m==3)), ("small",q,m))
        else:
            chosen = (m//2, m//2+1)
            for i in chosen:
                cover(q-3, max(i,m+1-i)+1, ("prefix",q,m,i))
            cover(cubic*m+30000,50000+1280*(m==q-2),("long",q,m))
cover(A+30000,3*25000,"special")
cover(weight(5),5*H,"hub")
cover(weight(5)+15000,4*25000,"single outgoing")
for j in range(2,6):
    cover(weight(5)+20000,30000*(5-j)+15000*(j-1),("hub transfers",j))
    cover(weight(5),25000*(5-j),("hub ordinary",j))
for d in range(6,33):
    cover(weight(d), max(20000*d,25000*(d-1)), ("high",d))
for cost in [3*B-320, 320+2*B,14800+2*B,2*22520,15000+C,C+S,2*S]:
    cover(A,cost,"peak")
for bill, debt in [(B,320),(22520,22520),(C,F)]:
    cover(A+debt,3*bill,"end")
for cost in [3*B,2*22520+S,3*S,F+S,2*S+22520,2*F-M]:
    cover(W,cost,"nonpeak")
cover(F-D,15000,"supplying via lower")
cover(A+F-D,2*C+19840,"supplying via end")
for cost in [2*M,50000,M+25000,2*S+25000,2*(M-D)+25000,3*S,M+2*S,3*M-2*D]:
    cover(W,cost,"attachment")
first_slack = W-3*M+2*D

# For q >= 9 a supplying input through an end now has g >= 4.
A, H, W = 45000, 17000, 62000
B, C, F = 15000, 30000, 45000
S, M, D = 2*C-A, 2*F-W, C-15000
cover(5*5000+3*15000,2*35000,"long rows")
cover(5000+30000,25000,"long small path")
cover(4*5000+30000,50000,"long path")
cover(85000,5*H,"long hub")
cover(85000+15000,4*25000,"long outgoing")
cover(A+30000,3*25000,"long special")
for j in range(2,6):
    cover(85000+20000,30000*(5-j)+15000*(j-1),("long hub",j))
for d in range(6,33):
    cover(40000*d-115000,max(20000*d,25000*(d-1)),("long high",d))
for cost in [3*B,15000+C,C+S,2*S]:
    cover(A,cost,"long peak")
for cost in [F+S,3*S,2*S+15000,M+25000,50000,2*S+25000,2*M,
             2*(M-D)+25000,M+2*S,3*M-2*D]:
    cover(W,cost,"long nonpeak")
print(f"{checks} inequalities passed. Three-branch slack in thousandths: "
      f"{first_slack} and {W-3*M+2*D}.")

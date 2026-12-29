"""Check the finite charge budgets at k=9. Path arguments are in NINE.md."""
from fractions import Fraction as Q
from itertools import product

checks = 0

def cover(budget, *costs):
    global checks
    for cost in costs:
        checks += 1
        if cost > budget:
            raise ArithmeticError((checks, budget, cost))

def wt(d):
    return 158*d-455

low, c, A, hub = -wt(2), wt(3), wt(4), wt(5)
H = Q(hub, 5)
W = A+H
B = 63
z, y = Q(c+B, 2), Q(low, 2)
base = y-c
direct = low-z
zz, zy = low-2*z, low-z-y
cover(12+2*Q(25,4)+4, zy)
cover(98, direct, low-y, low-41, Q(low,2))
cover(279, 2*low)
cover(5*c+22+102+60, 2*low)
cover(7*c, 9*12)
cover(c, 12)
for m in range(1,7):
    costs = [100,100,150,120,150,200]
    cover(m*c+costs[m-1], direct*(1 if m < 3 else 2)+(48 if m == 6 else 0))

# Enumerate the high-vertex identifications and threshold/peak flags
# relevant to a mixed low. Check the worst single addend per incidence.
parts = [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]
seen = 0
for ids in parts:
    for labels in product(product((3,4,5),(False,True)), repeat=max(ids)+1):
        s, peak = zip(*(labels[i] for i in ids))
        eligible = [i for i in range(3) if s[i] >= (4,5,4)[i]]
        count = len({ids[i] for i in eligible})
        if count == 0 or (count == 1 and peak[eligible[0]]):
            continue
        seen += 1
        if 0 not in eligible:
            # When the Y incidences coincide either can take the single share.
            choices = [[0,zy/2,zy/2]] if count == 2 else [
                [0,zy if i == 1 else 0,zy if i == 2 else 0] for i in eligible]
        elif not peak[0]:
            choices = [[zy,0,0]]
        else:
            choices = [[12,Q(25,4)+4*(i == 1),Q(25,4)+4*(i == 2)]
                       for i in eligible if ids[i] != ids[0]]
        if not choices:
            raise ArithmeticError((ids,labels))
        for fees in choices:
            cover(sum(fees),zy)
            for i in range(3):
                cost = (B if i == 0 else base)+2*fees[i]
                limit = 63 if s[i] <= 3 else (87 if i == 0 else 79) if peak[i] else 120
                cover(limit,cost)
C = B+zz
Y = base+zy
cover(120,C,direct,Y)
cover(177,B+2*zz,base+2*zy,direct)
cover(79,Y,60)
special = 3*direct-A
sender = 4*direct-hub
cover(hub,5*H,4*H,3*direct)
for j in range(2,6):
    cover(hub+73,(5-j)*special+(j-1)*sender)
for d in range(6,20):
    cover(wt(d),73*d,(d-1)*direct)
cover(A,3*B-12,22+2*B,51+2*B,2*87)
small, mid, F = [3*q-A for q in (B,87,C)]
S = 2*C-A
M = 2*F-W
D = C-Y
if (small,mid,F,S,M,D,W) != (12,84,183,63,122,41,244):
    raise ArithmeticError("peak and branch budgets")
cover(A-C,3*6,S/2+2*6,2*23)
cover(A,4*(S-23))
cover(W,3*B,2*mid+S,3*S,51+2*S,F+S-6,177+S,F+S/2)
cover(W+2,F+S)
cover(A+2*H,F+S,2*M)
cover(W,60+F)
cover(M,2*D)
for t in (2,3):
    for per_branch in product(range(3),repeat=t):
        if sum(per_branch) >= 3:
            bills = sum(max(0,M-D*i) for i in per_branch)
            cover(t*M-123,bills)
            cover(W,bills+(3-t)*direct)
cover(W,2*direct,M+direct,2*S+direct,2*M,3*S,M+S,M+S+(C+Y-A))
cover(A+2*H-6,F+S,2*M)
cover(W-6,2*mid+S,3*S,M+S)
cover(W-4,177+S,F+S-6,M+direct)
print(f"{checks} inequalities passed including {seen} mixed-low cases.")

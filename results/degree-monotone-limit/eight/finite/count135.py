"""Exact arithmetic for counting through excess 135. The local graph lemmas are separate."""

from fractions import Fraction as Q
from itertools import product

def check(test, label):
    if not test:
        raise ValueError(label)

def identity(m, r, j, s, p, f, y, h, b):
    # h and b count direct lows at end peaks of pairs and stars.
    u = 3*m+f+y
    z = 3*j-y + 9*m-f-h + 12*s+2*p-b
    n2 = 2*r+z + Q(u+h+b,2)
    n3 = 4*r+z+u
    n4 = r+j+6*m+7*s+p
    n5 = Q(2*m+4*s,5)
    d = u + 2*(3*s-p) + b - 2*(3*j-y)
    rhs = 60*(r-j)+1008*s+208*p+1144*f-252*y+520*b+1218*h+698*d
    counts = n2,n3,n4,n5
    n = sum(counts)
    e = sum(k*w for k,w in enumerate(counts,2))/2
    check(12*(718*e-1025*n) == rhs, (counts,d,rhs))
    check((d+2*p-b-f)%3==0 and (d-h)%2==(2*n2)%2, 'moduli')
    return n, e, d, rhs

def main():
    # Check the linear identity on an affine basis, regardless of realizability.
    for i in range(10):
        identity(*(int(i==j) for j in range(9)))
    for a in (1,2,3,4):
        for v,s in product(range(28), range(2)):
            n,e,d,w = identity(20*a-2*s,10*a+v,10*a,s,0,0,0,0,0)
            check((n,e,d,w)==(718*a+7*v-26*s,1025*a+10*v-37*s,0,60*v+1008*s),(a,v,s))
    print("Linear identity on affine basis and 224 normal forms verified.")
    check(1188+1827-2*(Q(431,2)+349)>1620, 'one direct position')
    check(1188+862>1620, 'two Y slots at short peaks')
    check(Q(669,2)+862+Q(1827,2)-609+431>1620, 'singleton and direct high')
    check(60+3*431+Q(1827,2)-609>1620, 'triple spare')
    check(60+4*431>1620, 'triple covered charges')
    possibilities = set()
    tested = 0
    w = 1620
    # Discard the nonnegative summands in (3) separately, using y <= d.
    for d in range(w//446+1):
        for y in range(d+1):
            for s in range(w//1008+1):
                for p,f,b,h in product(range(2*s+1),range(w//1144+1),range(w//520+1),range(w//1218+1)):
                    if not s and b:
                        continue
                    if (d-h)%2 or (d-f+2*p-b)%3:
                        continue
                    for v in range(w//60+1):
                        tested += 1
                        val = 60*v+1008*s+208*p+1144*f-252*y+520*b+1218*h+698*d
                        if val<=w:
                            check((d,y,p,f,h,b)==(0,)*6,(v,s,d,y,p,f,h,b,val))
                            check(val%12==0, 'twelfths')
                            possibilities.add(val//12)
    expected = set(range(0,136,5)) | set(range(84,136,5))
    check(possibilities==expected,possibilities^expected)
    print('Parameter tests',tested,'permitted excesses',len(expected))
    bases = (0,136,252,168,84)
    exact = {a for a in range(718) if a>=bases[a%5]}
    strict = set(range(136))-possibilities
    old = {i for i in range(84) if i%5}
    check(old<=strict and len(old)==67 and len(strict-old)==30, 'strict extension')
    check(len(exact)==592 and len(strict)==97 and exact.isdisjoint(strict),'conflict')
    left = set(range(718)) - exact - strict
    check(len(left)==29, len(left))
    check({-1025*n%718 for n in range(364,364+718)}==set(range(718)), 'class permutation')
    print('Attained',len(exact),'strict',len(strict),'decided',len(exact | strict))
    print('Remaining excesses', *sorted(left))

if __name__ == '__main__':
    main()

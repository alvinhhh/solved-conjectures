"""Exact checks of finite charging comparisons. Run with assertions enabled."""
from fractions import Fraction as Q
from itertools import product


def charges():
    if not (4*1857-2*3684+2*(401-431) == 0):
        raise AssertionError('charges.py failed at check 7')
    if not (624 + 1233 - 2*1842 == -1827):
        raise AssertionError('charges.py failed at check 8')
    if not (624 + 1233 - 1842 == 15):
        raise AssertionError('charges.py failed at check 9')
    if not (3*1857 >= 1827+2*1293):
        raise AssertionError('charges.py failed at check 10')
    if not (1857+30 > 1827):
        raise AssertionError('charges.py failed at check 11')
    if not (2*(Q(431, 2)+349) == 1129):
        raise AssertionError('charges.py failed at check 12')
    if not (2*(Q(431, 2)+698) == 1827):
        raise AssertionError('charges.py failed at check 13')
    if not (2*(1827-Q(431, 2)) == 3223):
        raise AssertionError('charges.py failed at check 14')
    for r in range(6):
        budget = 3075 + 1233*r
        if not (budget >= 1848*r):
            raise AssertionError('charges.py failed at check 17')
        for j in range(1, r+1):
            t = r-j
            margin = budget-1848*t-1307*(5-r)
            if not (margin == 692*r+1848*j-3460):
                raise AssertionError('charges.py failed at check 21')
            if j == 1:
                if not (margin >= -920 and budget > 1848*t+609*(5-r)):
                    raise AssertionError('charges.py failed at check 23')
            elif j == 2:
                if not (margin-840*t == 1620-148*t > 0):
                    raise AssertionError('charges.py failed at check 25')
            else:
                if not (margin-840*t-920*j == 1620*j-148*t-3460 > 0):
                    raise AssertionError('charges.py failed at check 27')
    # The expression for d >= 6 is increasing in d and r.
    if not (1768*6-10452 > 0):
        raise AssertionError('charges.py failed at check 29')
    if not (2*401+431 == 1233 and 2*1827-2466 == 1188):
        raise AssertionError('charges.py failed at check 30')
    if not (all(1233*r-1827*(4-r) > 594*r for r in (3,4))):
        raise AssertionError('charges.py failed at check 31')
    margins = []
    for b, t, ell in product(range(1,5), range(4), range(4)):
        r = b+t+ell
        if r > 4:
            continue
        budget = 3081*b + 1233*(t+ell)
        margins.append(budget-431*(4-r)-2154*ell-1188*t)
        if t:
            diff = budget-3223*(4-r)-4248*ell-1188*t
            if not (diff == 6304*b+208*ell+3268*t-12892):
                raise AssertionError('charges.py failed at check 41')
            if (b,t) == (1,1):
                if not (1188+diff == -[2132,1924,1716][ell]):
                    raise AssertionError('charges.py failed at check 43')
            elif (b,t,ell) == (1,2,0):
                if not (diff == -52 and diff+3223-1827 > 0):
                    raise AssertionError('charges.py failed at check 45')
            else:
                if not (diff > 0):
                    raise AssertionError('charges.py failed at check 47')
        if b >= 2 and t == 1:
            if not (budget-4248*ell-1827*(4-r) > 572):
                raise AssertionError('charges.py failed at check 49')
        if not ell:
            for m in range(t+1):
                diff = budget-2132*m-1188*(t-m)-1307*(4-b-t)
                if not (diff == 4388*b+1352*t-944*m-5228):
                    raise AssertionError('charges.py failed at check 53')
                if b >= 2 or m < t:
                    if not (diff > 0):
                        raise AssertionError('charges.py failed at check 55')
                elif t:
                    if not (budget > 2132*t):
                        raise AssertionError('charges.py failed at check 57')
                else:
                    if not (1233+2688 == 3*1307):
                        raise AssertionError('charges.py failed at check 59')
    if not (min(margins) == 318):
        raise AssertionError('charges.py failed at check 60')
    if not (4248+3104-6780 == 6780-2*3104 == 572):
        raise AssertionError('charges.py failed at check 61')
    if not (5547-3104-1827 == 616):
        raise AssertionError('charges.py failed at check 62')
    if not (4314-2*1827 == 660):
        raise AssertionError('charges.py failed at check 63')


def finite():
    # The ten balance parameters occur linearly. Check the two expanded
    # identities on a basis, without requiring graph realizability.
    for i in range(10):
        H,A,R,T,J,E,P,leaf,p,W = [int(i == j) for j in range(10)]
        B = R+H-P
        N = 4*H+A-2*B-E-leaf-J
        D = N+J
        n = Q(5*N+6*H+A-2*T-2*D-2*B+leaf+p,2)
        F = 718*(N+2*H+A-leaf)-614*n
        if not (n == 5*H+2*A+4*P-4*R-Q(3,2)*E-leaf-Q(5,2)*J-T+Q(p,2)):
            raise AssertionError('charges.py failed at check 76')
        if not (F == -198*H+208*A+1020*R+614*T+817*J+203*E-1020*P-822*leaf-307*p):
            raise AssertionError('charges.py failed at check 77')
        U = H-P-W
        if not (F-60*n-88*(A-W+4*P) == (-410*W-498*U-2110*P-762*leaf
                 +1260*R+674*T-337*p+967*J+293*E)):
            raise AssertionError('charges.py failed at check 79')
    if not (2*410 <= 967 and 249 <= 293):
        raise AssertionError('charges.py failed at check 81')
    if not (2*249 <= 674 and 410*3 <= 674*2):
        raise AssertionError('charges.py failed at check 82')
    if not (2*410+2*249 <= 3*674-2*337):
        raise AssertionError('charges.py failed at check 83')
    if not (2110+1011+2*337 < 4220):
        raise AssertionError('charges.py failed at check 84')
    if not (all(2*(718*((1025*n-1)//718)-1025*n) < 60*n-4220 for n in (69,70))):
        raise AssertionError('charges.py failed at check 85')


if __name__ == '__main__':
    charges()
    finite()
    print('Degree and finite comparisons passed.')

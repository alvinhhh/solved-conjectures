
"""Exact cost identity and the finite residue sieve for degree-monotone saturation."""
from fractions import Fraction as Q
from itertools import product


def require(test, *failure):
    if not test:
        raise ValueError(failure)


def check_identity(r, j, m, a, s, p, f, h, t, q, y, w, dp, ds, triangle):
    """Compare two affine expressions without assuming feasibility or integrality."""
    pair_y = 3*m+f-q
    pooled_y = y+w
    total_y = pair_y+pooled_y
    short_z = 3*j-4*a-3*t+q-y
    direct_z = h-w
    pair_z = 3*(4*m-h)-pair_y-dp-q
    star_z = 12*s+2*p-ds
    z = short_z+direct_z+pair_z+star_z+10*triangle
    n2 = 2*r+z+Q(total_y+2*t+dp+ds, 2)
    n3 = 4*r+z+total_y+3*t
    n4 = r-a+j+6*m-h+7*s+p+6*triangle
    n5 = Q(2*m+4*s+2*triangle, 5)
    n = n2+n3+n4+n5
    e = (2*n2+3*n3+4*n4+5*n5)/2
    d = total_y+2*(3*s-p)+ds+2*t-2*(short_z+direct_z)
    require((d-f+2*p-ds-8*(a+t)+2*h)%3==0, 'mod 3')
    require((d-dp-2*n2)%2==0, 'mod 2')
    rhs = 60*(r-j) + 2688*triangle + cost(a,t,h,s,p,f,q,dp,ds,d,pooled_y)
    require(12*(718*e-1025*n)==rhs, 'cost', n, e, d, rhs)


def cost(a,t,h,s,p,f,q,dp,ds,d,u):
    return (1724*a+1784*t+2584*h+1008*s+208*p+1144*f+252*q+
            1218*dp+520*ds+698*d-252*u)


def permitted(keep_parity):
    # Discard 60*(R-J). u = y+w <= d+2h leaves at least 2080*h + 446*d.
    result = {}
    for a,t,h,s,f,dp,ds in product(range(2),range(2),range(2),range(3),
                                   range(3),range(3),range(6)):
        if keep_parity and (dp+ds)%2:
            continue
        if not s and ds:
            continue
        for p,q,d in product(range(3*s+1),range(t+1),range(7)):
            if (d-dp)%2 or (d-f+2*p-ds-8*(a+t)+2*h)%3:
                continue
            for u in range(d+2*h+1):
                c = cost(a,t,h,s,p,f,q,dp,ds,d,u)
                require(c >= 1724*a+1784*t+2080*h+1008*s+208*p+1144*f+
                        252*q+1218*dp+520*ds+446*d, 'domain')
                if c<=2964:
                    require(c%12==0, 'integrality', c)
                    result.setdefault((s,t,h,a),set()).add(c//12)
    return result


def main():
    for i in range(16):
        check_identity(*(int(i==k) for k in range(15)))
    print('Cost and congruences checked on the origin and 15 unit vectors.')
    groups = permitted(True)
    expected = {
        (0,0,0,0): {0,203,223,244}, (1,0,0,0): {84,136,188,193,214,235,245},
        (2,0,0,0): {168,220}, (0,1,0,0): {223,244}, (0,0,0,1): {218,239},
        (1,0,0,1): {245},
    }
    require(groups == expected, groups)
    bases = (0,136,252,168,84)
    minimum = lambda i: bases[i%5]
    require(2964-2688 < 446 and 2688==12*224,'triangle cost')
    possible = {224}.union(*groups.values())
    require(all(i >= minimum(i) for i in possible),possible)
    without_parity = set().union(*permitted(False).values())
    require({i for i in without_parity if i<minimum(i)}=={162}, 'parity control')
    print('All six groups checked. Dropping direct-low parity would allow 162.')
    attained = {i for i in range(718) if i>=minimum(i)}
    strict = set(range(718))-attained
    require((len(attained),len(strict),max(strict))==(592,126,247),'totals')
    require(len({i for i in strict if i>135})==29,'last cases')
    require({(-1025*n)%718 for n in range(364,1082)}==set(range(718)), 'period')
    for n in range(364,1082):
        c = (1025*n+717)//718
        a = 718*c-1025*n
        b = (1025*(n+718)+717)//718
        require(b==c+1025 and 718*b-1025*(n+718)==a,'period',n)
    print('718 residues. Ceiling attained on 592, one more on 126, last 29 decided.')


if __name__ == '__main__':
    main()

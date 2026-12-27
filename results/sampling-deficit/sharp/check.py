"""Exact finite parts of proof.md. Run with python3 -B check.py."""
from fractions import Fraction as Q
from math import comb, isqrt


def log_bounds(num, den):
    """Enclose log(num/den) for num >= den > 0 by positive series."""
    e = num.bit_length() - den.bit_length()
    if den << e > num:
        e -= 1
    if not (e >= 0):
        raise AssertionError('Required: e >= 0')
    den <<= e
    z = Q(num-den, num+den)
    # 2 atanh z through degree 5, with a geometric bound on the tail.
    base = 2*z*(1+z*z/3+z**4/5)
    return (base+Q(693147, 10**6)*e,
            base+2*z**7/(7*(1-z*z))+Q(693148, 10**6)*e)


def constants():
    z = Q(1, 3)
    s = sum(2*z**j/j for j in range(1, 16, 2))
    if not (Q(693147, 10 ** 6) < s < s + 2 * z ** 17 / (17 * (1 - z * z)) < Q(693148, 10 ** 6)):
        raise AssertionError('Required: Q(693147, 10 ** 6) < s < s + 2 * z ** 17 / (17 * (1 - z * z)) < Q(693148, 10 ** 6)')
    if not (log_bounds(3, 1)[0] > Q(109, 100)):
        raise AssertionError('Required: log_bounds(3, 1)[0] > Q(109, 100)')
    # Rate estimates and entropy margins in Section 3.
    lo3, hi3 = log_bounds(3,1)
    if not (hi3 < Q('1.1') and log_bounds(4, 1)[1] / lo3 < Q('1.27')):
        raise AssertionError("Required: hi3 < Q('1.1') and log_bounds(4, 1)[1] / lo3 < Q('1.27')")
    lo10, hi10 = log_bounds(10,1)
    if not (Q('2.30') < lo10 < hi10 < Q('2.31')):
        raise AssertionError("Required: Q('2.30') < lo10 < hi10 < Q('2.31')")
    for r in (Q('.8'), Q('1.2')):
        if not ((Q('1.1') / r + Q('.731') * r) * 15 / 14 < Q('2.1')):
            raise AssertionError("Required: (Q('1.1') / r + Q('.731') * r) * 15 / 14 < Q('2.1')")
    if not ((Q('1.331') / Q('.9')) ** 2 * 2 < Q('2.1') ** 2):
        raise AssertionError("Required: (Q('1.331') / Q('.9')) ** 2 * 2 < Q('2.1') ** 2")
    if not ((1 + Q('1.1') / Q('2.3')) * Q('0.95') * Q('1.27') < Q('1.8')):
        raise AssertionError("Required: (1 + Q('1.1') / Q('2.3')) * Q('0.95') * Q('1.27') < Q('1.8')")
    if not (Q('.447') ** 2 < Q('.2') and Q('1.347') ** 2 > Q('1.8')):
        raise AssertionError("Required: Q('.447') ** 2 < Q('.2') and Q('1.347') ** 2 > Q('1.8')")
    if not (Q('1.8') * (Q('.125') + Q('.32')) < Q('.9') ** 2):
        raise AssertionError("Required: Q('1.8') * (Q('.125') + Q('.32')) < Q('.9') ** 2")
    B = 1-Q('.1')/Q('.32')
    if not (Q('.2') / B < Q('.54') ** 2 and B >= (Q('.92') * Q('.9')) ** 2):
        raise AssertionError("Required: Q('.2') / B < Q('.54') ** 2 and B >= (Q('.92') * Q('.9')) ** 2")
    if not (4 < Q('2.7') * Q('1.22') ** 2):
        raise AssertionError("Required: 4 < Q('2.7') * Q('1.22') ** 2")
    for y in (Q(0), Q('.54')):
        if not (Q('2.30') * (Q('1.84') - (1 + Q('.92') ** 2) * y) - Q('1.22') > Q('2.1') / Q('.8') * (1 - Q('.92') * y) ** 2):
            raise AssertionError("Required: Q('2.30') * (Q('1.84') - (1 + Q('.92') ** 2) * y) - Q('1.22') > Q('2.1') / Q('.8') * (1 - Q('.92') * y) ** 2")
    if not ((Q('.92') * lo10) ** 2 * Q('.8') > log_bounds(5, 1)[1] ** 2):
        raise AssertionError("Required: (Q('.92') * lo10) ** 2 * Q('.8') > log_bounds(5, 1)[1] ** 2")


def rate_upper(N, n, i):
    return (log_bounds(3*comb(N,n), comb(i,n)+comb(N-i,n))[1]
            *N*N/(i*(N-i)))


def direct(N, n):
    """All disjoint pairs of group sizes and positive product knots."""
    M = comb(N, n)
    rate = min(rate_upper(N,n,i) for i in range(1,min(N//2,N-n)+1))
    d, e = rate.numerator, rate.denominator
    checks = 0
    for a in range(1, N//2+1):
        for b in range(a, N-a+1):
            c = N-a-b
            counts = {}
            for i in range(max(0,n-b-c),min(a,n)+1):
                for j in range(max(0,n-i-c),min(b,n-i)+1):
                    count = comb(a,i)*comb(b,j)*comb(c,n-i-j)
                    counts[i*j] = counts.get(i*j,0)+count
            k = W = 0
            for m, num in sorted(counts.items()):
                k += num
                W += num*m
                if not m:
                    continue  # proved analytically
                checks += 1
                # X and Y have common denominator den.
                X, Y, den = a*b*n*n*k, W*N*N, N*N*n*n*k
                if X <= Y:
                    continue
                # log(3M/k) >= 0.69 floor(log2(3M/k)).
                h = (3*M//k).bit_length()-1
                left = 100*d*(X+Y)-69*h*e*den
                if left > 0 and left**2 > 4*(100*d)**2*X*Y:
                    l = log_bounds(3*M,k)[0]/rate
                    if not (X + Y - l * den <= 0 or (X + Y - l * den) ** 2 <= 4 * X * Y):
                        raise AssertionError((N, n, a, b, k))
            if not (k == M and W == a * b * comb(N - 2, n - 2)):
                raise AssertionError('Required: k == M and W == a * b * comb(N - 2, n - 2)')
    return checks


# For n=2,...,20, upper bound on D and witness j for N >= 200.
CAPS = [(9,65),(11,59),(13,54),(15,50),(16,47),(18,45),
        (20,43),(22,41),(23,40),(25,38),(27,37),(29,36),(31,35),
        (33,34),(35,33),(38,32),(40,31),(42,31),(45,30)]


def cap_check(n, D, j):
    for N in range(40,200):
        # Search outwards from a nearby value. Only the final witness matters.
        start = (N*j+100)//200
        if not (any((rate_upper(N, n, i) <= D for i in sorted(range(1, N // 2 + 1), key=lambda i: abs(i - start))))):
            raise AssertionError('Required: any((rate_upper(N, n, i) <= D for i in sorted(range(1, N // 2 + 1), key=lambda i: abs(i - start))))')
    v = Q(j,200)
    if not (log_bounds(3 * (201 - n) ** n, (200 - n - j) ** n)[1] <= D * v * (1 - v)):
        raise AssertionError('Required: log_bounds(3 * (201 - n) ** n, (200 - n - j) ** n)[1] <= D * v * (1 - v)')


def losses(n, q):
    """E[(i-X)_+] for i=0,...,n with X binomial(n,q)."""
    a, b = q.numerator, q.denominator
    out = [Q(0)]
    cdf = total = 0
    for k in range(n):
        cdf += comb(n,k)*a**k*(b-a)**(n-k)
        total += cdf
        out.append(Q(total,b**n))
    return out


def excluded(n, D, t, r, s, w):
    """Rule out the rectangle [t,r] x [s,w] by sufficient inequalities."""
    if r <= s or n*n*w <= 4-4*w:
        return True
    x = D*(r-s)**2
    if x < Q(109,100):
        return True
    # Round down at each squaring to keep all numerators small.
    scale = 10**12
    P = int(scale*(1-x/256))
    for _ in range(8):
        P = P*P//scale
    p = Q(3*P,scale)
    if not (p > 0):
        raise AssertionError('Required: p > 0')
    if p >= 1:
        return True
    m, M = n*n*w*w, n*n//4
    if m < M and M*(1-p)+p*m < n*(n-1)*t*t:
        return True
    z = (r/(r-s))**2-1
    rho = 1-(1+z/16)**(-16)
    if m <= rho:
        return True
    L = losses(n,2*t)
    for h in range(2,n):
        if (h*rho-m)*p >= L[h+1]:
            return True
    v = (Q(1,4)-t*t)*4096**2
    alpha = Q(2048-isqrt(v.numerator//v.denominator)-1,4096)
    A = losses(n,max(Q(0),alpha))
    for j in range(2,n//2+1):
        R = j*p-2*A[j]
        if R <= 0:
            break  # remaining tests are optional
        for ell in range(2*j,n+1):
            if (ell-j)*R-j*L[ell] >= m*p:
                return True
    return False


def boxes(n,D):
    todo = [(Q(0),Q(0),Q(1,2))]
    seen = 0
    while todo:
        t,s,h = todo.pop()
        seen += 1
        if excluded(n,D,t,t+h,s,s+h):
            continue
        if not (h > Q(1, 2 ** 15)):
            raise AssertionError((n, t, s, h))
        h /= 2
        todo.extend((t+i*h,s+j*h,h) for i in (0,1) for j in (0,1))
    return seen


if __name__ == '__main__':
    constants()
    print('Scalar inequalities passed.',flush=True)
    total = 0
    for n,(D,j) in enumerate(CAPS,2):
        cap_check(n,D,j)
        total += boxes(n,D)
    print('N >= 40, 2 <= n <= 20:',total,'rectangles visited.',flush=True)
    count = 0
    for N in range(3,40):
        for n in range(2,min(N,21)):
            count += direct(N,n)
    print('N < 40, 2 <= n <= 20 and n < N:',count,'positive knots passed.')

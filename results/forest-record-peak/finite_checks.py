"""Check the finite endpoint brackets and all adjacent slopes by integer arithmetic."""
from fractions import Fraction
from math import comb, factorial

def require(ok, *data):
    if not ok:
        raise ArithmeticError(data)

def count_rows(N):
    rows = [[1]]
    for n in range(1, N+1):
        r = [0] * (n+1)
        for i in range(n):
            w = comb(n-1, i) * (i+1) * (n-i)**max(0, n-i-2)
            for j, val in enumerate(rows[i]):
                r[j+1] += val*w
        require(sum(r) == (n+1)**(n-1), n)
        rows.append(r)
    return rows

def brackets(N=100, M=48):
    require(2 <= M <= N)
    rows = count_rows(N)
    f = list(map(factorial, range(2*M+1)))
    H = [Fraction(0)]
    for j in range(1,N+1):
        H.append(H[-1]+Fraction(1,j+1))
    modes = slopes = 0
    for n in range(1,N+1):
        row = rows[n]
        high = max(row)
        for j in range(1,n+1):
            if row[j] == high:
                h = H[j]
                error = (2+3*h)*(1+h+Fraction(j*(j+1),n))
                require((j-1)**2-(2*j-1)*H[j-1] <= n <= j*j-2*j*h+error, n,j)
                modes += 1
        if n > M:
            continue
        # At index k the vector stores (2i)! [x^i] (n-D)^(n-k-1)/(1-x)^2.
        # The quotient (2i)! / ((2i-2r)! (r+1)) is integral for 1 <= r <= i.
        a = [(i+1)*f[2*i] for i in range(n)]
        for k in range(n-1,0,-1):
            h = H[k]
            Q = Fraction(k*(k+1),n)
            G = n-k*k+2*k*h
            scale = a[k]*f[n-1]
            require(scale > 0, n,k)
            delta = Fraction(n*(row[k+1]-row[k])*f[n-k]*f[2*k], scale)
            require(G-(2+3*h)*(1+h+Q) <= delta <= G+h, n,k,delta)
            slopes += 1
            a = [n*a[i]-sum(a[i-r]*(f[2*i]//(f[2*(i-r)]*(r+1)))
                            for r in range(1,i+1)) for i in range(k)]
    require(slopes == M*(M-1)//2)
    print(f"checked {modes} maximizers through order {N} and {slopes} slopes through order {M}")

if __name__ == '__main__':
    brackets()

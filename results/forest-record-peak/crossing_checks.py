"""Independent exact tests for the movement of the forest record modes."""
from fractions import Fraction as F
from math import comb


def require(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def counts(limit):
    table = [[1]]
    for n in range(1, limit + 1):
        row = [0] * (n+1)
        for a in range(1, n+1):
            i = n-a
            weight = comb(n-1, a-1) * a**max(a-2, 0) * (i+1)
            for k, old in enumerate(table[i]):
                row[k+1] += old * weight
        require(sum(row) == (n+1)**(n-1), n)
        table.append(row)
    return table


def main(limit=36):
    require(limit >= 25)
    rows = counts(limit)
    for k, n in enumerate([2, 4, 7, 12, 17, 25], 1):
        require(rows[n][k+1] > rows[n][k], n, k)
        if n > k+1:
            require(rows[n-1][k+1] < rows[n-1][k], n, k)
    for k, n in enumerate([1, 2, 4, 7, 12, 17], 1):
        require(all(rows[n][k] > r for i, r in enumerate(rows[n]) if i != k), n, k)

    D = [F(0)] + [F(1, i+1) for i in range(1, limit+1)]
    L = [F(0)] + [F(1, i) for i in range(1, limit+1)]
    H = [sum(L[:i+1]) for i in range(limit+1)]
    DL = [sum(D[r]*L[i-r] for r in range(i+1)) for i in range(limit+1)]
    h = [H[i+1]-1 for i in range(limit)]
    T = [sum(DL[:i+1]) for i in range(limit)]
    c = [k*k-2*k*h[k]+T[k] for k in range(limit)]
    Y = [[(k-1)*D[i]+(k+1)*L[i]-DL[i] for i in range(k+1)] for k in range(limit)]
    E = [sum(i*y for i,y in enumerate(Y[k]))/(k+1) for k in range(limit)]
    require(h[10]>2 and H[10]+1+F(2,12) <= F(11,2) and c[6] > 19)
    for k in range(1, limit-1):
        m = k+1
        gap = c[k+1]-c[k]-E[k]
        require(gap == h[k]*(1-F(1,m)-F(2,m*(m+1)))+F((m-1)**2,m*m*(m+1))-T[k]/m, k)
        if k >= 6:
            require(gap>1, k)
        if 6 <= k <= 9:
            require(gap > F([100,113,124,135][k-6],100), k, gap)
    # Form A separately for each row. The geometric edge at n=k+1 is
    # included, so every comparison has an exact normalization.
    score = {}
    for n in range(2, limit+1):
        a = [F(1)]
        for i in range(1,n):
            a.append(i+1+sum(D[r]*a[i-r] for r in range(1,i+1))/n)
        for k in range(n-1,0,-1):
            z = n-k*(k+1)+sum(a[k-i]*Y[k][i] for i in range(1,k+1))/a[k]
            weight = F(n**n, n*n)
            for i in range(1,k):
                weight *= F(n-i,n)
            require(weight*a[k]*z/n == rows[n][k+1]-rows[n][k], n,k)
            require(z <= n-c[k], n,k)
            if n >= k+2:
                require(z >= n-c[k]-E[k] and z >= score[n-1,k]+1, n,k)
            if k>1 and score[n-1,k-1] <= 0:
                require(z < 0, n,k)
            score[n,k] = z
            a = [a[i]-sum((D[r]*a[i-r] for r in range(1,i+1)),F(0))/n for i in range(k)]
    require(len(score) == limit*(limit-1)//2)
    print(f"checked 6 first transitions, {limit-2} gaps and {len(score)} exact scores through order {limit}")


if __name__ == '__main__':
    main()

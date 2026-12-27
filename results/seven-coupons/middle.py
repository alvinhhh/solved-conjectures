from fractions import Fraction as R


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)


# t-th root rounded upwards on a fixed rational grid
def root(x):
    require(0 <= x <= 2**t)
    N=10**8
    a,b=0,2*N
    while b-a>1:
        m=(a+b)//2
        if m**t*x.denominator >= x.numerator*N**t:
            b=m
        else:
            a=m
    return R(b,N)

for k in range(9,100):
    t=k-1
    V=1+root(R(4**k,4*3**k-6*2**k+4))
    L=V-R(1,10**8)
    require(2<L<V<R(7,3))
    D=root(R(2))
    def gap(j):
        return (3*L)**k/(j*D+7-j)**t-V
    r=R(76,100)
    require(gap(0)>3*V*r**t)
    require(gap(2)>(3*V-2*r)*r**t)
    require(gap(4)>2*(r**k+(2-2*r)**k)+3*(V-2*r)**k)

    l=2*r-1
    h=1-R(2,k)
    C=R(13,10)
    alpha=root(R(3,2))
    require(alpha<2 and R(3,2)/(2-alpha)**t-1<C)
    T=R(2,3)
    for w in (l,h):
        require(gap(4)>C*w**k+6*(1-w)**k+2*T**k+max(T,(V-w)/2)**k)
    def path(a,b):
        m=min(b,3*L/(4*D+3))
        G=(3*L-m)**k/(4*D+2)**t+m**k-V
        for w in (l,h,max(l,min(h,(V-a)/2))):
            v=min(w,V-a-w)
            if G<=C*(w**k+v**k)+3*T**k+6*(1-w)**k:
                require(b-a>R(1,100000))
                c=(a+b)/2
                path(a,c)
                path(c,b)
                return
    path(R(0),R(1))

    N=30 if k==9 else 3 if k<15 else 1
    for i in range(N):
        f,g=R(i,N),R(i+1,N)
        M=(1+3*g)/2
        def J(n,z):
            A=(3-(1-z)**n+3*f*n*z*(1-z)**(n-1))/2
            if 3*f<1:
                return A
            B=3-(1-z)**n-(1-(3*f-1)*z/2)**n
            return max(A,B)
        a,d=R(0),1-h
        for _ in range(16):
            z=(a+d)/2
            if h**t*J(t,z)>(1-z)**t:
                d=z
            else:
                a=z
        require(h**t*J(t,d)>(1-d)**t)
        H=(1+M*d)*root(1/J(t,d))
        Q=R(1)
        for _ in range(10):
            b=1-L+2*root((1+Q**t)/2)
            Q=min(Q,H+b-1)
            require(Q>0)
        require(b>=d)
        require((3+g)/(2*M)*((b+M*d)**k-b**k)+6*d*(3*d)**t<J(k,d)-1)
print('PASS 9-99')

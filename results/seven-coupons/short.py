"""Outward integer bounds for five through eight omissions on seven points."""


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)

N=10**6
def rt(v):
    require(v>=0)
    a,b=0,3*N
    require(b**t>=v)
    while a<b:
        c=(a+b)//2
        if c**t<v: a=c+1
        else: b=c
    return a

def box(m,M,x,X,y,Y):
    global count
    count+=1
    require(count<80000)
    X=min(X,Y,M//3+1)
    Y=min(Y,(M-x+1)//2)
    y=max(y,x)
    if X<x or Y<y or x+2*y>M: return
    A=min(M,rt(I-m**t+(m-x)**t))
    B=min(M,rt(I-m**t+(m-y)**t))
    C=min(M,rt(I-m**t+(X+Y)**t))
    def extra(u):
        return min(u,rt(I-m**t+(m-u)**t)-(m-u))
    E,H=extra(X),extra(Y)
    P=A+B
    gap=m**t-(m-x)**t-(m-y)**t+(m-x-y)**t
    J=I+(M-y)**t-gap
    a=m-X
    P=min(P,2*rt((J+1)//2))
    if 2*a**t>J:
        if a**t>J: return
        P=min(P,a+rt(J-a**t))
    Z=3*U-M-C-P
    if Z>3*M: return

    h=min(E+H,P-2*m+X+Y)
    if h<0: return
    d=U-M-h
    pair=2*rt((I+H**t+1)//2)
    l=max(Z//3,(3*U-M-C-A-pair)//2)
    if l>M or (Z>2*(V-m) and 2*l**t-min(l,max(0,2*l-d))**t>I): return
    base=3*M-U
    L=base+min(E,h//2+1)
    W=base+h
    loss=min(W,M)**t+L**t+(L+max(0,W-M))**t
    if Z>2*(V-m) and 3*Z**t>3**t*(I+loss): return
    widths=[4*(M-m),X-x,Y-y]
    require(max(widths)>1, (k,m,M,x,X,y,Y,Z,P,A,B,C,h,d,l,L,W))
    args=[m,M,x,X,y,Y]
    i=2*widths.index(max(widths))
    mid=(args[i]+args[i+1])//2
    require(args[i]<mid<args[i+1])
    for end in [i,i+1]:
        sub=args.copy()
        sub[end]=mid
        box(*sub)

for k in range(5,9):
    t=k-1
    I=N**t
    num=4*3**k-6*2**k+4
    V=N+rt((4**k*I+num-1)//num)
    U=V-1
    require((U-N)**t*num<4**k*I<=(V-N)**t*num)
    start=3*U//7
    for m in range(start,N,500):
        M=min(N,m+500)
        r=rt(2*m**t-I)-1
        require(3*r>2*M)
        f=rt(I-m**t)
        g=rt(I-m**t+(2*M-2*r)**t)
        require(5*M+f+g<3*U)
    require(U**t*(3*6**t-3*5**t+4**t)>(14*N)**t)
    count=0
    box(start,N,0,N//3+1,0,N//2)
    print(k,U,V,count)

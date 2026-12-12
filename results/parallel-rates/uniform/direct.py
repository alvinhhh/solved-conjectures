"""Independent integer sign check by differentiating the product twice."""
import json
from fractions import Fraction

def require(c):
    if not c:
        raise ArithmeticError("direct product check")

unit=10**70
scale=10**12
m=1166904

def enclose_rate(k):
    x=Fraction(-k,10**8)
    require(-18<x<0)
    # Odd and even Taylor polynomials bound exp(x), since x is negative.
    term=total=Fraction(1)
    for j in range(1,160):
        term=term*x/j
        total+=term
    lo=(total*unit)//1
    hi=-(-(total+term*x/160)*unit//1)
    require(0<lo<hi<unit and hi-lo<=2)
    return lo,hi

def derivatives(a,b):
    # Let p=exp(-at) and q=exp(-bt). Strip the common factor
    # (1-q)^(m-2) from the two derivatives. Scale both by unit^3.
    p,P=enclose_rate(a)
    q,Q=enclose_rate(b)
    A,X=unit-P,unit-p
    B,Y=unit-Q,unit-q
    d=a*p*B+m*b*q*A
    D=a*P*Y+m*b*Q*X
    lo1,hi1=B*d,Y*D
    lo2=(m-1)*b*q*d+(m+1)*a*b*p*q*B-a*a*P*Y**2-m*b*b*Q*X*Y
    hi2=(m-1)*b*Q*D+(m+1)*a*b*P*Q*Y-a*a*p*B**2-m*b*b*q*A*B
    require(0<lo1<hi1 and lo2<hi2<0)
    return lo1,hi1,lo2,hi2

def certificate():
    a,A,c,C=derivatives(1,1768650000)
    b,B,d,D=derivatives(2,1768650001)
    # F_mu'' F_lambda' - F_lambda'' F_mu', with both positive factors omitted.
    lower=d*A-C*b
    upper=D*a-c*B
    require(8493*A*B<scale*lower<scale*upper<8494*a*b)
    return dict(m=m,floorGap=scale*lower//(A*B),scale=scale,
                positiveDeterminant=lower>0,directOrder=2)

if __name__=='__main__':
    print(json.dumps(certificate(),sort_keys=True))

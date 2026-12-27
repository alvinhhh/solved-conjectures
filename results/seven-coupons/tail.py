from fractions import Fraction as Q


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)

K=100

require(Q(1007027,1000000)**99>2)
require(Q(7)*(Q(7)/(2*Q(1007027,1000000)+5))**99>Q(57,10))
for b in (3,4):
 R=Q(b,7)
 e,f=(Q(70,10000),Q(131,10000)) if b==3 else (Q(93,10000),Q(175,10000))
 C,T=R+e,R-f
 W=2*T-C
 rho=max(3*C-1+2*(C-T),2*(C-T)) if b==3 else max(1-W,2*C-1+2*(C-T))
 M=Q(b-1,7)
 L,H=T,M+3*e+2*(e+f)
 require(Q(2,7)+4*e+6*(e+f)<H if b==4 else Q(1,7)+2*e+6*(e+f)<H)
 print(b, 'ratios', *[float(v) for v in [(C/R)**K,15*(T/R)**K,6*432*(rho/W)**(K-1),2*1672*(H/L)**(K-1)]])
 require((C/R)**K>5)
 require(15*(T/R)**K<Q(7,10))
 require((T if b==3 else 1-2*C+T)>Q(1,3))
 require(rho/W<Q(K,K+1) and 6*432*(rho/W)**(K-1)<1)
 require(2*C<1 if b==3 else b-6*C>1-W)
 require(H/L<Q(K,K+1) and 2*1672*(H/L)**(K-1)<1)
 print('b',b,'all simultaneous-tail estimates hold')

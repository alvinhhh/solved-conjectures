"""Cross-checks and counter-controls for the four executable calculations."""
import importlib.util
import itertools
import json
from fractions import Fraction as F
from pathlib import Path
import random
import unittest

here=Path(__file__).resolve().parent

def module(name):
    spec=importlib.util.spec_from_file_location(name,here/(name+'.py'))
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m

class Tests(unittest.TestCase):
    def test_recordings(self):
        for name,runner,path in [('bound','prove','boxes'),('crosscheck','audit','crosscheck'),
                                  ('witness','prove','failure'),('direct','certificate','direct')]:
            result=getattr(module(name),runner)()
            self.assertEqual(json.loads(json.dumps(result)),json.loads((here/(path+'.json')).read_text()))

    def test_interval_arithmetic(self):
        m=module('bound')
        n=module('crosscheck')
        rng=random.Random(33017)
        for j in range(400):
            a,b=sorted(rng.randrange(-3*m.S,3*m.S) for _ in range(2))
            c,d=sorted(rng.randrange(-3*m.S,3*m.S) for _ in range(2))
            x,y=m.I(a,b),m.I(c,d)
            t,r=n.hull(a,b),n.hull(c,d)
            for v,w in itertools.product([a,b],[c,d]):
                for z,l in [(x*y,F(v*w,m.S)),(x.sq(),F(v*v,m.S)),(x/37,F(v,37))]:
                    self.assertLessEqual(z.l,l)
                    self.assertGreaterEqual(z.h,l)
                if c>0:
                    self.assertLessEqual((x/y).l,F(v*m.S,w))
                    self.assertGreaterEqual((x/y).h,F(v*m.S,w))
                for z,l in [(t*r,F(v*w,n.Q)),(t/37,F(v,37))]:
                    self.assertLessEqual(z.lower(),l)
                    self.assertGreaterEqual(z.upper(),l)
        with self.assertRaises(ArithmeticError):
            _=m.one/m.I(0,1)

    def test_common_fields(self):
        m,n=module('bound'),module('crosscheck')
        def overlap(i,j):
            self.assertLessEqual(i.l*n.Q,j.upper()*m.S)
            self.assertLessEqual(j.lower()*m.S,i.h*n.Q)
        for a,b in itertools.product([0,F(1,10**8),F(1,100),F(3,5),1,8,32],
                                      [0,F(1,4096),F(1,2),2,13,17,F(17686486,10**6),18,25]):
            A=int(a*m.S)
            B=int(b*m.S)
            f=m.box(A,A,B,B)
            for i,j in zip(f[:6],n.field(F(a),F(a))+n.field(F(a+b),F(a+b))):
                overlap(i,j)
            overlap(f[6],n.hull(*n.weight(F(a),F(b))))

    def test_matching_differentiation(self):
        # Temporarily give the second formula the first formula's constants.
        m,n=module('bound'),module('crosscheck')
        n.C=F(31,115)
        n.K=40
        for a,b in itertools.product([F(0),F(1,10000),F(1,8),F(1),F(17)],
                    [F(0),F(2),F(17686486,10**6),F(18),F(25)]):
            A,B=int(a*m.S),int(b*m.S)
            data=m.box(A,A,B,B)
            jet=n.evaluate(a,a,b,b,True)
            for p,q in [(m.value(data),jet.x),(m.slope(data,True),jet.a),(m.slope(data,False),jet.b)]:
                self.assertLessEqual(p.l*n.Q,q.upper()*m.S)
                self.assertLessEqual(q.lower()*m.S,p.h*n.Q)

    def test_neighbor_rejected(self):
        for n,sign in [(1166903,1),(1166904,-1)]:
            m,c=module('bound'),module('crosscheck')
            m.N=c.N=n
            gap=F(17686486,10**6)
            b=int(gap*m.S)
            x=m.value(m.box(0,0,b,b))
            y=c.evaluate(F(0),F(0),gap,gap,False)
            self.assertGreater(min(sign*x.l,sign*x.h),0)
            self.assertGreater(min(sign*y.lower(),sign*y.upper()),0)
        w=module('witness')
        w.M-=1
        with self.assertRaises(ArithmeticError):
            w.prove()
        d=module('direct')
        d.m-=1
        with self.assertRaises(ArithmeticError):
            d.certificate()

    def test_wrong_step(self):
        w=module('witness')
        w.B=1_700_000_000
        with self.assertRaises(ArithmeticError):
            w.prove()
        d=module('direct')
        d.scale=10**11
        with self.assertRaises(ArithmeticError):
            d.certificate()

    def test_algebra(self):
        # The multiplier/square identity also holds on arbitrary rational data.
        rng=random.Random(214)
        for m in range(25):
            for turns in range(12):
                R=F(43,100)
                k,c=rng.choice([(40,F(31,115)),(36,F(2847,10000))])
                u=F(rng.randrange(1,101),100)
                g=F(rng.randrange(50,100),100)
                triples=[(u*F(rng.randrange(1,100),100),F(rng.randrange(50,101),100),
                          F(rng.randrange(200),10)) for j in range(m)]
                M=sum(v for v,h,E in triples)
                L=M+sum(v*E for v,h,E in triples)/(M+u)
                theta=g+c-L/k
                total=-u*(1+g*L)+sum(v*(h*(E+v-u-L)-1) for v,h,E in triples)
                A=u*(1+(g-theta)*L-theta*R*R*u)
                rhs=-A
                for v,h,E in triples:
                    B=1+h*(u-v)+(theta-h)*(E-L)+theta*u*(1+2*R)
                    rhs-=v*B
                    n=rng.choice([1,70,1166903])
                    p=n*v/(u+n*v)
                    beta=p*(1+R)**2-R**2
                    y=p*(h-g)
                    z=p*E+u*beta
                    Z=c-y-z/k
                    Phi=1+p*h*(u-v)+u*(g+y)*beta-(1-p)*y*E-k*Z**2/4
                    self.assertEqual((A+n*v*B)/(u+n*v),Phi+(L-z-k*Z/2)**2/k)
                self.assertEqual(total,rhs-theta*(M-R*u)**2)

    def test_padding(self):
        n=1166906
        self.assertLess(F(6*5040*10**8,n**4),F(4,10**12))
        self.assertGreater(F(8493-4,10**12),0)

if __name__=='__main__':
    unittest.main(verbosity=2)

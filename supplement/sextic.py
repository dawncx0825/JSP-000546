"""Sextic field arithmetic and progression maps over the integers."""
from itertools import product
from math import prod
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError("Assertions must be enabled")

class Element(tuple):
    """Power basis of Z[b] with b^6 = 3*b^3 - 3."""
    def __new__(cls, coefficients):
        if isinstance(coefficients,int):
            coefficients=[coefficients]+[0]*5
        assert len(coefficients)==6
        return super().__new__(cls,coefficients)
    def __add__(x,y):
        return Element([a+b for a,b in zip(x,Element(y))])
    __radd__=__add__
    def __neg__(x):
        return Element([-a for a in x])
    def __sub__(x,y):
        return x+(-y)
    def __rsub__(x,y):
        return (-x)+y
    def __mul__(x,y):
        c=[0]*11
        for i,a in enumerate(x):
            for j,b in enumerate(Element(y)):
                c[i+j]+=a*b
        for i in range(10,5,-1):
            c[i-3]+=3*c[i]
            c[i-6]-=3*c[i]
        return Element(c[:6])
    __rmul__=__mul__
    def __pow__(x,n):
        assert n>=0
        return x*(x**(n-1)) if n else Element(1)

b=Element([0,1,0,0,0,0])
a=b**2
assert a**6-3*a**3+9==Element(0)
assert (2*b**3-3)**2==Element(-3)
assert (2*a**3-3)**2==Element(-27)
assert a**3*(2-b**3)==Element(3)
assert F(400,314)**3*F(720,6**6)*421<14
assert 3**11<421**2
x=[b,b**4-2*b,b-b**4]
assert all(t**3==b**3 for t in x)
g7=lambda t:1+t
g13=lambda t:(t**3-1)*(1+t)+t**2
E=lambda t:t**6-9*t**5+36*t**4-63*t**3+63*t**2-36*t+21
assert E(1)==13
assert all(E(g13(t)+1)==Element(0) for t in x)
assert prod(g7(t) for t in x)==1+b**3
assert prod(g13(t) for t in x)==5-b**3
V=25-18*b-16*b**3+4*b**4+4*b**5
W=25+24*b+12*b**2-16*b**3-14*b**4-8*b**5
assert V*(-215+114*b+84*b**2+88*b**3-100*b**4-4*b**5)==Element(1)
assert W*(-215+72*b+72*b**2+88*b**3+14*b**4-76*b**5)==Element(1)
for i,j,k in product(range(2),repeat=3):
    diff=(-1)**i*V**j*W**k-(1+2*(i+j*b+k*b**4))
    assert all(c%4==0 for c in diff)
# Polynomial identities of degree <= 6 follow from 7 distinct integer evaluations.
for t in range(7):
    assert t**6-3*t**3+9-(t**3-2*t+3)**2==t*(t-2)*(4*t**2-t-6)
# The two homogeneous identities have degree 4 in (w^3,z^3).
# Specialize z^3=1 and evaluate at five distinct values of w^3.
for t in range(5):
    for X3,D3,Y in [(8*(2*t-3)*t,8*t-9,16*t*t-36*t+27),
                    (8*(3*t-2),(9*t-8)*t,-27*t*t+36*t-16)]:
        assert Y**2==X3**2-3*X3*D3+9*D3**2
    assert (2*t-3)*t-(8*t-9)==(2*t-9)*(t-1)
print("Sextic field relations, generators, units, initial identity and two curve maps passed.")


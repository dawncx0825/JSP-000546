"""Rational checks for the numerical bounds in Sections 2 and 3."""
from fractions import Fraction as F
from math import gcd,prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def logs(x):
    x=F(x)
    assert 1<=x<=3
    z=(x-1)/(x+1)
    y=sum(2*z**i/i for i in range(1,21,2))
    return y,y+2*z**21/(21*(1-z*z))

l2,h2=logs(2)
l3,h3=logs(3)
assert F('.69314')<l2<h2<F('.69315')
assert F('1.09861')<l3<h3<F('1.09862')
assert sum(F(1,i) for i in range(1,64))>F('4.728')>F('.569')+6*h2
assert l2+l3+1-F(6)/F('6.28')>F('1.835')
for n,u in [(23,'.19'),(17,'.25'),(9,'.4')]:
    # log(n) <= log(24) + n/24 - 1, or use the exact log(9)
    a=2*h3 if n==9 else 3*h2+h3+F(n,24)-1
    assert (1+a)/(n-1)<F(u)
assert 5*h2/2+F('.19')+F('.47')<F('2.404')
for u,a in [('.25','.90'),('.4','.77')]:
    assert logs(F(5,4))[1]/2+h3+F(u)+F(a)<F('2.404')
assert 100**10<2**100 and 101**10<2*100**10
assert 4**10<=3**13
for v,b in [(20,4),(21,5),(25,6)]:
    assert 2**v<=b**10
C=0
for r in range(210):
    assert 4*C<=r+2
    C+=gcd(r,210)==1
assert C==48
primes=[p for p in range(2,210) if all(p%d for d in range(2,p))]
assert len(primes)==46
assert all(3*sum(p<=x for p in primes)<=x for x in range(34,68))
for a,b,e in [(34,36,380),(37,39,430),(100,106,1350),(107,108,1410),
              (109,112,1480),(113,124,1545)]:
    assert prod(p for p in primes if p<=b)**10<=2**e
    assert 694*e<=10*(820 if b<100 else 950)*a
for j,n,lam,r,z,f,g in [
    (3,34,'.82','5.83','5','.221','3.65'),
    (3,40,'1.4','6.32','4','.066','3.36'),
    (2,100,'.95','10','5','.084','1.42'),
    (2,125,'1.4','11.18','5.45','.094','1.22')]:
    lam,r,z,f,g=map(F,(lam,r,z,f,g))
    A,U=(F('.548'),F('.508')) if j==3 else (F('.474'),F('.436'))
    assert r*r<=n and U*r>2
    assert F('.433')*(F(1,12)+F(1,4*n)+F(1,6*n*n))<=A-U
    V=(j*U-A)*r-2*j+j/(2*r)
    D=j*U-A-j/(2*r*r)
    a=A*(F('.69')-lam)
    assert V*z+r*a+F('.47')*(2-1/(2*r))>f
    assert D>0 and 4*D+a>g
    if n==34:
        assert V<0 and 7*h2<z
    else:
        assert V>0 and z<={40:6*l2,100:l2+4*l3,125:5*l3}[n]
K=lambda n: F('.507591')*n-F('.6495')*(F(n,12)+F(1,4)+F(1,6*n))
assert (l3-l2)/2-F(1,4)>-F('.048')
assert 4*h2+3*h3+F(400,432)-1<6
assert F('4.359')**2>19
assert (K(19)-2*F('4.359')+F(1,2))*190-F('.507591')*19*(F('3.4')+F(19,20))>F('1.70')
assert K(20)>=20*F('.445')
for n0,H,mu,nu,u,v in [(20,100,'.224','4.465','.83','1371'),(34,24,'.172','5.82','7.07','101')]:
    mu,nu=map(F,(mu,nu))
    assert mu*nu>=1
    for n,w in [(n0,u),(99,v)]:
        assert ((F('.445')-mu)*n-nu+F(1,2))*H-F('.507591')*n*(F('3.4')+F(n,20))>F(w)
print("Long-range constants, prime counts, four tangent rows and bounded-height margins passed.")


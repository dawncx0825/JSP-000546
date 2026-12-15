"""Rational interval checks for the elementary constants in the paper. Python 3.9+."""
from fractions import Fraction as Q
from math import isqrt
assert __debug__
def log(x):
    x=Q(x)
    assert x>=1
    j=0
    while x>=2:
        x/=2
        j+=1
    def pair(z):
        y=(z-1)/(z+1)
        a=sum(2*y**(2*i+1)/(2*i+1) for i in range(20))
        return a,a+2*y**41/(41*(1-y*y))
    return tuple(u+j*v for u,v in zip(pair(x),pair(Q(2))))
def lo(x):return log(x)[0]
def hi(x):return log(x)[1]
def root(n):
    r=isqrt(n*10**16)
    return Q(r,10**8),Q(r+1,10**8)
def primes(n):
    return [p for p in range(11,n+1) if all(p%d for d in range(2,isqrt(p)+1))]
def report(name,x):
    print(name, (x*10**6).__floor__(), 'millionths (rounded down)')
# H_100-log(101) < gamma, pi>3.14
assert sum(Q(1,i) for i in range(1,101))-hi(101)+lo(Q('6.28'))>Q('2.4')
assert Q(5,2)*hi(2)<Q('1.74')
assert hi(Q(23,22))+hi(23)/22<Q('.19')
assert 2*lo(2)-Q(2,23)*hi(Q(23,2))-Q(48,23)*hi(Q(24,23))>Q('1.08')
C=sum(4*lo(p)*(Q(1,p**j)-Q(1,23)) for p in (2,3,5,7) for j in range(1,5) if p**j<23)
assert C>Q('5.46')
report('C(23) lower bound',C)
assert Q(44,23)*(Q('2.4')-Q('1.74')-Q('.19'))+Q('1.08')+Q('5.46')>Q('7.3')
assert hi(4)<Q('1.4')
for n in range(34,43):
    assert sum(hi(p) for p in primes(n))<Q('.7')*n
assert sum(hi(p) for p in primes(119))<110
assert lo(34)>Q('3.5') and lo(100)>Q('4.6')
for (n,j,c,t),limit in zip([(34,3,'.44','.7'),(43,3,'.44','1.4'),(100,2,'.36','1.1'),(120,2,'.36','1.4')],['.15','.22','.63','.68']):
    c,t=Q(c),Q(t)
    r,s=root(n)
    # G(sqrt(n)) = ((j-1)c sqrt(n) - 2j - j(4c-1/2)/sqrt(n)) log n - c*t*sqrt(n) + 7.3
    v=(j-1)*c*r-2*j-j*(4*c-Q(1,2))/r
    b=v*(lo(n) if v>=0 else hi(n))-c*t*s+Q('7.3')
    report(f'G at n={n}',b)
    assert b>Q(limit)
    assert (j-1)*c*lo(n)-4*j/r-c*Q('1.4')>0
    assert c*(n-4)/s-2+Q(1,2)/s>0
    assert 1-Q(4,n)-Q(1,j)-Q('1.4')/(j*lo(n))>Q('.3')
print('All rational checks passed.')

"""Integer cross-checks for the supplement. Run with Python 3.9+ without -O."""
from itertools import product
from math import prod, gcd, isqrt, factorial
from functools import lru_cache
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def primes(n):
    return [p for p in range(2,n+1) if all(p%q for q in range(2,isqrt(p)+1))]

def val(m,p):
    assert m>0
    v=0
    while m%p==0:
        v+=1
        m//=p
    return v

def price(b,a):
    return (b**100//a**100).bit_length()

def window(n,N,j):
    odd=bool(j)
    def weight(i):
        if i==0 and odd:
            return 0
        a,b=(27**2,32**2) if odd else (1,1)
        R=(4*n*n*3000**4*b)//((n*n+4*(2*i-n)**2)*a)
        return (isqrt(isqrt(R))-2000)//3
    W=[weight(i) for i in range(n+1)]
    def cost(p):
        return max(W[t]+sum(w*val(abs(t-i),p) for i,w in enumerate(W) if i!=t)
                   for t in range(n+1))
    D={p:cost(p) for p in primes(N)}
    S=sum(W[1:])
    B=sum(W[i]*price(n,i) for i in range(1,n+1))
    Q=sum(d*price(p,1) for p,d in D.items())
    C=(isqrt(6000**2*n-1)+1-2000+2)//3
    assert (3*C+2000)**2>=6000**2*n and C<=S
    r,u,v=(100*j,111,34) if odd else (1335,129,15)
    assert r*C+B+Q<=r*S+u*C and (r+v)*C+Q<=r*S,(n,C,W,D)
    return W,D

windows=[(n,n,j) for n,j in enumerate([49,28,24,19,18,16,15,15,15,15],9)]
windows.extend([(19,22,15),(23,33,15),(34,36,0),(37,42,0),(43,49,0),(50,64,0),(65,99,0)])
assert 2**1335<=10500**100
for row in windows:
    window(*row)
print('Height certificates:',len(windows))

def cap(n,L,B,skip2=False):
    result=1
    for p in primes(101 if L==2 else 37):
        if skip2 and p==2:
            continue
        e=val(factorial(n),p)
        u=B
        while u>=p:
            u//=p
            e+=1
        if L==2 or (n,L)==(14,3):
            e-=e%L
        if e>=L:
            result*=p**e
    return result

cases=[
    (34,99,2,[242,840,3720,6888,9408,10200,10500]),
    (9,9,11,[2186,48828124,1792160394036,116490258898218,2**49-1]),
    (10,10,7,[3124,4194303,2**28-1]),
    (11,14,5,[342,14640,1419856,6436342,2**24-1]),
    (14,14,3,[168,2400,24388,65535]),
    (15,33,3,[120,288,1330,12166,29790,32767])]
count=0
for low,high,L,ends in cases:
    for n in range(low,high+1):
        p=103 if L==2 else 41
        assert p>n and p**L>ends[-1]
        assert cap(n,L,3*n)<(n+2)**(n+1)
        assert cap(n,L,3*n,True)<factorial(n)*2**n
        lo=1
        for hi in ends:
            assert n**n*cap(n,L,hi)<factorial(n)*max(3*n+1,lo)**n
            lo=hi+1
            count+=1
print('Capacity intervals:',count)

def masks(k,p):
    for t in range(k):
        yield tuple(p**((val(abs(i-t),p) if i!=t else
                         -val(factorial(t)*factorial(k-1-t),p))%3) for i in range(k))
    yield (1,)*k

@lru_cache(None)
def bits(q,i,v):
    residues={v*x**3%q for x in range(q)}
    return sum(1<<(a*q+d) for a in range(q) for d in range(q)
               if gcd(a,d,q)==1 and (a+i*d)%q in residues)

def matches(c,q):
    m=-1
    for i,b in enumerate(c):
        m &= bits(q,i,b%q)
        if not m:
            return False
    return True

def direct(c):
    return ((c[0],c[2],c[3])==(2,18,1) or (c[0],c[1],c[3])==(3,2,6)
            or any(c[i:i+4]==(1,2,3,4) for i in range(1,len(c)-3)))

for k in range(4,12):
    passed=set()
    for row in product(*(masks(k,p) for p in primes(k-1))):
        c=tuple(map(prod,zip(*row)))
        if matches(c,7) and (k<=5 or matches(c,9)):
            passed.add(c)
            if k>5:
                assert c[:4]==(1,)*4 or direct(c) or direct(c[::-1])
    if k<=5:
        A=[(36,1,2,3),(6,1,4,9),(2,1,4,1)] if k==4 else [(9,1,2,3,4),(1,36,1,2,3),(2,1,2,1,2)]
        assert passed==set(A+[c[::-1] for c in A]+[(1,)*k])
    print('Cubes k =',k,'distinct rows after local tests:',len(passed))

slopes=[(1,0,0),(5,0,2),(9,0,2),(0,1,1),(0,2,1),(0,3,1)]+[(i,0,1) for i in range(11)]
def fit(c,u,v,h):
    for i,x in enumerate(c):
        b=abs(u-v-i*h)
        if b and b!=x and (b,x)!=(8,1):
            return False
    return True

pools=[{r[3:11] for k in range(12,15) for r in masks(k,p)} for p in [2,3,5,7]]
assert list(map(len,pools))==[17,16,10,15]
counts=Counter()
for row in product(*pools):
    c=tuple(map(prod,zip(*row)))
    if not matches(c,7):
        counts[7]+=1
    elif not matches(c,9):
        counts[9]+=1
    elif any(fit(c,*s) for s in slopes):
        counts['fit']+=1
    else:
        assert c==(490,9,4,1,6,25,2,21) and not matches(c,13)
        counts[13]+=1
assert counts=={7:40484,9:108,'fit':207,13:1}
qs=[7,13,19,31,37,43,61]
assert prod(qs)>=15*2**24
for u,v,h in slopes:
    for q in qs:
        for z,t in [(1,0)]+[(i,1) for i in range(q)]:
            F={pow((u-v-i*h)**2*(z+i*t),(q-1)//3,q) for i in range(8)}
            if len(F-{0})<=1:
                assert (h*z+(u-v)*t)%q==0
print('Eight-term windows:',dict(counts),'and',len(qs)*len(slopes),'direction tests')


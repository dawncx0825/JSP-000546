"""Independent square coefficient sieves, using only the standard library."""
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, factorial

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

PRIMES=(2,3,5,7,11,13,17,19)

def square(x):
    return isqrt(x)**2==x

def sf(x):
    for p in PRIMES:
        while x%(p*p)==0:
            x//=p*p
    return x

@lru_cache(None)
def residues(m,c):
    return {c*i*i%m for i in range(m)}

@lru_cache(None)
def bitset(m,i,c):
    R=residues(m,c)
    return sum(1<<(a*m+d) for a,d in product(range(m),repeat=2)
               if gcd(a,d,m)==1 and (a+i*d)%m in R)

@lru_cache(None)
def options(bound,m,r):
    divisors=[1]
    for p in PRIMES:
        if p<=bound:
            divisors += [p*t for t in divisors]
    return [c for c in divisors if r in residues(m,c%m)]

def check(k):
    center=k==0
    size=11 if center else k
    m=24 if center or k>=8 else 8
    others=(5,7,9,11,13) if center else (9,) if k>=12 else ()
    order=sorted(range(size),key=lambda i:abs(2*i-size+1))
    def bound(i):
        if center:
            return max(11+i,22-i)
        if k<=11:
            return 5 if k<=7 else 7
        return max(i,k-1-i)
    if not center:
        profile=(sf(factorial(k-1)),)+tuple(sf(i) for i in range(1,k))
    def shape(row):
        return any(all(square((b+h*i)*c) for i,c in enumerate(row))
                   for b,h in [(j,1) for j in range(13)]+[(1,2)])
    rows=set()
    for a,d in product(range(m),repeat=2):
        if gcd(a,d,m)!=1:
            continue
        candidates={i:options(bound(i),m,(a+i*d)%m) for i in order}
        row=[0]*size
        def visit(depth,P,masks):
            if depth==size:
                c=tuple(row)
                if center:
                    assert c==(1,)*11 or shape(c) or shape(c[::-1]),c
                else:
                    if not square(P) or c[:4]==(1,)*4:
                        return
                    assert c==profile or c[::-1]==profile,(k,c)
                rows.add(c)
                return
            i=order[depth]
            for x in candidates[i]:
                if any((i-j)%gcd(row[j],x) for j in order[:depth]):
                    continue
                bits=tuple(mask & bitset(q,i,x%q) for q,mask in zip(others,masks))
                if all(bits):
                    row[i]=x
                    visit(depth+1,P*x,bits)
        visit(0,1,(-1,)*len(others))
    assert len(rows)==(538 if center else 2)
    print('Central block' if center else 'k = '+str(k),len(rows),'distinct rows',flush=True)

for k in range(6,21):
    check(k)
check(0)

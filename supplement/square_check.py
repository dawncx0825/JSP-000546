"""Verify the simultaneous descent and forcing tables in Section 4.

Run with Python 3.9+ and assertions enabled. All calculations are exact.
The input to the descent is the endpoint profile proved in the paper.
This script does not rerun the coefficient sieves.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import factorial, gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

# Lengths, K, positions, lambda, A, B, local moduli, surviving triple count.
ROWS = [
    ((6,), 30, (1, 3, 5), "1/2", 1, 6, (8,), 2),
    ((7,), 5, (2, 4, 5), "2", 1, 6, (8,), 2),
    ((8,), 35, (3, 4, 6), "6", 105, 210, (3, 5, 8), 4),
    ((9, 10), 70, (1, 5, 7), "1/2", 1, 15, (3, 8), 2),
    ((11,), 7, (2, 4, 7), "2", 3, 10, (3, 8), 2),
    ((12,), 77, (3, 7, 9), "3", 22, 154, (3, 7, 8), 4),
    ((13,), 231, (4, 11, 12), "2", 7, 154, (3, 7, 8), 2),
    ((14,), 3003, (3, 7, 11), "1/2", 39, 182, (3, 7, 8, 11), 4),
    ((15,), 858, (1, 11, 13), "1/2", 3, 198, (3, 5, 8), 2),
    ((16, 17), 1430, (11, 13, 15), "3/2", 33, 78, (3, 5, 8), 2),
    ((18,), 24310, (5, 11, 17), "1/2", 195, 858, (3, 5, 8, 11, 13), 2),
    ((19,), 12155, (11, 13, 17), "1", 220, 390, (3, 5, 8, 11), 2),
]


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def endpoint(k):
    """Remove the largest square factor of (k-1)!."""
    value = factorial(k - 1)
    for p in range(2, k):
        if prime(p):
            while value % (p * p) == 0:
                value //= p * p
    return value


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


@lru_cache(None)
def residues(p, coefficient):
    return frozenset(coefficient * x * x % p for x in range(p))


def possible(p, A, B, g, f, j):
    """Test all choices of u, v, w modulo p for one divisor triple."""
    C = B - A
    for u, v, w in product(residues(p, g), residues(p, A // g), residues(p, f)):
        if p == 8:
            if (u + v) % 2 == 0:
                continue
        elif u == v == 0 and A % (p * p) != 0:
            continue
        if ((u + v + w) % p in residues(p, C // f)
                and (u + w) % p in residues(p, j)
                and (v + w) % p in residues(p, B // j)):
            return True
    return False


def check_descent():
    assert [k for row in ROWS for k in row[0]] == list(range(6, 20))
    squares = residues(8, 1)
    for lengths, K, positions, scale, A, B, moduli, count in ROWS:
        i, j, last = positions
        for k in lengths:
            assert 1 <= i < j < last < k and endpoint(k) == K, k
        factor = Fraction(scale) ** 2 * K
        assert A == factor * (Fraction(1, j) - Fraction(1, last)), lengths
        assert B == factor * (Fraction(1, i) - Fraction(1, last)), lengths
        assert 0 < A < B and all(p == 8 or (p > 2 and prime(p)) for p in moduli)
        # An odd t would give the forbidden square residues v+A and v+B.
        assert not any((v + A) % 8 in squares and (v + B) % 8 in squares
                       for v in squares), lengths
        C = B - A
        survivors = []
        for g, f, jp in product(divisors(A), divisors(C), divisors(B)):
            if all(possible(p, A, B, g, f, jp) for p in moduli):
                assert g == C // f == jp or A // g == C // f == B // jp, (
                    lengths, g, f, jp)
                survivors.append((g, f, jp))
        assert len(survivors) == count, (lengths, survivors)
        print("k=%s  A=%d B=%d  triples=%d" % (
            ",".join(map(str, lengths)), A, B, len(survivors)))


def forcing(p, b, h):
    for z in range(p):
        values = {pow(t * (1 + t * z), (p - 1) // 2, p)
                  for t in range(b, b + 11 * h, h)}
        if len(values - {0}) < 2:
            return False
    return True


def check_forcing():
    # b, h, lower and upper prime cutoffs (inclusive), required exponent.
    tests = [(0, 1, 11, 197, 146), (0, 1, 23, 233, 138)]
    tests.extend((b, 1, 5, 157, 151) for b in range(1, 13))
    tests.append((1, 2, 5, 157, 151))
    assert endpoint(20) == 230945 == 5 * 11 * 13 * 17 * 19
    for b, h, low, high, required in tests:
        primes = [p for p in range(low, high + 1) if prime(p) and forcing(p, b, h)]
        value = prod(primes)
        assert value >= 2 ** required, (b, h, low, high, value)
        if (b, h, low) == (0, 1, 23):
            assert gcd(value, endpoint(20)) == 1
        print(f"b={b} h={h}  [{low},{high}]  primes={len(primes)}  "
              f"floor(log2(product))={value.bit_length() - 1} >= {required}")

    # The first two terms of log(2) = 2 atanh(1/3) give a strict lower bound.
    log_two_lower = 2 * (Fraction(1, 3) + Fraction(1, 81))
    assert 2 * 138 * log_two_lower > 190
    assert 146 * log_two_lower > 100
    assert (151 - 4) * log_two_lower > 100


if __name__ == "__main__":
    check_descent()
    check_forcing()
    print("All 12 descent rows and 15 forcing products verified.")

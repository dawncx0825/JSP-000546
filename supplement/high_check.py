"""Independent checks for the short progressions of prime exponent >= 5.

Run with Python 3.9 or later. All calculations use integers or fractions.
The spectral theorem and the number-theoretic reductions are inputs.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial, isqrt, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def primes_to(n):
    return [p for p in range(2, n + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


PRIMES = primes_to(859)
EXPONENTS = [p for p in PRIMES if 5 <= p <= 42]


def root_interval(x, n):
    """Enclose the positive nth root by bisection on a rational grid."""
    x = F(x)
    assert x > 0 and n >= 1
    scale = 10**9
    lo, hi = 0, (1 + int(x)) * scale
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if F(mid, scale)**n <= x:
            lo = mid
        else:
            hi = mid
    return F(lo, scale), F(hi, scale)


def log_interval(x):
    x = F(x)
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    lo = sum(2*z**(2*r + 1)/(2*r + 1) for r in range(12))
    return lo, lo + 2*z**25/(25*(1 - z*z))


LOG2 = log_interval(2)


def log_bound(x, upper):
    x = F(x)
    t = 0
    while x > 2:
        x /= 2
        t += 1
    return LOG2[upper]*t + log_interval(x)[upper]


def numerical_bounds():
    # D, m, rho, minimum m, cap, lambda, E, lower bound for tame slope
    for d, m, rho, minimum, cap, slope, expense, tame in [
        (4, 5, F(21, 8), 4, F(5, 6), '0.56758', '2.020', '0.567589'),
        (6, 7, F(31, 8), 3, F(2, 3), '0.4548', '3.002', '0.454817'),
    ]:
        slope, expense, tame = map(F, (slope, expense, tame))
        assert m >= minimum and F(2, d) < slope <= cap*(1 - F(1, m))
        if d == 4:
            w = (1 + root_interval(F(1, 2), 4)[0])/2
            margins = [(6, 100, '26.97', '0.0035'), (30, 126, '35.99', '0.0143')]
        else:
            w = (root_interval(F(3, 4), 8)[0] + root_interval(F(1, 12), 8)[0])/2
            margins = [(6, 67, '7.62', '0.0374'), (30, 83, '11.32', '0.0433')]
        radical = root_interval(rho*(1 - F(1, m*m)), 2)[0]
        assert 2*(w*radical - 1)/(rho - 1) > tame > slope
        u = log_bound(rho, True)
        budget = 2*u + 2*(rho/(rho - 1)*u - log_bound(rho - 1, False)) - F('4.83')
        assert log_bound(d, True) + max(0, log_bound(d, True) + budget) <= expense
        for c, n, first, second in margins:
            r = expense + (1 - F(1, d))*log_bound(c, True)
            roots = root_interval(3, d//2)[1] + root_interval(4, d//2)[1]
            assert slope*n*LOG2[0] - 9 - r > F(first)
            assert (slope - F(2, d))*n*LOG2[0] - log_bound(roots, True) - r > F(second)
    assert 3**43 > 2**67 and 5**36 > 2**83
    assert 4*2**67 < 17**17 and 2*17**17 > 3*16**17
    assert 34**17 > 2**86 and 4*34**17 > 5*33**17
    print("Cyclic parameters, four height margins and ratio bounds verified.")


def valuation(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def peak(k, ell, p, j, i):
    if j == k:
        return 0
    if j == i:
        return -valuation(factorial(j)*factorial(k - 1 - j), p) % ell
    return valuation(abs(i - j), p) % ell


def coefficients(k, ell):
    if k == 4:
        for r, s in product(range(5), range(3)):
            c = [1]*4
            if r < 4:
                c[r] *= 2
                c[(r + 2) % 4] *= 2**(ell - 1)
            if s < 2:
                c[3*s] *= 3
                c[3 - 3*s] *= 3**(ell - 1)
            yield tuple(c)
        return
    rows = [[[p**peak(k, ell, p, j, i) for i in range(k)] for j in range(k + 1)]
            for p in primes_to(k - 1)]
    for factors in product(*rows):
        yield tuple(map(prod, zip(*factors)))


def points(c, q, ell):
    """Use z=0,...,q-1 for (z,1) and q for (1,0). Zero c omits a term."""
    assert q in PRIMES and (q - 1) % ell == 0
    assert all(x == 0 or x % q for x in c)
    chi = [pow(i, (q - 1)//ell, q) for i in range(q)]
    factors = [chi[pow(x, ell - 1, q)] for x in c]
    result = []
    for z in range(q + 1):
        values = {v*(chi[(z + i) % q] if z != q else 1) % q
                  for i, v in enumerate(factors)}
        if len(values - {0}) <= 1:
            result.append(z)
    return result


def short_test(k, ell, c):
    # Return exclusion type and largest prime used.
    if ell >= 17 and c[2] == c[3] == 1:
        return 3, 0
    bound = 2**(100 if ell == 5 else 67)
    infinity, divisors = 1, [1]*k
    for q in PRIMES:
        if q > 751 or (q - 1) % ell:
            continue
        assert q >= k
        survivors = points(c, q, ell)
        if not survivors:
            return 0, q
        if survivors == [q]:
            infinity *= q
            if infinity >= bound:
                return 1, q
        elif len(survivors) == 1:
            j = -survivors[0] % q
            if j < k:
                divisors[j] *= q
                if divisors[j]**ell >= (k - 1)*bound:
                    return 2, q
    raise AssertionError((k, ell, c))


def short_checks():
    expected = {
        4: [(10, 1, 4, 0)]*4 + [(10, 0, 4, 1)]*7,
        5: [(26, 2, 8, 0)] + [(28, 2, 6, 0)]*3 + [(26, 0, 6, 4)]*7,
    }
    largest = {4: [751, 337, 661, 677], 5: [401, 337, 617, 599]}
    total = 0
    for k in (4, 5):
        for index, ell in enumerate(EXPONENTS):
            counts, maximum = [0]*4, 0
            for c in coefficients(k, ell):
                test, q = short_test(k, ell, c)
                counts[test] += 1
                maximum = max(maximum, q)
            top = largest[k][index] if ell < 17 else next(q for q in PRIMES if (q-1) % ell == 0)
            assert tuple(counts) == expected[k][index] and maximum == top, (k, ell)
            total += sum(counts)
    assert total == 561
    example = [11, 31, 41, 71, 101]
    assert all(points((2, 1, 16, 1), q, 5) == [q-2] for q in example)
    assert prod(example)**5 > 3*2**100
    print("Four and five terms verified for", total, "choices.")

def make_masks(k, ell, q):
    """Bit t of masks[i][g] means chi(1+i*t)=g."""
    assert q in PRIMES and q >= k and (q - 1) % ell == 0
    chi = [pow(i, (q - 1)//ell, q) for i in range(q)]
    masks = [{} for _ in range(k)]
    for t in range(q):
        for i in range(1, k):
            g = chi[(1 + i*t) % q]
            masks[i][g] = masks[i].get(g, 0) | (1 << t)
    return q, chi, masks


def survives(c, table):
    q, chi, masks = table
    bits = (1 << q) - 1
    inverse = pow(chi[c[0] % q], -1, q)
    for i in range(1, len(c)):
        g = chi[c[i] % q]*inverse % q
        bits &= masks[i].get(0, 0) | masks[i].get(g, 0)
        if bits == 0:
            break
    # The second chart is the single point (0,1).
    return bits != 0 or all(chi[c[i] % q] == chi[i]*chi[c[1] % q] % q
                            for i in range(1, len(c)))


def shape_checks():
    qs = {5: [11], 7: [29], 11: [23], 13: [53], 17: [103],
          19: [191, 229], 23: [47], 29: [59], 31: [311]}
    expected = {6: [39] + [27]*8, 7: [22] + [20]*8, 8: [93]*9,
                9: [54, 64] + [52]*7, 10: [35, 43], 11: [26]}
    pairs = total = 0
    for k in range(6, 12):
        for index, ell in enumerate(EXPONENTS):
            if ell > 31 or (k == 10 and ell > 7) or (k == 11 and ell > 5):
                continue
            tests = [11, 31] if (k, ell) == (6, 5) else qs[ell]
            tables = [make_masks(k, ell, q) for q in tests]
            count = accepted = 0
            unique = set()
            for c in coefficients(k, ell):
                count += 1
                if all(survives(c, table) for table in tables):
                    assert c == (1,)*k or any(
                        all(i == j or c[i] == abs(i - j) for i in range(k))
                        for j in range(k)), (k, ell, c)
                    accepted += 1
                    unique.add(c)
            assert count == (k + 1)**len(primes_to(k - 1))
            assert accepted == expected[k][index] and len(unique) == k + 1, (k, ell)
            total += count
            pairs += 1
    assert (pairs, total) == (39, 206762)
    print("Shapes verified for", pairs, "parameter pairs and", total, "choices.")


def distance_checks():
    power = {
        5: [11,31,41,61,71,101,131,151,181,191,211,241,251,271,281,311,331,401,421],
        7: [29,43,71,113,127,197,211,239,281,337,379,421],
        11: [23,67,89,199,331,353,397,419,463,617,661],
        13: [53,79,131,157,313,443,521,547,599,677,859],
    }
    distance = {
        5: [11,31,41,61,71], 7: [29,43,71], 11: [23,67], 13: [53,79],
        17: [103], 19: [191], 23: [47], 29: [59], 31: [311],
    }
    assert set(distance) == {p for p in EXPONENTS if p <= 31}
    assert set(power) == {p for p in EXPONENTS if p < 17}
    for ell, qs in distance.items():
        bound = 2**(129 if ell == 5 else 86)
        if ell < 17:
            ps = power[ell]
            assert min(ps) > 10 and len(set(ps)) == len(ps) and prod(ps) >= bound
            for q in ps:
                assert points((1,)*6, q, ell) == [q]
        assert min(qs) > 10 and len(set(qs)) == len(qs) and prod(qs)**ell >= bound
        for q in qs:
            for j in range(11):
                c = [abs(i - j) for i in range(6)]
                assert points(c, q, ell) == [-j % q], (ell, j, q)
    assert 2**129 < prod(distance[5])**5 < 2**130
    print("Six-position projective tests and divisibility bounds verified.")


if __name__ == "__main__":
    numerical_bounds()
    short_checks()
    shape_checks()
    distance_checks()


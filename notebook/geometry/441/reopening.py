"""Exact integer cross-checks for square steps. Standard library only."""
from math import isqrt


def divisors(t):
    """Positive divisors of t > 0, once each."""
    if t < 1:
        raise ValueError("A positive integer is required")
    for d in range(1, isqrt(t) + 1):
        if t % d == 0:
            yield d
            if d * d < t:
                yield t // d


def fixed_smaller(u):
    """All pairs with smaller factor u > 1 and square quotient."""
    if u <= 1:
        raise ValueError("Use u > 1")
    t = u * u - 1
    for c in divisors(t):
        b = isqrt(c + u)
        if b * b == c + u:
            d = t // c
            k, v = b * b * d, u + d
            assert u * v == k + 1 and b <= u
            yield k, b, v


def is_closest(n, u, v):
    """No larger smaller factor of n² + 1 is allowed."""
    t = n * n + 1
    return (1 <= u < v and u * v == t and
            all(t % i for i in range(u + 1, n + 1)))


def direct(n):
    """Test the closest pair by descending search, without the divisor law."""
    t = n * n + 1
    u = next(i for i in range(n, 0, -1) if t % i == 0)
    v = t // u
    b = isqrt((n * n) // (v - u))
    if b > 1 and b * b * (v - u) == n * n:
        return n, u, v, b


def fixed_excess(p):
    """All closest pairs at positive excess p other than the infinite case."""
    if p <= 0 or p == 2:
        raise ValueError("Use positive p other than 2")
    for a in divisors(abs(p * p - 4)):
        b, rem = divmod(a**4 + 4 - p * p, 4 * p * a)
        if rem or b < 2:
            continue
        n = a * b
        u, rem = divmod(2 * n + p - a * a, 2)
        v = u + a * a
        if not rem and is_closest(n, u, v):
            assert b * b * (v - u) == n * n
            yield n, u, v, b


def family(m):
    if m < 2:
        raise ValueError("Use m >= 2")
    n = 2 * m**4
    u, v = n + 1 - 2 * m**2, n + 1 + 2 * m**2
    b = m**3
    assert is_closest(n, u, v)
    assert n * n * (v - u) == (4 * m**5)**2
    assert n * n == b * b * (v - u)
    return n, u, v, b


def count_through_ten(limit):
    """Number of qualifying steps at or below limit with excess at most ten."""
    if limit < 0:
        raise ValueError("Use a nonnegative threshold")
    m = isqrt(isqrt(isqrt(limit // 4)))
    return max(0, m - 1) + sum(n * n <= limit for n in (21, 30, 119, 516, 9723))


def check_count():
    """Independent direct factor search at every boundary through K=100,000,000."""
    total = 0
    assert count_through_ten(0) == 0
    for n in range(2, 10001):
        assert count_through_ten(n*n - 1) == total
        hit = direct(n)
        if hit and hit[1] + hit[2] - 2*n <= 10:
            total += 1
        assert count_through_ten(n*n) == total
    assert total == 12
    print("All 12 qualifying steps with excess at most 10 through K=100,000,000 agree.")


def verify():
    assert sorted(fixed_smaller(17)) == [(441, 7, 26), (900, 5, 53)]
    first = [(21, 17, 26, 7), (30, 17, 53, 5), (32, 25, 41, 8)]
    assert list(filter(None, map(direct, range(2, 33)))) == first
    expected = {
        1: [first[0]],
        5: [(119, 97, 146, 17), (9723, 9505, 9946, 463)],
        10: [first[1], (516, 449, 593, 43)],
    }
    possible = [p for p in range(1, 11) if any((r*r + 1) % p == 0 for r in range(p))]
    assert possible == [1, 2, 5, 10]
    print("p n K u v b")
    for p in range(1, 11):
        rows = (list(map(family, range(2, 5))) if p == 2 else
                sorted(fixed_excess(p)))
        if p != 2:
            assert rows == expected.get(p, [])
        for n, u, v, b in rows:
            assert direct(n) == (n, u, v, b) and u + v == 2 * n + p
            assert p * u == (n - u)**2 + 1
            print(p, n, n * n, u, v, b)
    print("Checked u = 17, all square steps through 1024, and excesses 1 to 10.")
    print("For the infinite family p = 2 the script samples m = 2, 3, 4.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    verify()
    check_count()

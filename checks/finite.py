#!/usr/bin/env python3
"""Finite checks for the prescribed-order paper. Standard library only.

Run with python3 -B checks/finite.py from the package root. Every test
is deterministic. Counts concern these finite ranges alone.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial, gcd, isqrt, lcm, prod


@lru_cache(None)
def units(n):
    return tuple(x for x in range(n) if gcd(n, x) == 1)


def phi(n):
    return len(units(n))


@lru_cache(None)
def divisors(n):
    return tuple(k for k in range(1, n + 1) if n % k == 0)


@lru_cache(None)
def prime_factors(n):
    factors = []
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        if n < d * d:
            break
    if n > 1:
        factors.append(n)
    return factors


def is_prime(n):
    return n > 1 and prime_factors(n) == [n]


@lru_cache(None)
def order_mod(n, x):
    assert gcd(x, n) == 1
    y = 1
    for k in range(1, n + 1):
        y = y * x % n
        if y == 1 % n:
            return k
    raise AssertionError((n, x))


def radical_and_twist():
    # Roots of a given order correspond to unit exponents. Taking j-th
    # powers should hit each primitive root of the new order equally often.
    count = 0
    for a, j in product(range(1, 121), repeat=2):
        b = a // gcd(a, j)
        got = Counter((i * (j // gcd(a, j))) % b for i in units(a))
        assert got == Counter({i: phi(a) // phi(b) for i in units(b)})
        count += 1
    print("Power maps with uniform fibres", count)
    # In the group of LCM-th roots, record the product exponent. Check
    # every primitive twist, including ones of different order from a.
    pairs = 0
    fixed = 0
    tests = 0
    for a, t in product(range(1, 61), repeat=2):
        modulus = lcm(a, t)
        exponents = Counter()
        for v in units(t):
            events = {r: [] for r in divisors(a)}
            for u in units(a):
                e = (u * (modulus // a) + v * (modulus // t)) % modulus
                order = modulus // gcd(modulus, e)
                loss = a // gcd(a, order)
                assert a // loss <= order and order % (a // loss) == 0
                for r in divisors(loss):
                    events[r].append(u)
                exponents[e] += 1
                pairs += 1
            for r, uu in events.items():
                assert len({u % r for u in uu}) <= 1
                assert len(uu) * phi(r) <= phi(a)
                tests += 1
            fixed += 1
        # Every primitive root of a resulting order has the same
        # multiplicity. Recover the exponent set without omitting zeros.
        by_order = {}
        for e in range(modulus):
            order = modulus // gcd(modulus, e)
            by_order.setdefault(order, exponents[e])
            assert by_order[order] == exponents[e]
        assert sum(phi(k) * c for k, c in by_order.items()) == phi(a) * phi(t)
    print("Products of primitive roots", pairs)
    print("Fixed twists and first orders", fixed)
    print("Divisor events including full cancellation", tests)


def obstruction():
    # For these v, all rational primes of order v for base 2 divide b.
    out = []
    for v in range(3, 32, 2):
        if not is_prime(v):
            continue
        factors = prime_factors(2**v - 1)
        b = prod(factors)
        assert b % 2 and gcd(v, b) == 1
        n = v * b
        assert n // gcd(n, b) == v
        for p in factors:
            assert order_mod(p, 2) == v
            assert p > v and n % p == 0
        out.append(v)
    print("Radical obstructions checked at reduced orders", *out)


def primary(q):
    # Both conjugates may be used. For a+bi primary we need a odd,
    # b even and a+b congruent to 1 modulo 4.
    for b in range(2, isqrt(q) + 1, 2):
        a = isqrt(q - b**2)
        if a * a + b * b == q:
            if (a + b) % 4 != 1:
                a = -a
            assert a % 2 and (a + b) % 4 == 1
            return (a, b), (a, -b)
    raise AssertionError(q)


def sign(x, p):
    assert x == 1 or x == p - 1
    return 1 if x == 1 else -1


def quartic():
    primes = [p for p in range(5, 2001, 4) if is_prime(p)]
    count = 0
    types = Counter()
    for p, q in product(primes, repeat=2):
        if p == q or pow(q, (p - 1) // 2, p) != 1:
            continue
        left = sign(pow(q, (p - 1) // 4, p), p)
        right = sign(pow(p, (q - 1) // 4, q), q)
        types[left, right] += 1
        for (a, b), (c, d) in product(primary(q), primary(p)):
            i = -c * pow(d, -1, p) % p
            assert i * i % p == p - 1
            symbol = sign(pow((a + b * i) % p, (p - 1) // 2, p), p)
            assert left * right == symbol
            count += 1
    assert len(types) == 4
    print("Quartic reciprocity sign tests, both conjugates", count)
    print("Ordered pairs by quartic signs", sorted(types.items()))


@dataclass(frozen=True)
class Jet:
    """Exact power series modulo t^3, with t = 1/V."""
    a: F
    b: F = F(0)
    c: F = F(0)

    def __add__(self, other):
        return Jet(self.a + other.a, self.b + other.b, self.c + other.c)

    def __neg__(self):
        return Jet(-self.a, -self.b, -self.c)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return Jet(self.a * other.a, self.a * other.b + self.b * other.a,
                   self.a * other.c + self.b * other.b + self.c * other.a)

    def inverse(self):
        assert self.a == 1
        return Jet(1, -self.b, self.b**2 - self.c)

    def logarithm(self):
        assert self.a == 1
        return Jet(0, self.b, self.c - F(self.b**2, 2))


def third_coefficient():
    # Let l = log(lambda), y = lambda Z exp(h/V). Vary formal parameters
    # independently so that an accidental numerical identity cannot mask
    # an error in an expansion. Coefficients below are exact fractions.
    t = Jet(0, 1)
    one = Jet(1)
    two = Jet(2)
    count = 0
    grid = [F(-4), F(-7, 3), F(-1), F(0), F(5, 2)]
    for l, h, r in product(grid, repeat=3):
        A = 1 - l
        log_y_over_V = Jet(1, l, h)
        inv_log_y = t * log_y_over_V.inverse()
        density = one + inv_log_y + two * inv_log_y * inv_log_y
        b = Jet(1, h, h**2 / 2) * log_y_over_V.inverse() * density
        assert b.b == A + h
        # The PNT and partial-summation input before simplification.
        correction = (inv_log_y + Jet(3) * inv_log_y * inv_log_y) * density.inverse()
        mean_offset = log_y_over_V.logarithm() - correction
        saving = b * (one - b.logarithm() - mean_offset)
        assert saving == Jet(1, A, A**2 + 2 - (h + 1)**2 / 2)
        z_ratio = Jet(1, r, r * (A + r))
        v_ratio = one + t * z_ratio.logarithm()
        # 1/V' = 1/V modulo t^3. The conversion V/V' still contributes.
        assert t * v_ratio.inverse() == t
        transferred = saving * z_ratio * v_ratio.inverse()
        assert transferred == Jet(1, A + r, saving.c + r * (2*A + r - 1))
        count += 1
    print("Exact expansions through the third term", count)


def totient(n):
    # A different implementation, using the prime-power formula.
    ans = n
    for p in prime_factors(n):
        ans = ans // p * (p - 1)
    return ans


def powers_and_overlap():
    # Integers via x^k - 1 = product_{d|k} Phi_d(x).
    @lru_cache(None)
    def cyclo(n, x):
        numerator = x**n - 1
        denominator = prod(cyclo(d, x) for d in divisors(n) if d < n)
        value, rem = divmod(numerator, denominator)
        assert rem == 0
        return value

    powers = 0
    for level, exponent in product(range(1, 33), repeat=2):
        orders = [level * c for c in divisors(exponent)
                  if (level * c) // gcd(level * c, exponent) == level]
        assert sum(totient(k) for k in orders) == exponent * totient(level)
        for base in (3, 5):
            assert cyclo(level, base**exponent) == prod(cyclo(k, base) for k in orders)
        powers += 1
    print("Power factorizations at each of two integer bases", powers)

    blocks = 0
    for level in range(1, 1501):
        assert totient(level) == sum(gcd(i, level) == 1 for i in range(1, level + 1))
        for i in range(level.bit_length()):
            start = 1 << i
            cs = [c for c in divisors(level) if start <= c < 2 * start]
            total = F(0)
            for c in cs:
                u = level // c
                short = sum(d <= 2 * start for d in divisors(u))
                multiplicity = len(divisors(c)) * short
                assert len(cs) <= multiplicity
                total += F(totient(c) * totient(u), totient(level) * multiplicity)
            assert total <= 1
            blocks += 1
    print("Dyadic overlap sums, including empty blocks", blocks)


def reciprocity():
    # A least nonresidue exceeding 2 does not determine the class mod 4.
    # 71 has least nonresidue 7, and (3/71) and (71/3) have opposite signs.
    assert next(a for a in range(2, 71) if pow(a, 35, 71) == 70) == 7
    assert pow(3, 35, 71) == 1 and 71 % 3 == 2
    count = [0, 0]
    for p in range(3, 1001, 2):
        if not is_prime(p):
            continue
        for q in range(5, 1001, 4):
            if p == q or not is_prime(q):
                continue
            assert sign(pow(p, (q - 1) // 2, q), q) == sign(pow(q, (p - 1) // 2, p), p)
            count[(p % 4) // 2] += 1
    print("Quadratic sign tests at q = 1 mod 4 for p = 1, 3 mod 4", *count)


def common_modulus():
    # Directly test the reduced action for all triples in a box. The random
    # order L can be arbitrarily larger than v. Neither divisibility L | v
    # nor coprimality of the losses with w is assumed.
    triples = 0
    for v, w, level in product(range(1, 81), range(1, 49), range(1, 121)):
        a = v // gcd(v, w)
        loss = a // gcd(a, level)
        shared = a // loss
        r = shared // gcd(shared, w)
        u = level // gcd(level, w)
        assert v % loss == 0 and v % r == 0 and u % r == 0
        assert r * w**2 * loss >= v
        triples += 1
    print("Shared moduli after both order reductions", triples)

    # The prime-removal count needs p and the shared divisor r to be
    # coprime. Count coincidences in actual blocks, also checking both signs.
    cases = 0
    for lower in (20, 60, 180, 540, 1620):
        for threshold in (3, 4, 5, 7, 12, 30):
            observed = 0
            expected = 0
            for n in range(lower, 2 * lower + 1):
                for p in prime_factors(n):
                    for shifted in (p - 1, p + 1):
                        common = gcd(n, shifted)
                        for r in divisors(common):
                            if r >= threshold:
                                assert n % (p * r) == 0
                                observed += 1
            for p in range(2, 2 * lower + 1):
                if not is_prime(p):
                    continue
                for shifted in (p - 1, p + 1):
                    for r in divisors(shifted):
                        if r >= threshold:
                            expected += (2 * lower) // (p * r) - (lower - 1) // (p * r)
            assert observed == expected
            cases += 1
    print("Dyadic prime-removal identities", cases)


def power_convolution():
    # Work with the exact valuation at a prime p. Use the powers b^k
    # themselves to recover the weights by subtraction over proper divisors.
    # All quantities are rational after omitting the fixed log p / h(b).
    @lru_cache(None)
    def valuation(base, n, p):
        y = base**n - 1
        exponent = 0
        while y % p == 0:
            exponent += 1
            y //= p
        return exponent - sum(valuation(base, i, p) for i in divisors(n) if i < n)

    cases = 0
    for base, p, r in product((2, 3), (2, 3, 5, 7, 11, 17, 31), range(1, 8)):
        # With a,t <= 10 the product has order at most 100, so all orders
        # needed by its r-th power have size at most 100*r.
        P = {d: F(valuation(base, d, p), totient(d)) for d in range(1, 100 * r + 1)}
        assert min(P.values()) >= 0
        Q = {d: F(valuation(base**r, d, p), r * totient(d)) for d in range(1, 101)}
        major = {u: max(P[d] for d in range(u, 100 * r + 1, u)) for u in range(1, 11)}
        for a, t in product(range(1, 11), repeat=2):
            m = lcm(a, t)
            bound = sum(major[a // j] / totient(j) for j in divisors(a))
            for e in units(t):
                orders = [m // gcd(m, u * (m // a) + e * (m // t)) for u in units(a)]
                assert sum(Q[level] for level in orders) <= totient(a) * bound
                cases += 1
    print("Twisted power convolutions at a single prime", cases)


def fifth_coefficient():
    """Check both expansions modulo t^5 using exact rational arithmetic."""
    def series(*a):
        assert len(a) <= 5
        return tuple(F(x) for x in a) + (F(0),) * (5 - len(a))

    def add(*args):
        return tuple(map(sum, zip(*args)))

    def mul(x, y):
        return tuple(sum(x[i] * y[j-i] for i in range(j+1)) for j in range(5))

    one, t = series(1), series(0, 1)

    def poly(x, *coeffs):
        ans = series()
        for c in reversed(coeffs):
            ans = add(series(c), mul(x, ans))
        return ans

    def inv(x):
        assert x[0] == 1
        return poly(add(x, series(-1)), 1, -1, 1, -1, 1)

    def log(x):
        assert x[0] == 1
        return poly(add(x, series(-1)), 0, 1, F(-1, 2), F(1, 3), F(-1, 4))

    # Integrate the prime density with u=log(y/x). The moments of
    # exp(-u) are j!, and -log(1-v)/(1-v) has harmonic coefficients.
    moments = [factorial(j) for j in range(5)]
    integral = [moments[j] * sum(F(1, i) for i in range(1, j+1)) for j in range(5)]
    assert integral == [0, 1, 3, 11, 50]
    assert mul(series(*integral), inv(series(*moments))) == series(0, 1, 2, 7, 33)
    exp_minus_t = series(*(F((-1)**i, v) for i, v in enumerate(moments)))
    # Each coefficient through t^4 has degree at most four in each
    # of A and r. Use five distinct nodes per variable.
    values = [F(-4), F(-7, 3), F(0), F(5, 2), F(5)]
    cases = 0
    for A, r in product(values, repeat=2):
        ell = series(1, 1-A, -1)  # log(y) / V
        q = mul(t, inv(ell))
        density = poly(q, *moments)
        b = mul(exp_minus_t, mul(inv(ell), density))
        correction = mul(poly(q, *integral), inv(density))
        saving = mul(b, add(one, correction, mul(series(-1), add(log(b), log(ell)))))
        K = A**3 + 6*A + F(7, 2)
        E = A**4 + F(23, 2)*A**2 + F(27, 2)*A + F(509, 24)
        assert saving == series(1, A, A**2 + 2, K, E)
        C = A**2 + 2 + r*(2*A + r - 1)
        fourth = K + r*(3*A**2 - 3*A + 4) + r*r*(3*A - F(5, 2)) + r**3
        fifth = (E + r*(4*A**3 - 6*A**2 + 16*A - 1) + r**2*(6*A**2 - 10*A + 8)
                 + r**3*(4*A - F(13, 3)) + r**4)
        # Solve the implicit cutoff by iteration, gaining one order
        # each time. Then check the lower polynomial at both endpoints.
        def move(f, local):
            ratio = add(one, mul(series(0, r), f))
            scale = inv(add(one, mul(t, log(ratio))))
            return mul(mul(ratio, scale), poly(mul(t, scale), *local))

        result = one
        for _ in range(4):
            result = move(result, saving)
        assert result == series(1, A+r, C, fourth, fifth)
        lower = add(saving, series(0, 0, 0, 0, -1))
        for rho in (0, 1):
            f = series(*result[:4], rho)
            assert move(f, lower) == add(f, series(0, 0, 0, 0, fifth-1-rho))
        cases += 1
    print("Exact fifth-term expansions and moving cutoffs", cases)


def sieve_and_branches():
    # Check factorial moments by enumeration in both orders. The zero
    # residue for x is excluded. Tuple entries may coincide.
    moments = 0
    for q in (5, 13, 17, 29, 37):
        powers = {pow(h, 4, q) for h in range(1, q)}
        sets = [{x for x in range(1, q) if (h*x-1) % q in powers} for h in range(q)]
        for length in (1, 2, 3):
            hits = [len(set.intersection(*tup)) for tup in product(sets, repeat=length)]
            assert sum(hits) == (q-1) * len(powers)**length
            lhs = sum(v*(v-1) for v in hits)
            rhs = sum(sum(x in b and y in b for b in sets)**length
                      for x in range(1, q) for y in range(1, q) if x != y)
            assert lhs == rhs
            moments += 1
    print("Fourth-power tuple moments", moments)
    # In a cyclic group of order n, isolate primitive roots on the
    # branch indexed by the image of a k-th power, for each r | n.
    branches = 0
    for n in range(2, 151):
        for r in divisors(n):
            k = n // r
            P = prod(q for q in prime_factors(k) if r % q)
            mu = {l: (-1)**len(prime_factors(l)) for l in divisors(P)}
            for x in range(n):
                if gcd(x, r) != 1:
                    continue
                assert sum(mu[l] for l in mu if x % l == 0) == (gcd(x, n) == 1)
                branches += 1
    print("Exact-order branch selections", branches)


def simple_contacts_and_classes():
    # Compare inclusion-exclusion on each branch to direct testing
    # modulo p^2. Use two lifts to distinguish the simple contacts.
    tests = branches = 0
    for p in range(3, 130, 2):
        if not is_prime(p):
            continue
        generator = next(i for i in range(2, p) if order_mod(p, i) == p-1)
        lift = pow(generator, p, p*p)
        for n in divisors(p-1)[1:]:
            root = pow(lift, (p-1)//n, p*p)
            for r in divisors(n):
                k = n//r
                P = prod(q for q in prime_factors(k) if r % q)
                for j in range(n):
                    if gcd(j, r) != 1:
                        continue
                    zeta = pow(root, j*k, p*p)
                    for shift in (0, p):
                        x = (pow(root, j, p*p) + shift) % (p*p)
                        total = 0
                        for ell in divisors(P):
                            target = pow(zeta, pow(ell, -1, r), p*p)
                            diff = (pow(x, k//ell, p*p) - target) % (p*p)
                            hit = diff != 0 and diff % p == 0
                            assert hit == (pow(x, n, p*p) != 1 and
                                           all(pow(x, n//q, p) == 1 for q in prime_factors(ell)))
                            total += (-1)**len(prime_factors(ell)) * hit
                            tests += 1
                        assert total == (order_mod(p, x % p) == n and pow(x, n, p*p) != 1)
                        branches += 1
    print("Contacts modulo p^2 and branch sums", tests, branches)
    count = 0
    for n in range(2, 301):
        for sign in (-1, 1):
            counts = Counter(n//gcd(n, a-sign) for a in units(n))
            for t in divisors(n):
                assert counts[t] <= phi(t)
                assert phi(t) * phi(n//t) <= phi(n)
                count += 1
        # The two conjugates of sqrt(2) give t=1,2 with positive sign.
        if n % 2:
            assert [a for a in units(n) if n//gcd(n, a-1) in (1, 2)] == [1]
    print("Exact torsion class bounds", count)


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimisation. These checks use assertions.")
    radical_and_twist()
    obstruction()
    powers_and_overlap()
    common_modulus()
    power_convolution()
    reciprocity()
    quartic()
    third_coefficient()
    fifth_coefficient()
    sieve_and_branches()
    simple_contacts_and_classes()
    print("All finite checks passed.")


if __name__ == "__main__":
    main()

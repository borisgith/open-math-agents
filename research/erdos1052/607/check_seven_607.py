"""Exact product check for the 49 seven-prime supports in the 607 family.

Run with Python 3 and its standard library. The Lean reduction proves the
six fixed primes, the 49-element cover, and the implication from its H1
product inequality to exclusion. This program checks that inequality in
ordinary integer/rational arithmetic. It is independent of the Lean kernel.

For a simple prime t of n, each odd prime divisor of t+1 outside S is simple,
and can be used only once over all t+1. Assign t to its least such divisor
if it has one. The resulting paths are increasing and each vertex has at
most one successor. If y follows x, y>=2x-1. The product along a path
starting at x is at most (x+1)/(x-1) by backwards induction. The program
uses this bound above the cutoff and calculates tighter individual bounds
below it, scanning primes in increasing order to check every allowed vertex.

Roots have t+1 = 2^k*u with u=1 or u S-smooth. For u>1, (t+1)%3=2
because the simple factor 3 already occurs in 5+1. Consequently allowable
k for fixed u have a fixed parity. The product of all above-cutoff root
path bounds is at most 1/(1-sum(2/(t-1))); the sum is bounded by geometric
series for each small u, and by the full Euler product for large u.
"""
from array import array
from fractions import Fraction as F
from math import isqrt, prod

FIXED = (65537, 4365089, 58689313, 38899171806337, 731762088686190817,
         7941317009635833532183463618657)
CORE = (3, 5, 7, 19, 31, 223, 607)
CASES = (5749,5839,5851,6037,6079,6121,6151,6211,6217,6229,6271,6277,6301,
         6361,6379,6421,6427,6547,6691,6709,6841,6961,6967,7219,7297,7369,
         7411,7507,7537,7561,7621,7639,7681,7687,7867,7951,8017,8167,8191,
         8209,8329,8527,8539,8629,8941,9091,9109,9319,10321)


def smallest_factors(limit):
    """Smallest odd prime factor, zero for odd primes, indexed by n//2."""
    factors = array("H", [0]) * (limit // 2 + 1)
    for p in reversed([p for p in range(3, isqrt(limit) + 1, 2)
                       if all(p % d for d in range(3, isqrt(p) + 1, 2))]):
        first = p*p//2
        count = (len(factors)-first+p-1)//p
        factors[first::p] = array("H", [p]) * count
    return factors


def odd_factors(value, table):
    value //= value & -value
    while value > 1:
        d = table[value//2] or value
        yield d
        value //= d


def root_tail(support, cutoff):
    first = (cutoff+1).bit_length()
    assert 2**first-1 > cutoff
    total = F(4, 2**first-2)  # All exponents, even composite ones.
    smooth = {1}
    for d in support:
        new = set()
        for base in smooth:
            u = base*d
            while u <= cutoff:
                new.add(u)
                u *= d
        smooth.update(new)
    for u in smooth - {1}:
        x = 2*u
        while x-1 <= cutoff or x%3 != 2:
            x *= 2
        total += F(8,3*(x-2))
    remainder = prod(F(d,d-1) for d in support)-sum(F(1,u) for u in smooth)
    assert remainder >= 0
    total += F(4*(cutoff+1),3*cutoff)*remainder
    assert 0 <= total < 1
    return 1/(1-total)


def upper_bound(p, cutoff, table):
    support = {*FIXED,p}
    used = {}
    for q in CORE:
        for d in odd_factors(q+1,table):
            if d not in support:
                assert d not in used
                used[d] = q
    # 3 is saturated by 5. All additional simple primes must be 1 mod 3.
    vertices = {}
    roots = []
    from itertools import chain
    for q in chain(CORE, range(2101,cutoff+1,6)):
        if q in support or q==3967 or table[q//2]:
            continue
        parents = [d for d in odd_factors(q+1,table) if d not in support]
        if len(set(parents))!=len(parents) or any(
                d not in vertices or used.get(d,q)!=q for d in parents):
            continue
        vertices[q] = []
        if parents:
            vertices[min(parents)].append(q)
        else:
            roots.append(q)
    assert all(q in vertices for q in CORE)
    bounds = {}
    for q in reversed(vertices):
        far = max(cutoff+1,2*q-1)
        outside = F(far+1,far-1) if q not in used else 1
        best = max([outside]+[bounds[t] for t in vertices[q]])
        bounds[q] = F(q+1,q)*best
    return ((1+F(1,2**80))*prod(1+F(1,d*d) for d in support) *
            root_tail(support,cutoff)*prod(bounds[q] for q in roots))


def main():
    assert len(CASES) == len(set(CASES)) == 49
    pending = list(CASES)
    checked = {}
    for cutoff in (1000000,30000000):
        table = smallest_factors(cutoff+1)
        for p in pending[:]:
            bound = upper_bound(p,cutoff,table)
            if bound < 2:
                checked[p] = bound
                pending.remove(p)
        print(f"Cutoff {cutoff}: {len(checked)} of 49 excluded", flush=True)
    if pending:
        raise SystemExit(f"Unresolved candidates: {pending}")
    worst = max(checked, key=checked.get)
    print(f"Closest to 2: p={worst}, upper bound <= {((checked[worst]*10**12).__ceil__())}/10^12")


if __name__ == "__main__":
    main()

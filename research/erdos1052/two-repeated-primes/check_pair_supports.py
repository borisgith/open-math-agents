"""Exact follow-up sieve for the two-repeated-prime case of Erdős 1052.

Python 3, standard library; run this file without arguments. The starting
candidate lists and the forced simple divisor are the Lean result in
Fermat4PairBounds.lean. This additional computation is independent of Lean.

For a simple odd prime p of n, all odd factors of p+1 are either in the
repeated set S or smaller simple primes. Across all such p+1, each simple
factor is available only once, by the unitary-perfect identity.

Assign p to the least simple factor c of p+1 if one exists. Each component
is a chain, since c can be used only once and p >= 2c-1. Its product from
p upwards is at most (p+1)/(p-1): one induction step multiplies 1+1/p by
(q+1)/(q-1) for q >= 2p-1. We bound these products backwards over the
complete finite closure through LIMIT. Beyond LIMIT the same bound covers
any possible next prime. Roots are Mersenne primes or p+1 = 2^k*u with
nontrivial S-smooth odd u. The infinite root tail is bounded separately.

All exclusions use exact arithmetic. Integer rounding of chain bounds is
upwards. A surviving z is only a necessary possibility, not an example.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, prod

LIMIT = 10**9
UNIT = 10**30
FERMAT = 65537
CORE = {3, 5, 7, 19, 31, 223, 991, 1783}


def trial_primes(n):
    flags = bytearray(b"\x01") * (n + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            for j in range(p*p, n + 1, p):
                flags[j] = 0
    return [i for i in range(n+1) if flags[i]]


TRIAL = trial_primes(isqrt(LIMIT+1))


@lru_cache(maxsize=None)
def prime(n):
    assert n <= LIMIT+1
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0 or pow(2, n-1, n) != 1:
        return False
    for p in TRIAL:
        if p*p > n:
            break
        if n % p == 0:
            return False
    return True


@lru_cache(maxsize=None)
def odd_factors(n):
    assert 0 < n <= LIMIT+1
    while n % 2 == 0:
        n //= 2
    factors = []
    for p in TRIAL:
        if p*p > n:
            break
        while n % p == 0:
            factors.append(p)
            n //= p
    if n > 1:
        factors.append(n)
    return factors


def supplier(z):
    return (2 if z % 3 == 1 else 4)*z-1


def starting_list(has7927, has8191):
    c = Q(4,3)*Q(7866,7862)
    result = []
    for z in range(2626,9000):
        if not prime(z) or not prime(supplier(z)):
            continue
        if Q(z+1,z-4)*Q(FERMAT+1,FERMAT-4) > Q(2101,2097):
            continue
        t = 4 if z%3==1 else 2
        rate = c*(Q(z,z-1)*Q(FERMAT,FERMAT-1)-1)-(c/z-Q(t,3*z-t))-(c/FERMAT-Q(2,3*FERMAT-2))
        if has7927 and has8191:
            cut = 176 if z>=7000 else 171 if z>=4000 else 164
        elif has7927:
            cut = 361 if z>=7000 else 349
        else:
            cut = 239 if has8191 else 424
        if rate > Q(cut,10**6):
            result.append(z)
    return result


def upper_integer(a,b):
    return (a*UNIT+b-1)//b


def multiply(a,b):
    return (a*b+UNIT-1)//UNIT


def close_required(required, forbidden, repeated):
    required = set(required)
    pending = list(required)
    used = {}
    while pending:
        p = pending.pop()
        if p in forbidden or p in repeated or not prime(p) or (p < 1899 and p not in CORE):
            return None
        for q in odd_factors(p+1):
            if q in repeated:
                continue
            if q in used:
                return None
            used[q] = p
            if q not in required:
                required.add(q)
                pending.append(q)
    return required, used


def finite_universe(repeated, required, used, forbidden, prime_test=prime):
    # Construct every allowable odd part <= (LIMIT+1)/2. New simple
    # factors may be used once, each kernel prime to any exponent.
    odd = {1}
    def add_factor(p, repeatable):
        for v in list(odd):
            x = v*p
            while x*2 <= LIMIT+1:
                odd.add(x)
                if not repeatable:
                    break
                x *= p
    for p in repeated:
        add_factor(p, True)
    for p in required - used.keys():
        add_factor(p, False)
    found = set(required)
    pending = set(odd)
    while pending:
        new = set()
        for u in pending:
            t = 2*u
            while t <= LIMIT+1:
                p = t-1
                if p >= 1899 and p not in forbidden and p not in repeated and p not in found and prime_test(p):
                    found.add(p)
                    new.add(p)
                t *= 2
        previous = set(odd)
        for p in new:
            add_factor(p, False)
        pending = odd-previous
    return sorted(found)


def large_root_factor(z):
    # For x_i >= 0 and sum x_i <= t < 1, product (1+x_i) <= 1/(1-t).
    # The Mersenne contributions sum to <= 4/(2^k-2), using k as a
    # lower bound for their exponents, including only prime exponents.
    k = 2
    while 2**k-1 <= LIMIT or not prime(k):
        k += 1
    tail = Q(4,2**k-2)
    small_smooth = {1}
    p = 1
    while p <= LIMIT:
        u = p
        while u <= LIMIT:
            small_smooth.add(u)
            u *= FERMAT
        p *= z
    for u in small_smooth-{1}:
        k = 1
        while 2**k*u-1 <= LIMIT or 2**k*u%3 != 2:
            k += 1
        # 3 is already consumed by 5, so subsequent possible exponents
        # differ by at least two. Bound a geometric series with ratio 1/4.
        tail += Q(8,3*(2**k*u-2))
    rest = Q(z,z-1)*Q(FERMAT,FERMAT-1)-sum(Q(1,u) for u in small_smooth)
    # For u>LIMIT, 4/(3(u-1)) <= (4/3)*(LIMIT+1)/LIMIT/u.
    tail += Q(4*(LIMIT+1),3*LIMIT)*rest
    assert 0 <= tail < 1
    return 1/(1-tail)


@lru_cache(maxsize=None)
def possible_large_prime(n):
    """One-sided compositeness witnesses. Passing numbers enlarge the superset."""
    if n<1000:
        return prime(n)
    if n%2==0:
        return False
    d=n-1
    while d%2==0:
        d//=2
    for a in (2,3,5,7,11,13,17):
        y=pow(a,d,n)
        if y==1 or y==n-1:
            continue
        e=d
        while 2*e<n-1:
            y=y*y%n
            e*=2
            if y==n-1:
                break
        else:
            return False
    return True


def fermat_mass(z):
    repeated={z,FERMAT}; needed=CORE|{supplier(z),7927,8191}
    required,used=close_required(needed,set(),repeated)
    universe=finite_universe(repeated,required,used,set(),possible_large_prime)
    mass=0
    for p in universe:
        t=p+1
        while t%FERMAT==0:
            mass+=1
            t//=FERMAT
    return mass


def verdict(z, has7927, has8191, depth=3, exponent_floor=2):
    repeated = {z,FERMAT}
    required = CORE | {supplier(z)}
    forbidden = set()
    for p, present in [(7927,has7927),(8191,has8191)]:
        (required if present else forbidden).add(p)
    initial = close_required(required,forbidden,repeated)
    if initial is None:
        return False
    required, used = initial
    universe = finite_universe(repeated,required,used,forbidden)
    constant = large_root_factor(z)*(1+Q(1,2**48))*(1+Q(1,z**exponent_floor))*(1+Q(1,FERMAT**exponent_floor))
    def possible(vertices, req, no, levels):
        result = close_required(req,no,repeated)
        if result is None:
            return False
        req, used = result
        if prod(Q(p+1,p) for p in req) >= 2:
            return False
        yes = set()
        children = {}
        roots = []
        for p in vertices:
            if p in no:
                continue
            factors = [q for q in odd_factors(p+1) if q not in repeated]
            if len(set(factors)) != len(factors) or any(q not in yes or used.get(q,p)!=p for q in factors):
                continue
            yes.add(p)
            if factors:
                children.setdefault(min(factors),[]).append(p)
            else:
                roots.append(p)
        if not req <= yes:
            return False
        beta = {}
        for p in sorted(yes,reverse=True):
            nxt = max((beta[q] for q in children.get(p,())),default=UNIT)
            if p not in used:
                first = max(LIMIT+1,2*p-1)
                nxt = max(nxt,upper_integer(first+1,first-1))
            beta[p] = multiply(upper_integer(p+1,p),nxt)
        bound = upper_integer(constant.numerator,constant.denominator)
        for p in roots:
            bound = multiply(bound,beta[p])
        if bound < 2*UNIT:
            return False
        if levels == 0 or not yes-req:
            return True
        p = min(yes-req)
        remaining = sorted(yes)
        return possible(remaining,req|{p},no,levels-1) or possible(remaining,req,no|{p},levels-1)
    return possible(universe,required,forbidden,depth)


def main():
    global LIMIT, TRIAL
    keep = None
    for has7927,has8191 in [(False,False),(False,True),(True,False),(True,True)]:
        start = starting_list(has7927,has8191)
        keep = [z for z in start if verdict(z,has7927,has8191)]
        print(f"7927 simple={has7927}, 8191 simple={has8191}: {len(start)} -> {len(keep)}: {keep}",flush=True)
    # In the 3061 case the two repeated exponents are at least three:
    # 61 divides 3061^2+1 but 61 cannot divide n. If the exponent of
    # 65537 were two, both 65537^2+1 and 19+1 would supply the simple prime 5.
    assert (3061**2+1)%61==0 and (FERMAT**2+1)%5==0 and (19+1)%5==0
    LIMIT=10**12
    TRIAL=trial_primes(isqrt(LIMIT+1))
    prime.cache_clear()
    odd_factors.cache_clear()
    if 3061 in keep and not verdict(3061,True,True,depth=20,exponent_floor=3):
        keep.remove(3061)
    print(f"With the 3061 refinement: {len(keep)}: {keep}",flush=True)
    # Only a superset is needed for an upper bound on multiplicity: a
    # compositeness witness may reject an integer, but an unproved probable
    # prime is retained. No probable prime is assumed prime in the proof.
    LIMIT=10**15
    masses=[(z,fermat_mass(z)) for z in keep]
    print(f"Upper bounds for 65537 multiplicity supplied by simple primes <= {LIMIT}: {masses}",flush=True)
    print(f"Multiplicity still required above the cutoff: at least {127-max(m for _,m in masses)}")
if __name__=="__main__":
    main()

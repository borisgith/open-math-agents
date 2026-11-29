# Two repeated odd primes in the Fermat-4 step of Erdős 1052

These results concern H1 of the reduction in [PR 74986](https://github.com/lefttosolve2/open-math-agents/pull/74986). Write `a` for the exponent of 2 in a unitary perfect number `n` and `S` for the odd primes whose squares divide `n`. All the hypotheses of that step apply. Here `S = {z, 65537}` with `z ≠ 65537`. A *simple* prime divides `n` exactly once.

## Lean result

[Fermat4PairBounds.lean](Fermat4PairBounds.lean) proves that when `z ≡ 1 mod 3`, the prime `2z−1` is simple. When `z ≡ 2 mod 3`, the prime `4z−1` is simple. If the specified prime were absent from the simple factors, the corresponding path weight would be at most the weight at `4z`. This contradicts the necessary lower bound on the sum of path weights.

The Lean kernel also checks the exhaustive list of primes passing the finite sieve. The conditional lists are nested inside the 110-element list.

| 7927 simple | 8191 simple | Candidates for z in Lean | After the independent exact search |
|---|---|---:|---:|
| No | No | 10 | 0 |
| No | Yes | 55 | 0 |
| Yes | No | 21 | 0 |
| Yes | Yes | 110 | 8 |

`Pair1052.reduce_remaining` constructs a uniform bound for the parent H1 from bounds for the individual listed values of `z` and a bound for `S.card ≥ 3`. The proof uses finite maxima. The four audited declarations use only the project-approved axioms. The file imports the version of the parent in commit `77f1cef8a6888b2f5d47fb0e55311fb699fb5d6d`.

## Independent exact search

Run `python check_pair_supports.py` with Python 3. The program uses only the standard library, integer arithmetic and exact fractions. It leaves these eight possible values of `z`:

```text
2791  3019  3109  3181  3331  3391  3709  3769
```

Each is a necessary candidate. The search gives neither an example of a unitary perfect number nor a uniform bound for `a`. The eight-element result has its own executable check. The Lean file certifies the preceding 110-element result.

### Why a cutoff for the auxiliary primes is sufficient

1. For each simple odd prime `p`, the factor `p+1` occurs in the unitary-divisor identity. Its odd prime factors belong to `S` or to smaller simple primes. A simple prime can occur as a factor only once across these products. The program generates every permitted odd part through the finite cutoff, closing under new simple primes until the list stops growing. For a faster independent test, comparing this construction to a direct prime-by-prime sieve through 1,100,000 gave identical sets in all 196 starting configurations.
2. Assign each simple `p` to the smallest simple divisor `c` of `p+1`, if there is one. Each `c` can be used once, and `p ≥ 2c−1`, so these assignments form disjoint chains. The product of the factors `1+1/p` along a chain beginning at `p` is at most `(p+1)/(p−1)`. This follows by backwards induction using `q ≥ 2p−1` at the next vertex. The program calculates a sharper bound on finite vertices from their possible successors. It retains the general bound for every possible first successor above the cutoff.
3. Roots satisfy `p+1 = 2^k u` where the odd part `u` is `z^i 65537^j`. For `u=1` the Mersenne tail is bounded by a geometric series. For `u>1`, the factor 3 has already been supplied by `5+1`. Hence `p+1 ≡ 2 mod 3` and permitted exponents for fixed `u` are separated by at least two. Above the cutoff the excesses `2/(p−1)` are bounded by another geometric series. The remaining reciprocal mass of the odd parts is calculated from `(z/(z−1))(65537/65536)`. If the sum of the excesses is at most `T<1`, the product of the corresponding chain bounds is at most `1/(1−T)`.
4. A configuration is impossible if the resulting upper bound for the unitary divisor sum divided by `n` is strictly below 2. It is also impossible if the simple factors already required give a product at least 2, since the factor for 2 itself exceeds 1. A finite inclusion/exclusion split checks both choices for a selected simple prime. Interval multiplication always rounds upwards when calculating an upper bound.
5. The first pass uses a cutoff of one billion. A further pass through one trillion eliminates 3061. In that case the exponent of 3061 is at least three since 61 divides `3061²+1` and cannot divide `n`. The exponent of 65537 is at least three since `65537²+1` and `19+1` cannot both supply the simple prime 5.

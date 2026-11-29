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

`Pair1052.reduce_remaining` constructs a uniform bound for the parent H1 from bounds for the individual listed values of `z` and a bound for `S.card ≥ 3`. The proof uses finite maxima. The audited declarations use only the project-approved axioms. The file imports the version of the parent in commit `77f1cef8a6888b2f5d47fb0e55311fb699fb5d6d`.

### Where the factors of 65537 come from

For every listed `z ≡ 1 mod 3`, let `f` be the exponent of 65537 in `n`. Lean proves that 65537 does not divide `a`, that its exponent in `2^a+1` is exactly one, and that it does not divide `z^e+1`, where `e` is the exponent of `z` in `n`. The second assertion uses lifting the exponent. The third uses modular order certificates and the fact that 5 is already the unique simple prime whose successor supplies 3.

Consequently the sum of the exponents of 65537 in `p+1`, over all simple odd primes `p` of `n`, is exactly `f−1`. Lean proves that this sum is at least 127 and congruent to 127 modulo 128. Some simple prime `p ≥ 262147` contributes an odd number of copies. These statements are in `Pair1052.fermat_seed_exactly_once`, `no_alternate_supply`, `fermat_account` and `simple_source_total`. The conditional Lean theorems apply to all eight candidates from the exact search, and more generally to the residue-one members of the 110-element list.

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

### A large simple prime is required

The independent program also bounds the total contribution to `f−1` from simple primes through `10^15`. For this larger cutoff it keeps every candidate which passes its compositeness filters. A composite which passes can only enlarge the set; the program does not assume these candidates are prime. Summing the multiplicities in all retained `p+1` gives the following upper bounds.

| z | Maximum contribution allowed by the sieve |
|---:|---:|
| 2791 | 74 |
| 3019 | 70 |
| 3109 | 73 |
| 3181 | 78 |
| 3331 | 79 |
| 3391 | 74 |
| 3709 | 82 |
| 3769 | 66 |

The largest upper bound is 82. Combined with the kernel-checked lower bound of 127, this forces at least 45 copies of 65537, counted with multiplicity, to come from `p+1` with simple `p > 10^15`. In particular at least one such `p` exists and is −1 modulo 65537. Several copies may come from the same prime. The cutoff comparison is part of the Python calculation.

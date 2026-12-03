# Numerical checks

Python 3 scripts (standard library only), with their outputs. They are not part of the formal verification.

- `z1.py`: for the primes `p ≡ 3 (mod 4)` with `7 ≤ p < 20000`, the index of `H = <-1, 2>` and whether some admissible
  function (the Legendre symbol times a sign constant on the cosets of `H`) has half sum `≤ 0`: 1135 primes, `H` proper at
  296, a non-positive half sum at 256, the first at `p = 43`.
- `z2.py`: Case 1 of arXiv:2506.02434v7: the displayed bound against the true number of residues for the primes
  `p ≡ 3 (mod 8)` below `2·10^5` (exceeds it only at 67 and 163); Case 2: the primes `p ≡ 7 (mod 8)` below 3000 where the
  extra residue `2(8h+7)` is also the representative of a pair (106 primes, the first at `p = 31`).
- `z3.py`: the construction of Case 1 at `p = 67` as written, with its duplicates (21 produced, 16 distinct).
- `z4.py`: the admissible function at `p = 43` with half sum `-3`.

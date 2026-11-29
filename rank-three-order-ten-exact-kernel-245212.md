# Excluding exact dyadic order ten in A245212

No positive integer divisible by 1024 but not by 2048, with exactly three distinct odd prime factors, satisfies the A245212 divisor equation. In the notation of the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/245212.lean), the conclusion is `OeisA245212.a n ≠ (σ 1 n : ℤ)`, where `σ 1 n` is the sum of the divisors of `n`.

The proof factors the odd part as `p^a q^b r^d`, with increasing primes and positive exponents. The weighted divisor sum of the prefix already rules out `p = 3`, `p = 5` and `p = 7, a ≥ 2`. A separate unrestricted two-prime calculation excludes `1024·7·q^b·r^d`. For `p = 11`, the [219 rectangle certificates](rank-three-order-ten-rectangle-kernel-245212.md) exhaust the possibilities. For `p ≥ 13`, the [earlier prime-pair argument](rank-three-order-ten-exclusion-245212.md) handles every remaining pair and every last prime. The final proof uses these three results directly. It does not require any exclusion at lower dyadic orders or a numerical upper bound on the input integer.

## Replay

The complete source archive is `rank-three-order-ten-exact-kernel-245212.tar.gz` (SHA-256 `7cfa4a01c67b83c60eed846af1079b7a4a9d015dbefec250922f6f3d8cbcc101`). It contains all 1,402 research modules, the replay script, and its instructions. Extract the archive. From a built Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, run:

```sh
lake env python3 /path/to/RankThreeTenDyadicKernel245212/lean_source_bundle_245212.py --workers 2
```

Lean 4.33.1 checked `OMA.RankThreeTenDyadicKernel245212.original`. Its only axioms are `propext`, `Classical.choice`, and `Quot.sound`. The independent GMP searches in the earlier note are not inputs to the proof.

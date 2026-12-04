import OMAStatements.S_mo_383403
import Mathlib

open scoped BigOperators
open OMA.S_mo_383403

/-!
Euler product for the cycle-index Dirichlet series.
`cycleCoefficient C` is multiplicative on coprime arguments (the factorization of a coprime product
is a disjoint sum), `n ↦ n^(-s)` is completely multiplicative, and on prime powers the coefficient
is `Nat.card (C p k)` (using `Nat.card (C p 0) = 1`). Mathlib's `EulerProduct.eulerProduct_tprod`
then gives the identity under the stated absolute summability.
-/

theorem OMA.solution : type_of% @OMA.S_mo_383403.main := by
  intro C _ empty s hsum
  classical
  let f : ℕ → ℂ := fun n => (cycleCoefficient C n : ℂ) * (n : ℂ) ^ (-s)
  have hcc_mul : ∀ {m n : ℕ}, Nat.Coprime m n →
      cycleCoefficient C (m * n) = cycleCoefficient C m * cycleCoefficient C n := by
    intro m n h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [cycleCoefficient]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [cycleCoefficient]
    unfold cycleCoefficient
    rw [if_neg (Nat.mul_pos hm hn).ne', if_neg hm.ne', if_neg hn.ne',
      Nat.factorization_mul_of_coprime h,
      Finsupp.prod_add_index_of_disjoint (by rw [Nat.support_factorization, Nat.support_factorization]; exact h.disjoint_primeFactors)]
  have h1 : f 1 = 1 := by simp [f, cycleCoefficient]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n h
    simp only [f, hcc_mul h, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have h0 : f 0 = 0 := by simp [f, cycleCoefficient]
  have hpk : ∀ (p : Nat.Primes) (k : ℕ),
      f ((p : ℕ) ^ k) = (Nat.card (C p k) : ℂ) * ((p : ℕ) : ℂ) ^ (-(k : ℂ) * s) := by
    intro p k
    have hcc : cycleCoefficient C ((p : ℕ) ^ k) = Nat.card (C p k) := by
      unfold cycleCoefficient
      rw [if_neg (pow_ne_zero _ p.prop.ne_zero), Nat.Prime.factorization_pow p.prop,
        Finsupp.prod_single_index (empty p)]
    simp only [f, hcc, Nat.cast_pow]
    rw [← Complex.natCast_cpow_natCast_mul, show (k : ℂ) * -s = -(k : ℂ) * s by ring]
  have := EulerProduct.eulerProduct_tprod h1 hmul hsum h0
  refine Eq.trans ?_ this
  congr 1
  funext p
  congr 1
  funext k
  exact (hpk p k).symm

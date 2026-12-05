import OMAStatements.S_mo_234306
import Mathlib

open Polynomial

/-!
The restricted infinitude assertion fails for every curve, for a parity reason.
`(1 - a T)²` has degree at most `2`, so `4 - natDegree ≥ 2` and the condition `= 1` never
holds: the set of primes is empty. (Equivalently, the number of zero slopes of `E × E` is
`2 · (p-rank of E)`, which is even.) We use `y² = x³ + 1`, with `4·0³ + 27·1² ≠ 0`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234306.main) := by
  intro h
  apply h 0 1 (by norm_num)
  apply Set.Finite.subset (Set.finite_empty)
  rintro p ⟨hp, hdeg⟩
  have key : ∀ c : ZMod p, 4 - (((1 : (ZMod p)[X]) - C c * X) ^ 2).natDegree ≠ 1 := by
    intro c
    have h1 : ((1 : (ZMod p)[X]) - C c * X).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      simp only [natDegree_one, zero_le, max_le_iff, true_and]
      exact (natDegree_C_mul_le c X).trans natDegree_X_le
    have h2 : (((1 : (ZMod p)[X]) - C c * X) ^ 2).natDegree ≤ 2 :=
      (natDegree_pow_le).trans (by omega)
    omega
  exact key _ hdeg

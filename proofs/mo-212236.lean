import OMAStatements.S_mo_212236
import Mathlib

/-!
Homogeneity at `t = 0` gives `f 0 = 0`. Concavity at the midpoint of `x` and `-x` gives
`f x / 2 + f (-x) / 2 ≤ f 0 = 0`, and both terms are nonnegative, so `f x = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_212236.main := by
  intro E _ _ f hc hn hh x
  have h0 : f 0 = 0 := by simpa using hh 0 le_rfl x
  have key := hc.2 (Set.mem_univ x) (Set.mem_univ (-x)) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hmid : (1/2:ℝ) • x + (1/2:ℝ) • -x = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [hmid, h0, smul_eq_mul, smul_eq_mul] at key
  linarith [hn x, hn (-x)]

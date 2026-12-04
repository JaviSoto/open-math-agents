import OMAStatements.S_mo_220938
import Mathlib

/-!
Mathlib's `succ_mul_catalan_eq_centralBinom`: (n + 1) · catalan n = centralBinom n = C(2n, n).
-/

theorem OMA.solution : type_of% @OMA.S_mo_220938.main := by
  intro n
  exact_mod_cast (succ_mul_catalan_eq_centralBinom n).trans (Nat.centralBinom_eq_two_mul_choose n)

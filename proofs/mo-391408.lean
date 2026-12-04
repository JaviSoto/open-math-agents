import OMAStatements.S_mo_391408
import Mathlib

open scoped BigOperators ArithmeticFunction.Moebius
open OMA.S_mo_391408

/-!
Off-diagonal Mobius correlations on an arithmetic progression.
Summing `μ n · μ m` over `m ≠ n` gives `μ n · (M - μ n)`, so the off-diagonal sum is
`M² - Σ μ(n)²`, and `μ(n)² = 1` exactly for squarefree `n` (else `0`). The bounds follow from
`0 ≤ #squarefree ≤ #S`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_391408.main := by
  intro N q a hq
  dsimp only
  set S := progression N q a with hS
  have h1 : offDiagonal S = (∑ n ∈ S, μ n) ^ 2 - ∑ n ∈ S, (μ n) ^ 2 := by
    unfold offDiagonal
    have h : ∀ n ∈ S, ∑ m ∈ S.erase n, μ n * μ m = μ n * (∑ m ∈ S, μ m) - μ n ^ 2 := by
      intro n hn
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hn]
      ring
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  have h2 : ∑ n ∈ S, (μ n : ℤ) ^ 2 = ((S.filter Squarefree).card : ℤ) := by
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : Squarefree n
    · rw [if_pos hn, ArithmeticFunction.moebius_sq_eq_one_of_squarefree hn]
    · rw [if_neg hn, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]
      ring
  have h3 : ((S.filter Squarefree).card : ℤ) ≤ (S.card : ℤ) := by
    exact_mod_cast Finset.card_filter_le _ _
  have h4 : (0 : ℤ) ≤ ((S.filter Squarefree).card : ℤ) := by positivity
  rw [h1, h2]
  refine ⟨rfl, ?_, ?_⟩ <;> linarith

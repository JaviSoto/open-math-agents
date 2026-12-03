import OMAStatements.S_mo_491065
import Mathlib

open OMA.S_mo_491065

/-!
Countermodel on four values: E Γ a holds iff 0 ∈ Γ, or a ≥ 2, or (a ≥ 1 and not (3 ∈ Γ and 1 ∉ Γ)). All rules are finite checks (`decide`). Weakening fails: E ∅ 1 but not E {3} 1. Transitivity fails: E {3} 2 and E {2} 1 but not E {3} 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_491065.main := by
  refine ⟨fun Γ a => (0 : Value) ∈ Γ ∨ (2 : Value) ≤ a ∨
      ((1 : Value) ≤ a ∧ ((3 : Value) ∉ Γ ∨ (1 : Value) ∈ Γ)),
    ?_, ⟨∅, 3, 1, by decide, by decide⟩, ⟨3, 2, 1, by decide, by decide, by decide⟩⟩
  unfold Rules implication
  beta_reduce
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

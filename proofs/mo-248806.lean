import OMAStatements.S_mo_248806
import Mathlib

/-!
Direct finite checks on the lists [k,1], [1,1,1] and [2,1,1].
-/

theorem OMA.solution : type_of% @OMA.S_mo_248806.main := by
  intro wins
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    by_cases hk1 : k = 1
    · subst hk1; simp at h1
    · have := h2 1 (by omega)
      apply this
      simp [List.count_cons, hk1, Ne.symm hk1]
  · rintro ⟨h1, _⟩; simp at h1
  · refine ⟨by decide, fun b hb => ?_⟩
    interval_cases b <;> decide

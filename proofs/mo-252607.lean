import OMAStatements.S_mo_252607
import Mathlib

/-!
Union bound: the event {exists i, t <= |X_i|} is the union of the d events {t <= |X_i|}, each of probability at most B.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_252607.main := by
  intro Ω _ μ _ d X t B h
  have hU : {ω | ∃ i, t ≤ |X i ω|} = ⋃ i, {ω | t ≤ |X i ω|} := by ext ω; simp
  rw [hU]
  calc μ.real (⋃ i, {ω | t ≤ |X i ω|}) ≤ ∑ i, μ.real {ω | t ≤ |X i ω|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ => h i
    _ = d * B := by simp

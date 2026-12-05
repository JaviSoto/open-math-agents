import OMAStatements.S_mo_195532
import Mathlib

/-!
The unit identity fails: the zero map `ℤ ⊗ ℤ → ℤ` is a linear "action" with
`0 (1 ⊗ 1) = 0 ≠ 1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195532.main) := by
  intro h
  have := h 0 1
  simp at this

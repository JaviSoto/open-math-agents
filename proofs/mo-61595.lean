import OMAStatements.S_mo_61595
import Mathlib

open OMA.S_mo_61595

/-!
Face counts of the two rotation systems, by exhaustive computation.
All five claims are finite statements about explicit permutations of the 14 darts
(`formPerm` of the listed vertex rotations composed with the edge reversal) and are checked
by kernel evaluation, case by case on the two orientation flags.
-/

theorem OMA.solution : type_of% @OMA.S_mo_61595.main := by
  refine ⟨by decide, fun a b => ?_, fun a b => ?_, by decide +kernel, by decide +kernel⟩
  · cases a <;> cases b <;> decide +kernel
  · cases a <;> cases b <;> decide +kernel

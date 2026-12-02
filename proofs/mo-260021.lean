import OMAStatements.S_mo_260021
import Mathlib

/-!
Completing the square: for `g > 0`, `-g x² + 2 a x = a²/g - g (x - a/g)²`, so the integrand is
`exp (a²/g) · exp (-g (x - a/g)²)` pointwise and the constant factor comes out of the integral.
-/

theorem OMA.solution : type_of% @OMA.S_mo_260021.main := by
  intro g a r hg
  have hpt : ∀ x : ℝ, Real.exp (-g * x ^ 2 + 2 * a * x) =
      Real.exp (a ^ 2 / g) * Real.exp (-g * (x - a / g) ^ 2) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [hpt]
  exact intervalIntegral.integral_const_mul _ _

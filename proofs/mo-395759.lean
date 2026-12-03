import OMAStatements.S_mo_395759
import Mathlib

open scoped Interval

/-!
By the fundamental theorem of calculus the first term integrates to Δ = arctan f'(b) - arctan f'(a); the second is (Δ / L) · L with L = ∫ √(1 + f'²) ≥ b - a > 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_395759.main := by
  intro a b hab f hf
  have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hg : ContDiff ℝ 1 (fun y => Real.arctan (deriv f y)) := Real.contDiff_arctan.comp hf'
  have hgd : ∀ x, HasDerivAt (fun y => Real.arctan (deriv f y))
      (deriv (fun y => Real.arctan (deriv f y)) x) x :=
    fun x => ((hg.differentiable one_ne_zero) x).hasDerivAt
  have hcont : Continuous (deriv (fun y => Real.arctan (deriv f y))) :=
    hg.continuous_deriv le_rfl
  have hsq : Continuous (fun x => Real.sqrt (1 + (deriv f x) ^ 2)) :=
    (continuous_const.add (hf'.continuous.pow 2)).sqrt
  have hFTC : ∫ x in a..b, deriv (fun y => Real.arctan (deriv f y)) x =
      Real.arctan (deriv f b) - Real.arctan (deriv f a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hgd x) (hcont.intervalIntegrable _ _)
  have hL : 0 < ∫ x in a..b, Real.sqrt (1 + (deriv f x) ^ 2) := by
    have h1 : ∫ x in a..b, (1 : ℝ) ≤ ∫ x in a..b, Real.sqrt (1 + (deriv f x) ^ 2) :=
      intervalIntegral.integral_mono_on hab.le intervalIntegrable_const (hsq.intervalIntegrable _ _)
        (fun x _ => Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (deriv f x)]))
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
    linarith
  rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
    ((hsq.intervalIntegrable a b).const_mul _), intervalIntegral.integral_const_mul, hFTC]
  field_simp
  ring

import OMAStatements.S_mo_76136
import Mathlib

/-!
The integrand is `exp (-t² + i ω t)`, so Mathlib's complex Gaussian integral
`integral_cexp_quadratic` (with `b = -1`, `c = i ω`, `d = 0`) gives
`(π / 1) ^ (1/2) * exp (-(i ω)² / (4 · (-1))) = √π · exp (-ω² / 4)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_76136.main := by
  intro ω
  have h := integral_cexp_quadratic (b := -1) (c := Complex.I * ω) (d := 0) (by simp)
  have e1 : (fun t : ℝ => Complex.exp (Complex.I*(ω:ℂ)*t) * Complex.exp (-(1:ℂ)*t^2)) =
      fun t : ℝ => Complex.exp (-1 * (t:ℂ)^2 + Complex.I * ω * t + 0) := by
    funext t; rw [← Complex.exp_add]; congr 1; ring
  rw [e1, h]
  congr 1
  · congr 1; ring
  · congr 1; ring_nf; rw [Complex.I_sq]; ring

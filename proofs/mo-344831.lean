import OMAStatements.S_mo_344831
import Mathlib

open MeasureTheory
open OMA.S_mo_344831

/-!
Sharp trace inequality on [0, L] with constant 1 + coth(L/2).
With `t(x) = tanh(x - L/2)` one has `deriv (t u²) = sech² u² + 2 t u (deriv u)` and
`t² + sech² = 1`, so `(deriv u)² + u² = (deriv u - t u)² + deriv (t u²)`. Integrating gives
`bulk = defect + tanh(L/2) · ends`, hence `ends ≤ bulk / tanh(L/2)`. The extremal
`cosh(x - L/2)` has zero defect and positive ends, so the constant cannot be lowered.
-/

theorem OMA.solution : type_of% @OMA.S_mo_344831.main := by
  intro L hL
  have ht2 : ∀ y : ℝ, Real.tanh y ^ 2 + 1 / Real.cosh y ^ 2 = 1 := by
    intro y
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc := (Real.cosh_pos y).ne'
    have h1 := Real.cosh_sq_sub_sinh_sq y
    field_simp
    linarith
  have hT : ∀ x : ℝ, HasDerivAt (fun x => Real.tanh (x - L / 2))
      (1 / Real.cosh (x - L / 2) ^ 2) x := by
    intro x
    have hs := ((hasDerivAt_id' x).sub_const (L / 2)).sinh
    have hc := ((hasDerivAt_id' x).sub_const (L / 2)).cosh
    have hq := hs.div hc (Real.cosh_pos _).ne'
    have e : (fun x => Real.tanh (x - L / 2)) =
        fun x => Real.sinh (x - L / 2) / Real.cosh (x - L / 2) := by
      funext y
      exact Real.tanh_eq_sinh_div_cosh _
    rw [e]
    refine hq.congr_deriv ?_
    have h1 := Real.cosh_sq_sub_sinh_sq (x - L / 2)
    congr 1
    linear_combination h1
  have htc : Continuous fun x : ℝ => Real.tanh (x - L / 2) :=
    continuous_iff_continuousAt.2 fun x => (hT x).continuousAt
  have hsc : Continuous fun x : ℝ => 1 / Real.cosh (x - L / 2) ^ 2 :=
    continuous_const.div
      ((Real.continuous_cosh.comp (continuous_id.sub continuous_const)).pow 2)
      (fun x => (pow_pos (Real.cosh_pos _) 2).ne')
  have key : ∀ u : ℝ → ℝ, ContDiff ℝ 1 u → bulk L u = defect L u + alpha L * ends L u := by
    intro u hu
    have hdiff : Differentiable ℝ u := hu.differentiable one_ne_zero
    have hdc : Continuous (deriv u) := hu.continuous_deriv le_rfl
    have huc : Continuous u := hu.continuous
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => 1 / Real.cosh (x - L / 2) ^ 2 * u x ^ 2 +
        Real.tanh (x - L / 2) * (2 * u x * deriv u x) := ⟨_, rfl⟩
    have hF : ∀ x, HasDerivAt (fun x => Real.tanh (x - L / 2) * u x ^ 2) (g x) x := by
      intro x
      refine ((hT x).mul ((hdiff x).hasDerivAt.pow 2)).congr_deriv ?_
      rw [hg]
      norm_num
    have hgc : Continuous g := by
      rw [hg]
      exact (hsc.mul (huc.pow 2)).add (htc.mul ((continuous_const.mul huc).mul hdc))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (hgc.intervalIntegrable 0 L)
    have hpt : ∀ x, deriv u x ^ 2 + u x ^ 2 =
        (deriv u x - Real.tanh (x - L / 2) * u x) ^ 2 + g x := by
      intro x
      rw [hg]
      have h2 := ht2 (x - L / 2)
      linear_combination (-(u x) ^ 2) * h2
    have hdefc : Continuous fun x => (deriv u x - Real.tanh (x - L / 2) * u x) ^ 2 :=
      (hdc.sub (htc.mul huc)).pow 2
    unfold bulk defect alpha ends
    rw [intervalIntegral.integral_congr (fun x _ => hpt x),
      intervalIntegral.integral_add (hdefc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _),
      hFTC]
    rw [show L - L / 2 = L / 2 by ring, show (0 : ℝ) - L / 2 = -(L / 2) by ring, Real.tanh_neg]
    ring
  have hα : 0 < alpha L := by
    unfold alpha
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  constructor
  · intro u hu
    have hk := key u hu
    have hd : 0 ≤ defect L u := intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _)
    have h1 : alpha L * ends L u ≤ bulk L u := by linarith
    have h2 : ends L u ≤ (alpha L)⁻¹ * bulk L u := by
      rw [inv_mul_eq_div, le_div_iff₀ hα]
      linarith
    rw [add_mul, one_mul]
    linarith
  · intro K hK
    have hu : ContDiff ℝ 1 (extremal L) := by
      unfold extremal
      exact Real.contDiff_cosh.comp (contDiff_id.sub contDiff_const)
    have h := hK (extremal L) hu
    have hk := key _ hu
    have hder : ∀ x, deriv (extremal L) x = Real.sinh (x - L / 2) := by
      intro x
      have := ((hasDerivAt_id' x).sub_const (L / 2)).cosh
      unfold extremal
      rw [this.deriv, mul_one]
    have hd : defect L (extremal L) = 0 := by
      unfold defect
      have : ∀ x ∈ Set.uIcc (0 : ℝ) L,
          (deriv (extremal L) x - Real.tanh (x - L / 2) * extremal L x) ^ 2 = 0 := by
        intro x _
        rw [hder, Real.tanh_eq_sinh_div_cosh]
        unfold extremal
        have hc0 := (Real.cosh_pos (x - L / 2)).ne'
        field_simp
        ring
      rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
    have hends : 0 < ends L (extremal L) := by
      unfold ends extremal
      exact add_pos (pow_pos (Real.cosh_pos _) 2) (pow_pos (Real.cosh_pos _) 2)
    have hb : bulk L (extremal L) = alpha L * ends L (extremal L) := by rw [hk, hd, zero_add]
    rw [hb] at h
    have e : (1 + (alpha L)⁻¹) * (alpha L * ends L (extremal L)) =
        alpha L * ends L (extremal L) + ends L (extremal L) := by
      field_simp
    exact le_of_mul_le_mul_right (by rw [e]; linarith) (mul_pos hα hends)

import OMAStatements.S_mo_332584
import Mathlib

open OMA.S_mo_332584

/-!
The Jacobian density of `y ↦ y²` has no smooth extension across the critical point.
The determinant of `fderiv (y ↦ y²) x` is `2x`, so the candidate `h` equals `2|x|` for `x ≠ 0`.
Continuity forces `h 0 = 0`, and then the difference quotients of `h` at `0` are `2` from the
right and `-2` from the left, contradicting differentiability of the smooth `h`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_332584.main := by
  rintro ⟨h, hs, hh⟩
  have hdet : ∀ x : ℝ, (fderiv ℝ (fun y : ℝ => y ^ 2) x).toLinearMap.det = 2 * x := by
    intro x
    have hd : fderiv ℝ (fun y : ℝ => y ^ 2) x = (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
      rw [(hasDerivAt_pow 2 x).hasFDerivAt.fderiv]
      ext
      simp [mul_comm]
    rw [hd, ContinuousLinearMap.coe_smul, ContinuousLinearMap.coe_id, LinearMap.det_smul,
      LinearMap.det_id, Module.finrank_self]
    ring
  have hval : ∀ x : ℝ, x ≠ 0 → h x = 2 * |x| := by
    intro x hx
    have h1 := hh x (by rw [hdet]; exact mul_ne_zero two_ne_zero hx)
    rw [hdet, abs_mul, mul_one] at h1
    rw [h1]
    norm_num
  have hc : Continuous h := hs.continuous
  have h0 : h 0 = 0 := by
    have ht : Filter.Tendsto h (nhdsWithin 0 {0}ᶜ) (nhds (h 0)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Filter.Tendsto (fun x : ℝ => 2 * |x|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hcont2 : Continuous (fun x : ℝ => 2 * |x|) := by fun_prop
      have := (hcont2.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    have ht2 : Filter.Tendsto h (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      hlim.congr' (eventually_nhdsWithin_of_forall fun x hx => (hval x hx).symm)
    exact tendsto_nhds_unique ht ht2
  have hd : HasDerivAt h (deriv h 0) 0 :=
    ((hs.differentiable (by simp)) 0).hasDerivAt
  have hr := hd.tendsto_slope_zero_right
  have hl := hd.tendsto_slope_zero_left
  have hr2 : Filter.Tendsto (fun t : ℝ => t⁻¹ • (h (0 + t) - h 0)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 2) := by
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have ht' : 0 < t := ht
    show (2 : ℝ) = t⁻¹ • (h (0 + t) - h 0)
    rw [zero_add, hval t ht'.ne', h0, abs_of_pos ht', smul_eq_mul, sub_zero]
    field_simp
  have hl2 : Filter.Tendsto (fun t : ℝ => t⁻¹ • (h (0 + t) - h 0)) (nhdsWithin 0 (Set.Iio 0))
      (nhds (-2)) := by
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have ht' : t < 0 := ht
    show (-2 : ℝ) = t⁻¹ • (h (0 + t) - h 0)
    rw [zero_add, hval t ht'.ne, h0, abs_of_neg ht', smul_eq_mul, sub_zero]
    have htne : t ≠ 0 := ht'.ne
    field_simp
  have e1 := tendsto_nhds_unique hr hr2
  have e2 := tendsto_nhds_unique hl hl2
  linarith

import OMAStatements.S_mo_438284
import Mathlib

/-!
Let `s₀ = 1 - t`. For `0 < s ≤ s₀` every `u ∈ [-1, 1]` satisfies
`s² + 2stu + t² ≤ (s + t)² ≤ 1`, so `ballMean t s = 1`. For `s₀ ≤ s < 1 + t` the admissible
`u` form the interval `[-1, c(s)]` with `c(s) = (1 - s² - t²)/(2st) ∈ [-1, 1]`, so
`ballMean t s = (1 - s² - t² + 2st)/(4st)`, whose derivative at `s₀` is `-1/(2 s₀ t) < 0`.
If `ballMean t` were differentiable at `s₀`, its derivative would equal both one-sided derivatives,
`0` (from the left) and `-1/(2 s₀ t)` (from the right): a contradiction.
-/

namespace OMA.S_mo_438284.Aux

open OMA.S_mo_438284 MeasureTheory Set Filter Topology

/-- Below the critical center `s₀ = 1 - t` the whole sphere lies in the ball. -/
theorem ballMean_left (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (hst : s + t ≤ 1) :
    ballMean t s = 1 := by
  unfold ballMean
  have e : {u : ℝ | -1 ≤ u ∧ u ≤ 1 ∧ s ^ 2 + 2 * s * t * u + t ^ 2 ≤ 1} = Icc (-1) 1 := by
    ext u
    simp only [mem_setOf_eq, mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, ?_⟩
      have : 2 * s * t * u ≤ 2 * s * t := by
        have := mul_pos hs ht
        nlinarith
      nlinarith
  rw [e, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

/-- Just above the critical center the mean is `(1 - s² - t² + 2st)/(4st)`. -/
theorem ballMean_right (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (h1 : 1 ≤ s + t) (h2 : s - t ≤ 1)
    (h3 : -1 ≤ s - t) :
    ballMean t s = (1 - s ^ 2 - t ^ 2 + 2 * s * t) / (4 * s * t) := by
  unfold ballMean
  have hst : 0 < 2 * s * t := by positivity
  set c := (1 - s ^ 2 - t ^ 2) / (2 * s * t) with hc
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one hst]; nlinarith
  have hc2 : -1 ≤ c := by
    rw [hc, le_div_iff₀ hst]; nlinarith
  have e : {u : ℝ | -1 ≤ u ∧ u ≤ 1 ∧ s ^ 2 + 2 * s * t * u + t ^ 2 ≤ 1} = Icc (-1) c := by
    ext u
    simp only [mem_setOf_eq, mem_Icc]
    have key : u ≤ c ↔ s ^ 2 + 2 * s * t * u + t ^ 2 ≤ 1 := by
      rw [hc, le_div_iff₀ hst]; constructor <;> intro h <;> nlinarith
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, key.2 h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, le_trans h2 hc1, key.1 h2⟩
  rw [e, Real.volume_real_Icc_of_le hc2, hc]
  field_simp
  ring

end OMA.S_mo_438284.Aux

open OMA.S_mo_438284 OMA.S_mo_438284.Aux Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_438284.main := by
  intro t ht ht1 hdiff
  set s₀ := 1 - t with hs₀
  have hs₀pos : 0 < s₀ := by linarith
  have hD := hdiff.hasDerivAt
  -- left: the function is constant `1`
  have hleft : (fun s => ballMean t s) =ᶠ[𝓝[≤] s₀] fun _ => (1 : ℝ) := by
    filter_upwards [Ioc_mem_nhdsLE hs₀pos] with s hs
    exact ballMean_left t s ht hs.1 (by linarith [hs.2])
  have hD0 : deriv (ballMean t) s₀ = 0 := by
    have h1 := hD.hasDerivWithinAt (s := Iic s₀)
    have h2 : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) (deriv (ballMean t) s₀) (Iic s₀) s₀ :=
      h1.congr_of_eventuallyEq hleft.symm (ballMean_left t s₀ ht hs₀pos (by linarith)).symm
    exact (uniqueDiffWithinAt_Iic s₀).eq_deriv _ h2 (hasDerivWithinAt_const _ _ _)
  -- right: the explicit rational function
  let g : ℝ → ℝ := fun s => (1 - s ^ 2 - t ^ 2 + 2 * s * t) / (4 * s * t)
  have hright : (fun s => ballMean t s) =ᶠ[𝓝[≥] s₀] g := by
    filter_upwards [Ico_mem_nhdsGE (show s₀ < 1 + t by linarith)] with s hs
    exact ballMean_right t s ht (by linarith [hs.1]) (by linarith [hs.1]) (by linarith [hs.2])
      (by linarith [hs.1])
  have hg : HasDerivAt g (-1 / (2 * s₀ * t)) s₀ := by
    have hN : HasDerivAt (fun s : ℝ => 1 - s ^ 2 - t ^ 2 + 2 * s * t) (-2 * s₀ + 2 * t) s₀ :=
      ((((hasDerivAt_const s₀ (1 : ℝ)).sub (hasDerivAt_pow 2 s₀)).sub
        (hasDerivAt_const s₀ (t ^ 2))).add (((hasDerivAt_id' s₀).const_mul 2).mul_const t)).congr_deriv
        (by rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)
    have hDd : HasDerivAt (fun s : ℝ => 4 * s * t) (4 * t) s₀ :=
      (((hasDerivAt_id' s₀).const_mul 4).mul_const t).congr_deriv (by ring)
    have hne : 4 * s₀ * t ≠ 0 := by positivity
    exact (hN.div hDd hne).congr_deriv (by
      rw [div_eq_div_iff (by positivity) (by positivity), hs₀]; ring)
  have hDg : deriv (ballMean t) s₀ = -1 / (2 * s₀ * t) := by
    have h1 := hD.hasDerivWithinAt (s := Ici s₀)
    have hgs : g s₀ = ballMean t s₀ := by
      rw [ballMean_left t s₀ ht hs₀pos (by linarith)]
      show (1 - s₀ ^ 2 - t ^ 2 + 2 * s₀ * t) / (4 * s₀ * t) = 1
      rw [div_eq_one_iff_eq (by positivity), hs₀]; ring
    have h2 : HasDerivWithinAt g (deriv (ballMean t) s₀) (Ici s₀) s₀ :=
      h1.congr_of_eventuallyEq hright.symm hgs
    exact (uniqueDiffWithinAt_Ici s₀).eq_deriv _ h2 hg.hasDerivWithinAt
  rw [hD0] at hDg
  have : (0 : ℝ) < 2 * s₀ * t := by positivity
  have : -1 / (2 * s₀ * t) < 0 := div_neg_of_neg_of_pos (by norm_num) this
  linarith

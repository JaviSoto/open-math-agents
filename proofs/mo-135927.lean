import OMAStatements.S_mo_135927
import Mathlib

/-!
A disproof: a global minimizer need not exist. In dimension one take `P = [-2, 2]` and the
symmetric probability measure `μ = ¼ (δ₁ + δ₋₁ + δ_{√2} + δ_{-√2})`. Its real transform is
`(cos(2πt) + cos(2π√2 t)) / 2`.

* It never equals `-1`: both cosines would equal `-1`, forcing `t` and `√2 t` to be half-odd
  integers, so `√2` would be rational.
* Its infimum is `-1`: by density of `ℤ + ℤ√2` in `ℝ` (irrationality of `√2`), there are integers
  `m, n` with `√2 (m + 1/2)` within `δ` of `1/2 - n`; at `t = m + 1/2` the first cosine is `-1`
  and the second is at most `-1 + (2πδ)²/2`.

Hence for every `ξ` some `η` has a strictly smaller transform.
-/

namespace OMA.S_mo_135927.Aux

open OMA.S_mo_135927 MeasureTheory Real
open scoped ENNReal

abbrev E1 := Space 1

/-- The unit vector of `ℝ¹`. -/
noncomputable def e : E1 := EuclideanSpace.single 0 1

noncomputable def s : ℝ := Real.sqrt 2

/-- The symmetric four-point measure at `±1, ±√2`. -/
noncomputable def μ0 : Measure E1 :=
  (4 : ℝ≥0∞)⁻¹ • (Measure.dirac e + Measure.dirac (-e) + Measure.dirac (s • e) +
    Measure.dirac (-(s • e)))

instance : IsProbabilityMeasure μ0 := by
  constructor
  simp only [μ0, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem inner_e (η : E1) : inner ℝ η e = η 0 := by
  simp [e, EuclideanSpace.inner_single_right]

theorem integrable_cos (ν : Measure E1) [IsFiniteMeasure ν] (η : E1) :
    Integrable (fun x : E1 => Real.cos (2 * π * inner ℝ η x)) ν :=
  (integrable_const (1 : ℝ)).mono'
    (show Continuous (fun x : E1 => Real.cos (2 * π * inner ℝ η x)) by fun_prop).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using abs_cos_le_one _)

theorem transform_μ0 (η : E1) :
    transform μ0 η = (Real.cos (2 * π * η 0) + Real.cos (2 * π * (s * η 0))) / 2 := by
  unfold transform μ0
  rw [integral_smul_measure, integral_add_measure, integral_add_measure, integral_add_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  · simp only [inner_neg_right, inner_smul_right, inner_e, mul_neg, Real.cos_neg]
    rw [ENNReal.toReal_inv]
    norm_num
    ring_nf
  all_goals first
    | exact integrable_cos _ η
    | exact (integrable_cos _ η).add_measure (integrable_cos _ η)
    | exact ((integrable_cos _ η).add_measure (integrable_cos _ η)).add_measure
        (integrable_cos _ η)

theorem irr : Irrational s := irrational_sqrt_two

/-- The transform never reaches `-1`. -/
theorem transform_gt (η : E1) : -1 < transform μ0 η := by
  rw [transform_μ0]
  have h1 := neg_one_le_cos (2 * π * η 0)
  have h2 := neg_one_le_cos (2 * π * (s * η 0))
  by_contra hle
  push_neg at hle
  have c1 : Real.cos (2 * π * η 0) = -1 := by linarith
  have c2 : Real.cos (2 * π * (s * η 0)) = -1 := by linarith
  obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 c1
  obtain ⟨l, hl⟩ := Real.cos_eq_neg_one_iff.1 c2
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have ht : η 0 = (2 * k + 1) / 2 := by
    have : 2 * π * η 0 = 2 * π * ((2 * k + 1) / 2) := by rw [← hk]; ring
    exact mul_left_cancel₀ h2π this
  have hst : s * η 0 = (2 * l + 1) / 2 := by
    have : 2 * π * (s * η 0) = 2 * π * ((2 * l + 1) / 2) := by rw [← hl]; ring
    exact mul_left_cancel₀ h2π this
  rw [ht] at hst
  have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by
    intro h
    have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h
    omega
  apply irr
  refine ⟨((2 * l + 1 : ℤ) : ℚ) / ((2 * k + 1 : ℤ) : ℚ), ?_⟩
  push_cast
  field_simp
  linarith

/-- The transform comes arbitrarily close to `-1`. -/
theorem transform_approx (ε : ℝ) (hε : 0 < ε) : ∃ η : E1, transform μ0 η < -1 + ε := by
  set δ : ℝ := min ε 1 / (4 * π) with hδ
  have hδpos : 0 < δ := by positivity
  have hdense : Dense (AddSubgroup.closure ({s, 1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.2 (by simpa using irr)
  obtain ⟨y, hyc, hy⟩ := Metric.dense_iff.1 hdense (1 / 2 - s / 2) δ hδpos
  obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.1 hy
  simp only [zsmul_eq_mul, mul_one] at hmn
  -- `η 0 = m + 1/2`
  let η : E1 := ((m : ℝ) + 1 / 2) • e
  have hη : η 0 = m + 1 / 2 := by simp [η, e]
  refine ⟨η, ?_⟩
  rw [transform_μ0, hη]
  have c1 : Real.cos (2 * π * ((m : ℝ) + 1 / 2)) = -1 := by
    rw [Real.cos_eq_neg_one_iff]; exact ⟨m, by ring⟩
  -- `s (m + 1/2)` is within `δ` of `1/2 - n`
  set h := s * ((m : ℝ) + 1 / 2) - (1 / 2 - n) with hh
  have hhd : |h| < δ := by
    rw [Metric.mem_ball, Real.dist_eq] at hyc
    have : h = y - (1 / 2 - s / 2) := by rw [hh, ← hmn]; ring
    rw [this]; exact hyc
  have c2 : Real.cos (2 * π * (s * ((m : ℝ) + 1 / 2))) = - Real.cos (2 * π * h) := by
    have : 2 * π * (s * ((m : ℝ) + 1 / 2)) = 2 * π * h + π + ((-n : ℤ) : ℝ) * (2 * π) := by
      rw [hh]; push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
  rw [c1, c2]
  have hb := Real.one_sub_sq_div_two_le_cos (x := 2 * π * h)
  have hsq : (2 * π * h) ^ 2 ≤ (min ε 1 / 2) ^ 2 := by
    have : |2 * π * h| ≤ min ε 1 / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      calc 2 * π * |h| ≤ 2 * π * δ := by gcongr
        _ = min ε 1 / 2 := by rw [hδ]; field_simp; ring
    exact sq_le_sq' (by linarith [abs_le.1 this]) (abs_le.1 this).2
  have hm1 : min ε 1 ≤ 1 := min_le_right _ _
  have hme : min ε 1 ≤ ε := min_le_left _ _
  have hm0 : 0 < min ε 1 := lt_min hε one_pos
  nlinarith

theorem norm_s_e : ‖s • e‖ ≤ 2 := by
  rw [norm_smul, show ‖e‖ = 1 by simp [e], mul_one, Real.norm_eq_abs,
    show s = Real.sqrt 2 from rfl, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  exact this

theorem dirac_compl (x : E1) (hx : ‖x‖ ≤ 2) :
    Measure.dirac x (Metric.closedBall (0 : E1) 2)ᶜ = 0 := by
  rw [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet.compl,
    Set.indicator_of_notMem]
  simpa [Metric.mem_closedBall, dist_zero_right] using hx

theorem support : μ0 (Metric.closedBall (0 : E1) 2)ᶜ = 0 := by
  have he : ‖e‖ ≤ 2 := by norm_num [e]
  simp only [μ0, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
  rw [dirac_compl e he, dirac_compl (-e) (by rwa [norm_neg]), dirac_compl _ norm_s_e,
    dirac_compl _ (by rw [norm_neg]; exact norm_s_e)]
  simp

theorem reflect : Measure.map (fun x : E1 => -x) μ0 = μ0 := by
  have hm : Measurable (fun x : E1 => -x) := measurable_neg
  simp only [μ0, Measure.map_smul, Measure.map_add _ _ hm, Measure.map_dirac' hm, neg_neg]
  congr 1
  ac_rfl

end OMA.S_mo_135927.Aux

open OMA.S_mo_135927 OMA.S_mo_135927.Aux MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135927.main) := by
  intro hmain
  obtain ⟨ξ, hξ⟩ := hmain 1 (Metric.closedBall 0 2) (isCompact_closedBall 0 2)
    (convex_closedBall 0 2)
    (by rw [interior_closedBall _ (by norm_num)]; exact ⟨0, Metric.mem_ball_self (by norm_num)⟩)
    (fun x => by simp [Metric.mem_closedBall, dist_zero_right, norm_neg]) μ0 support reflect
  have h1 := transform_gt ξ
  obtain ⟨η, hη⟩ := transform_approx (transform μ0 ξ + 1) (by linarith)
  have h2 := hξ η
  linarith

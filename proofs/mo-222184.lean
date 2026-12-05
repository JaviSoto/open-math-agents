import OMAStatements.S_mo_222184
import Mathlib

/-!
The cosine kernel has rank two: `cos(u - v) = C u C v + S u S v` with `C = cos(· - m)` and
`S = sin(· - m)`, centred at the midpoint `m`. Shifting to `[-h, h]` with `h = (b-a)/2` gives
`∫ C² = p`, `∫ S² = q` and `∫ S C = 0` (`integral_cos_sq`, `integral_sin_sq`,
`integral_sin_mul_cos₁`). So `C` and `S` are eigenfunctions, and `T g` is determined by
`(∫ C g, ∫ S g)`; evaluating at `m` and `m + π/2` gives the kernel characterization. A continuous
eigenfunction with `l ≠ 0` is `(α/l) C + (β/l) S`, which forces `α = (α/l) p` and `β = (β/l) q`.
Hence `l = p` or `l = q`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_222184.main := by
  intro a b hab m C S p q T
  set h := (b - a) / 2 with hh
  have hhpos : 0 < h := by rw [hh]; linarith
  have hba : b - a = 2 * h := by rw [hh]; ring
  have hm1 : a - m = -h := by simp only [m]; rw [hh]; ring
  have hm2 : b - m = h := by simp only [m]; rw [hh]; ring
  have shift : ∀ F : ℝ → ℝ, ∫ v in a..b, F (v - m) = ∫ x in -h..h, F x := by
    intro F
    have := intervalIntegral.integral_comp_sub_right (a := a) (b := b) F m
    rw [this, hm1, hm2]
  have ICC : ∫ v in a..b, C v * C v = p := by
    have e := shift (fun x => Real.cos x ^ 2)
    simp only [C, ← sq]
    rw [e, integral_cos_sq]
    simp only [p, Real.cos_neg, Real.sin_neg]
    rw [hba, Real.sin_two_mul]; ring
  have ISS : ∫ v in a..b, S v * S v = q := by
    have e := shift (fun x => Real.sin x ^ 2)
    simp only [S, ← sq]
    rw [e, integral_sin_sq]
    simp only [q, Real.cos_neg, Real.sin_neg]
    rw [hba, Real.sin_two_mul]; ring
  have ISC : ∫ v in a..b, S v * C v = 0 := by
    have e := shift (fun x => Real.sin x * Real.cos x)
    simp only [S, C]
    rw [e, integral_sin_mul_cos₁]
    simp [Real.sin_neg]
  have ICS : ∫ v in a..b, C v * S v = 0 := by
    simp_rw [mul_comm (C _) (S _)]; exact ISC
  have hCc : Continuous C := by simp only [C]; fun_prop
  have hSc : Continuous S := by simp only [S]; fun_prop
  have hT : ∀ g : ℝ → ℝ, Continuous g → ∀ u,
      T g u = C u * (∫ v in a..b, C v * g v) + S u * (∫ v in a..b, S v * g v) := by
    intro g hg u
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
    · simp only [T]
      congr 1; ext v
      simp only [C, S]
      rw [show u - v = (u - m) - (v - m) by ring, Real.cos_sub]; ring
    · exact (by fun_prop : Continuous fun v => C u * (C v * g v)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun v => S u * (S v * g v)).intervalIntegrable _ _
  have hTC : ∀ u, T C u = p * C u := by
    intro u; rw [hT C hCc, ICC, ISC]; ring
  have hTS : ∀ u, T S u = q * S u := by
    intro u; rw [hT S hSc, ICS, ISS]; ring
  have hCm : C m = 1 := by simp [C]
  have hSm : S m = 0 := by simp [S]
  have hCm' : C (m + Real.pi / 2) = 0 := by simp [C]
  have hSm' : S (m + Real.pi / 2) = 1 := by simp [S]
  have hp : 0 < p := by
    simp only [p]
    rcases le_or_gt (b - a) 1 with h1 | h1
    · have : 0 < Real.sin (b - a) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
      linarith
    · linarith [Real.neg_one_le_sin (b - a)]
  have hq : 0 < q := by
    simp only [q]; linarith [Real.sin_lt (show 0 < b - a by linarith)]
  refine ⟨hp, hq, hTC, hTS, hT, fun g hg => ⟨fun hz => ?_, fun ⟨h1, h2⟩ u => ?_⟩, fun l hl => ⟨?_, ?_⟩⟩
  · have e1 := hz m
    have e2 := hz (m + Real.pi / 2)
    rw [hT g hg, hCm, hSm] at e1
    rw [hT g hg, hCm', hSm'] at e2
    constructor <;> linarith
  · rw [hT g hg, h1, h2]; ring
  · rintro ⟨g, hg, hg0, hgl⟩
    set α := ∫ v in a..b, C v * g v with hα
    set β := ∫ v in a..b, S v * g v with hβ
    have hgfun : ∀ u, g u = (α / l) * C u + (β / l) * S u := by
      intro u
      have := hgl u
      rw [hT g hg] at this
      field_simp
      linarith
    have hint : ∀ F : ℝ → ℝ, Continuous F →
        ∫ v in a..b, F v * g v = (α / l) * (∫ v in a..b, F v * C v) + (β / l) * (∫ v in a..b, F v * S v) := by
      intro F hF
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add]
      · congr 1; ext v; rw [hgfun v]; ring
      · exact (by fun_prop : Continuous fun v => α / l * (F v * C v)).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun v => β / l * (F v * S v)).intervalIntegrable _ _
    have eα : α = (α / l) * p := by
      have := hint C hCc; rw [ICC, ICS] at this; rw [hα]; linarith
    have eβ : β = (β / l) * q := by
      have := hint S hSc; rw [ISC, ISS] at this; rw [hβ]; linarith
    by_cases hα0 : α = 0
    · by_cases hβ0 : β = 0
      · exfalso; apply hg0; funext u; rw [hgfun u, hα0, hβ0]; simp
      · right
        have : β * l = β * q := by
          calc β * l = (β / l * q) * l := by rw [← eβ]
            _ = β * q := by field_simp
        exact mul_left_cancel₀ hβ0 this
    · left
      have : α * l = α * p := by
        calc α * l = (α / l * p) * l := by rw [← eα]
          _ = α * p := by field_simp
      exact mul_left_cancel₀ hα0 this
  · rintro (rfl | rfl)
    · refine ⟨C, hCc, fun h0 => ?_, hTC⟩
      have := congrFun h0 m; rw [hCm] at this; simp at this
    · refine ⟨S, hSc, fun h0 => ?_, hTS⟩
      have := congrFun h0 (m + Real.pi / 2); rw [hSm'] at this; simp at this

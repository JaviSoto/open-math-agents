import OMAStatements.S_mo_242404
import Mathlib

/-!
Write `D = |det B|`. For any unimodular `U`, the integer matrix `U⁻¹ B` has determinant `±D`, and
integral column operations (a Bézout step clearing the lower-left entry, then a shear reducing the
upper-right entry) give a unimodular `W` with `U⁻¹ B W = [[h₁, h₁₂], [0, g]]`, `|h₁ g| = D` and
`|h₁₂| < |h₁|`. Then `B W = U H`, and for each root `zᵢ`, with `α = U₀₀ - zᵢU₁₀`,
`β = U₀₁ - zᵢU₁₁`, the two entries of the factor of `U H` are `h₁α` and `h₁₂α + gβ`, both of
modulus at most `D · max(|α|, |β|)` (as `|h₁| ≤ D` and `|h₁₂| + |g| ≤ |h₁| + |g| - 1 ≤ D`).
Hence `reduced B ≤ measure(B W) ≤ Dᵈ · measure(U)` for every unimodular `U`, and taking the infimum
over `U` gives `reduced B ≤ Dᵈ · reduced 1`.
-/

namespace OMA.S_mo_242404.Aux

open OMA.S_mo_242404 Matrix

/-- An integer matrix of determinant one, as a unit. -/
def toUnit (W : Mat) (h : W.det = 1) : Unimod :=
  ⟨W, W.adjugate, by rw [Matrix.mul_adjugate, h, one_smul],
    by rw [Matrix.adjugate_mul, h, one_smul]⟩

theorem det_unit (U : Unimod) : |(U : Mat).det| = 1 := by
  have h : IsUnit (U : Mat).det := by
    have := (Matrix.isUnit_iff_isUnit_det (U : Mat)).1 U.isUnit
    exact this
  rcases Int.isUnit_iff.1 h with h | h <;> simp [h]

/-- Column operations bring a nonsingular integer matrix to upper triangular form with a reduced
off-diagonal entry. -/
theorem triangularize (M : Mat) (hM : M.det ≠ 0) :
    ∃ W : Unimod, ∃ h1 h12 g : ℤ, M * (W : Mat) = !![h1, h12; 0, g] ∧ |h12| < |h1| := by
  have hbez : ((Int.gcd (M 1 0) (M 1 1) : ℕ) : ℤ) =
      M 1 0 * Int.gcdA (M 1 0) (M 1 1) + M 1 1 * Int.gcdB (M 1 0) (M 1 1) :=
    Int.gcd_eq_gcd_ab _ _
  obtain ⟨p', hp'⟩ := Int.gcd_dvd_left (M 1 0) (M 1 1)
  obtain ⟨q', hq'⟩ := Int.gcd_dvd_right (M 1 0) (M 1 1)
  have hG : ((Int.gcd (M 1 0) (M 1 1) : ℕ) : ℤ) ≠ 0 := by
    intro h
    have h' := Int.gcd_eq_zero_iff.1 (by exact_mod_cast h)
    apply hM
    rw [Matrix.det_fin_two, h'.1, h'.2]; ring
  set G : ℤ := ((Int.gcd (M 1 0) (M 1 1) : ℕ) : ℤ) with hGdef
  set x := Int.gcdA (M 1 0) (M 1 1)
  set y := Int.gcdB (M 1 0) (M 1 1)
  let W1 : Mat := !![q', x; -p', y]
  have hW1 : W1.det = 1 := by
    rw [Matrix.det_fin_two_of]
    have h2 : G * (q' * y + p' * x) = G * 1 := by
      linear_combination (-y) * hq' + (-x) * hp' - hbez
    have := mul_left_cancel₀ hG h2
    linarith
  have hMW1 : M * W1 = !![M 0 0 * q' - M 0 1 * p', M 0 0 * x + M 0 1 * y; 0, G] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W1, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | ring1
      | linear_combination q' * hp' - p' * hq'
      | linear_combination (-1 : ℤ) * hbez
  have hdet1 : (M * W1).det = M.det := by rw [Matrix.det_mul, hW1, mul_one]
  have hh1 : M 0 0 * q' - M 0 1 * p' ≠ 0 := by
    intro h
    apply hM
    rw [← hdet1, hMW1, Matrix.det_fin_two_of, h]; ring
  let h1 := M 0 0 * q' - M 0 1 * p'
  let h12' := M 0 0 * x + M 0 1 * y
  let W2 : Mat := !![1, -(h12' / h1); 0, 1]
  have hW2 : W2.det = 1 := by rw [Matrix.det_fin_two_of]; ring
  refine ⟨toUnit (W1 * W2) (by rw [Matrix.det_mul, hW1, hW2, mul_one]), h1, h12' % h1, G, ?_, ?_⟩
  · show M * (W1 * W2) = _
    rw [← Matrix.mul_assoc, hMW1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W2, h1, h12', Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | (rw [Int.emod_def]; ring1)
  · rw [abs_of_nonneg (Int.emod_nonneg _ hh1)]
    have := Int.emod_lt h12' hh1
    rwa [Int.natCast_natAbs] at this

theorem factor_le (h1 h12 g : ℤ) (hg : g ≠ 0) (h12lt : |h12| < |h1|) (α β : ℂ) :
    max ‖(h1 : ℂ) * α‖ ‖(h12 : ℂ) * α + (g : ℂ) * β‖ ≤
      ((|h1 * g| : ℤ) : ℝ) * max ‖α‖ ‖β‖ := by
  have e2 : (1 : ℤ) ≤ |g| := Int.one_le_abs hg
  have e1 : |h12| + 1 ≤ |h1| := Int.add_one_le_iff.2 h12lt
  have hD1 : |h1| ≤ |h1 * g| := by
    rw [abs_mul]; nlinarith [abs_nonneg h1]
  have hD2 : |h12| + |g| ≤ |h1 * g| := by
    rw [abs_mul]
    have := mul_nonneg (show (0 : ℤ) ≤ |h1| - 1 by linarith [abs_nonneg h12])
      (show (0 : ℤ) ≤ |g| - 1 by linarith)
    nlinarith
  have hD1' : (|(h1 : ℝ)|) ≤ ((|h1 * g| : ℤ) : ℝ) := by exact_mod_cast hD1
  have hD2' : |(h12 : ℝ)| + |(g : ℝ)| ≤ ((|h1 * g| : ℤ) : ℝ) := by exact_mod_cast hD2
  set m := max ‖α‖ ‖β‖
  have hα : ‖α‖ ≤ m := le_max_left _ _
  have hβ : ‖β‖ ≤ m := le_max_right _ _
  have hm : 0 ≤ m := le_trans (norm_nonneg _) hα
  apply max_le
  · rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul hD1' hα (norm_nonneg _) (le_trans (abs_nonneg _) hD1')
  · calc ‖(h12 : ℂ) * α + (g : ℂ) * β‖ ≤ ‖(h12 : ℂ) * α‖ + ‖(g : ℂ) * β‖ := norm_add_le _ _
      _ = |(h12 : ℝ)| * ‖α‖ + |(g : ℝ)| * ‖β‖ := by
          rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
      _ ≤ |(h12 : ℝ)| * m + |(g : ℝ)| * m := by gcongr
      _ = (|(h12 : ℝ)| + |(g : ℝ)|) * m := by ring
      _ ≤ ((|h1 * g| : ℤ) : ℝ) * m := mul_le_mul_of_nonneg_right hD2' hm

theorem measure_le {d : ℕ} (a : ℂ) (z : Fin d → ℂ) (U : Mat) (h1 h12 g : ℤ)
    (hg : g ≠ 0) (h12lt : |h12| < |h1|) :
    measure a z (U * !![h1, h12; 0, g]) ≤ ((|h1 * g| : ℤ) : ℝ) ^ d * measure a z U := by
  unfold measure
  have hprod : (∏ i, max ‖(((U * !![h1, h12; 0, g]) 0 0 : ℤ) : ℂ) -
        z i * (((U * !![h1, h12; 0, g]) 1 0 : ℤ) : ℂ)‖
        ‖(((U * !![h1, h12; 0, g]) 0 1 : ℤ) : ℂ) - z i * (((U * !![h1, h12; 0, g]) 1 1 : ℤ) : ℂ)‖)
      ≤ ∏ i, (((|h1 * g| : ℤ) : ℝ) * max ‖(U 0 0 : ℂ) - z i * (U 1 0 : ℂ)‖
        ‖(U 0 1 : ℂ) - z i * (U 1 1 : ℂ)‖) := by
    apply Finset.prod_le_prod
    · intro i _; exact le_max_of_le_left (norm_nonneg _)
    · intro i _
      have e1 : (((U * !![h1, h12; 0, g]) 0 0 : ℤ) : ℂ) - z i * (((U * !![h1, h12; 0, g]) 1 0 : ℤ) : ℂ)
          = (h1 : ℂ) * ((U 0 0 : ℂ) - z i * (U 1 0 : ℂ)) := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      have e2 : (((U * !![h1, h12; 0, g]) 0 1 : ℤ) : ℂ) - z i * (((U * !![h1, h12; 0, g]) 1 1 : ℤ) : ℂ)
          = (h12 : ℂ) * ((U 0 0 : ℂ) - z i * (U 1 0 : ℂ)) +
            (g : ℂ) * ((U 0 1 : ℂ) - z i * (U 1 1 : ℂ)) := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [e1, e2]
      exact factor_le h1 h12 g hg h12lt _ _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  calc _ ≤ ‖a‖ * (((|h1 * g| : ℤ) : ℝ) ^ d * ∏ i, max ‖(U 0 0 : ℂ) - z i * (U 1 0 : ℂ)‖
        ‖(U 0 1 : ℂ) - z i * (U 1 1 : ℂ)‖) := mul_le_mul_of_nonneg_left hprod (norm_nonneg a)
    _ = _ := by ring

theorem measure_nonneg {d : ℕ} (a : ℂ) (z : Fin d → ℂ) (C : Mat) : 0 ≤ measure a z C := by
  unfold measure
  exact mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg (fun i _ => le_max_of_le_left (norm_nonneg _)))

end OMA.S_mo_242404.Aux

open OMA.S_mo_242404 OMA.S_mo_242404.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_242404.main := by
  intro d _ a _ z _ B hB
  have hBdet : B.det ≠ 0 := by intro h; rw [h] at hB; simp at hB
  have hbdd : BddBelow (Set.range fun V : Unimod => measure a z (B * (V : Mat))) :=
    ⟨0, by rintro _ ⟨V, rfl⟩; exact measure_nonneg a z _⟩
  have hD : (0 : ℝ) ≤ ((|B.det| : ℤ) : ℝ) ^ d := by positivity
  unfold reduced
  rw [Real.mul_iInf_of_nonneg hD]
  apply le_ciInf
  intro U
  -- triangularize `U⁻¹ B`
  set M : Mat := ((U⁻¹ : Unimod) : Mat) * B with hMdef
  have hMdet : M.det ≠ 0 := by
    rw [hMdef, Matrix.det_mul]
    have := det_unit U⁻¹
    intro h
    rcases mul_eq_zero.1 h with h | h
    · rw [h] at this; simp at this
    · exact hBdet h
  obtain ⟨W, h1, h12, g, hW, hlt⟩ := triangularize M hMdet
  have hBW : B * (W : Mat) = (U : Mat) * !![h1, h12; 0, g] := by
    rw [← hW, hMdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_mul]
  have hg : g ≠ 0 := by
    intro hg0
    have := congrArg Matrix.det hW
    rw [Matrix.det_mul, Matrix.det_fin_two_of, hg0] at this
    simp only [mul_zero, sub_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · exact hMdet h
    · have hw := det_unit W; rw [h] at hw; simp at hw
  have hdetH : |h1 * g| = |B.det| := by
    have := congrArg Matrix.det hBW
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fin_two_of] at this
    have e := congrArg abs this
    rw [abs_mul, abs_mul, det_unit W, det_unit U] at e
    simp only [mul_one, one_mul, mul_zero, sub_zero] at e
    exact e.symm
  calc ⨅ V : Unimod, measure a z (B * (V : Mat)) ≤ measure a z (B * (W : Mat)) := ciInf_le hbdd W
    _ = measure a z ((U : Mat) * !![h1, h12; 0, g]) := by rw [hBW]
    _ ≤ ((|h1 * g| : ℤ) : ℝ) ^ d * measure a z (U : Mat) := by
        exact measure_le a z (U : Mat) h1 h12 g hg hlt
    _ = ((|B.det| : ℤ) : ℝ) ^ d * measure a z (1 * (U : Mat)) := by rw [hdetH, Matrix.one_mul]

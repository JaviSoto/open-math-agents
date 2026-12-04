import OMAStatements.S_mo_273830
import Mathlib

open Polynomial
open OMA.S_mo_273830

/-!
Gaussian integral of a polynomial as a finite derivative series.
By linearity it suffices to treat monomials `x^i`. Odd moments vanish (reflection `x ↦ -x`).
For `i = 2m`, `∫ x^(2m) e^(-a x²/2) = 2 ∫₀^∞ ...` equals `(a/2)^(-(m+1/2)) Γ(m + 1/2)`
(`integral_rpow_mul_exp_neg_mul_rpow`, `Real.Gamma_nat_add_half`), which matches
`√(2π/a) (1/(2a))^m (2m)!/m!` via `(2m)! = 2^m m! (2m-1)‼`. On the right side
`(D^(2k) x^i)(0) = i!` exactly when `i = 2k`, so only `k = i/2` contributes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_273830.main := by
  intro a ha f
  set b : ℝ := a / 2 with hb
  have hb0 : 0 < b := by positivity
  have hg : ∀ x : ℝ, Real.exp (-(1 / 2) * a * x ^ 2) = Real.exp (-b * x ^ 2) := by
    intro x
    congr 1
    rw [hb]
    ring
  simp_rw [hg]
  have hint : ∀ i : ℕ, MeasureTheory.Integrable (fun x : ℝ => x ^ i * Real.exp (-b * x ^ 2)) := by
    intro i
    have h := integrable_rpow_mul_exp_neg_mul_sq hb0 (s := (i : ℝ))
      (by have := Nat.cast_nonneg (α := ℝ) i; linarith)
    simpa [Real.rpow_natCast] using h
  have hodd : ∀ i : ℕ, Odd i → ∫ x : ℝ, x ^ i * Real.exp (-b * x ^ 2) = 0 := by
    intro i hi
    have h := MeasureTheory.integral_neg_eq_self
      (fun x : ℝ => x ^ i * Real.exp (-b * x ^ 2)) MeasureTheory.volume
    simp only [Odd.neg_pow hi, neg_sq, neg_mul, MeasureTheory.integral_neg] at h
    simp only [neg_mul]
    linarith
  have hfacN : ∀ m : ℕ, (2 * m).factorial = 2 ^ m * m.factorial * (2 * m - 1).doubleFactorial := by
    intro m
    cases m with
    | zero => simp
    | succ k =>
      have e1 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      have e2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [e2, e1, Nat.factorial_eq_mul_doubleFactorial, ← e1, Nat.doubleFactorial_two_mul]
  have heven : ∀ m : ℕ, ∫ x : ℝ, x ^ (2 * m) * Real.exp (-b * x ^ 2) =
      Real.sqrt (2 * Real.pi / a) *
        ((1 / (2 * a)) ^ m / (m.factorial : ℝ) * ((2 * m).factorial : ℝ)) := by
    intro m
    have h1 : (fun x : ℝ => x ^ (2 * m) * Real.exp (-b * x ^ 2)) =
        fun x => (fun y : ℝ => y ^ (2 * m) * Real.exp (-b * y ^ 2)) |x| := by
      funext x
      show x ^ (2 * m) * _ = |x| ^ (2 * m) * _
      rw [pow_mul, pow_mul, sq_abs]
    rw [h1, integral_comp_abs (f := fun y : ℝ => y ^ (2 * m) * Real.exp (-b * y ^ 2))]
    have h2 : ∫ y in Set.Ioi (0 : ℝ), y ^ (2 * m) * Real.exp (-b * y ^ 2) =
        ∫ y in Set.Ioi (0 : ℝ), y ^ (((2 * m : ℕ)) : ℝ) * Real.exp (-b * y ^ (2 : ℝ)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
      rw [Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h2, integral_rpow_mul_exp_neg_mul_rpow (by norm_num)
      (by have := Nat.cast_nonneg (α := ℝ) (2 * m); linarith) hb0]
    have hG : ((((2 * m : ℕ) : ℝ) + 1) / 2) = (m : ℝ) + 1 / 2 := by push_cast; ring
    have hE : -(((2 * m : ℕ) : ℝ) + 1) / 2 = -(m : ℝ) + -(1 / 2) := by push_cast; ring
    rw [hG, Real.Gamma_nat_add_half, hE, Real.rpow_add hb0, Real.rpow_neg hb0.le,
      Real.rpow_natCast, Real.rpow_neg hb0.le, ← Real.sqrt_eq_rpow, hfacN m]
    have hsq : Real.sqrt (2 * Real.pi / a) = Real.sqrt Real.pi / Real.sqrt b := by
      rw [← Real.sqrt_div Real.pi_pos.le, hb]
      congr 1
      field_simp
    rw [hsq]
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
    have hpm : (0 : ℝ) < 2 ^ m := by positivity
    have hmf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    rw [hb]
    push_cast
    field_simp
    ring_nf
    simp [← mul_pow, ha.ne']
  have hcoef : ∀ i k : ℕ, (derivative^[2 * k] (X ^ i : ℝ[X])).eval 0 =
      if i = 2 * k then (i.factorial : ℝ) else 0 := by
    intro i k
    rw [iterate_derivative_X_pow_eq_smul, eval_smul, eval_pow, eval_X, smul_eq_mul]
    split_ifs with h
    · subst h
      simp [Nat.descFactorial_self]
    · rcases lt_or_gt_of_ne h with h' | h'
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h']
      · simp [zero_pow (by omega : i - 2 * k ≠ 0)]
  have hmono : ∀ d i : ℕ, i ≤ d → ∫ x : ℝ, x ^ i * Real.exp (-b * x ^ 2) =
      Real.sqrt (2 * Real.pi / a) * ∑ k ∈ Finset.range (d + 1),
        (1 / (2 * a)) ^ k / (k.factorial : ℝ) * (derivative^[2 * k] (X ^ i : ℝ[X])).eval 0 := by
    intro d i hi
    simp only [hcoef]
    rcases Nat.even_or_odd i with ⟨m, rfl⟩ | hodd'
    · rw [Finset.sum_eq_single m]
      · rw [if_pos (by ring), show m + m = 2 * m by ring, heven m]
      · intro k _ hk
        rw [if_neg (by omega)]
        simp
      · intro hm
        exact absurd (Finset.mem_range.mpr (by omega)) hm
    · rw [hodd i hodd', Finset.sum_eq_zero, mul_zero]
      intro k _
      rw [if_neg]
      · simp
      · intro h
        exact (Nat.not_even_iff_odd.mpr hodd') ⟨k, by omega⟩
  have hder : ∀ k : ℕ, (derivative^[2 * k] f).eval 0 = ∑ i ∈ Finset.range (f.natDegree + 1),
      f.coeff i * (derivative^[2 * k] (X ^ i : ℝ[X])).eval 0 := by
    intro k
    conv_lhs => rw [as_sum_range_C_mul_X_pow f]
    rw [iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C]
  calc ∫ x : ℝ, f.eval x * Real.exp (-b * x ^ 2)
      = ∫ x : ℝ, ∑ i ∈ Finset.range (f.natDegree + 1),
          f.coeff i * (x ^ i * Real.exp (-b * x ^ 2)) := by
        congr 1
        funext x
        rw [eval_eq_sum_range, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i ∈ Finset.range (f.natDegree + 1),
          f.coeff i * ∫ x : ℝ, x ^ i * Real.exp (-b * x ^ 2) := by
        rw [MeasureTheory.integral_finsetSum _ (fun i _ => (hint i).const_mul _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MeasureTheory.integral_const_mul]
    _ = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i *
          (Real.sqrt (2 * Real.pi / a) * ∑ k ∈ Finset.range (f.natDegree + 1),
            (1 / (2 * a)) ^ k / (k.factorial : ℝ) *
              (derivative^[2 * k] (X ^ i : ℝ[X])).eval 0) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hmono f.natDegree i (by simpa [Nat.lt_succ_iff] using hi)]
    _ = Real.sqrt (2 * Real.pi / a) * ∑ k ∈ Finset.range (f.natDegree + 1),
          (1 / (2 * a)) ^ k / (k.factorial : ℝ) * (derivative^[2 * k] f).eval 0 := by
        simp only [hder, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

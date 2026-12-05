import OMAStatements.S_mo_134011
import Mathlib

open Set Real Polynomial
open OMA.S_mo_134011

/-!
* Along a characteristic `t ↦ (t, y t)`, `g t = L (t, y t)` has derivative `DL (1, h)`
  (chain rule). The transport equation `g' = g·v` holds on `(a, b)` iff
  `g t = g a · exp(∫ₐᵗ v)` on `[a, b]`. For `⇒`, `g · exp(-∫v)` has zero derivative,
  so it is constant by the mean value theorem. For `⇐`, differentiate the formula.
* Comparing coefficients of `y^k` gives the linear test (`coeff_mul`, `coeff_derivative`).
* If `deg_y H = m ≥ 2` and `deg_y P = n`, the `y^(n+m-1)` coefficient gives
  `(n - m)·H_m·P_n = 0`. The `x`-derivative term has degree `≤ n`, too small to contribute.
  So `n = m`; the case `n = 0` contradicts directly.
* `P = H = y^(N+1)` (constant coefficients) solves the equation, so the degree is unbounded.
-/

theorem OMA.solution : type_of% @OMA.S_mo_134011.main := by
  have hdx : ∀ (P : Bivar) (k : ℕ), (dx P).coeff k = (P.coeff k).derivative := fun P k => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h L hh hL y hy a b hab hyd
    have hLd : Differentiable ℝ L := hL.differentiable (by simp)
    have hcurve : ∀ t ∈ Ioo a b, HasDerivAt (fun s => ((s, y s) : ℝ × ℝ)) ((1 : ℝ), h (t, y t)) t :=
      fun t ht => (hasDerivAt_id t).prodMk (hyd t ht)
    have hg : ∀ t ∈ Ioo a b, HasDerivAt (fun s => L (s, y s))
        (fderiv ℝ L (t, y t) (1, h (t, y t))) t := fun t ht =>
      (hLd (t, y t)).hasFDerivAt.comp_hasDerivAt t (hcurve t ht)
    have hcurvec : Continuous (fun s => ((s, y s) : ℝ × ℝ)) := continuous_id.prodMk hy
    have hv : Continuous (fun s => vertical h (s, y s)) := by
      unfold vertical
      exact ((hh.continuous_fderiv (by simp)).comp hcurvec).clm_apply continuous_const
    set E : ℝ → ℝ := fun t => ∫ s in a..t, vertical h (s, y s) with hE
    have hEd : ∀ t, HasDerivAt E (vertical h (t, y t)) t := fun t =>
      (hv.integral_hasStrictDerivAt a t).hasDerivAt
    have hgc : Continuous (fun s => L (s, y s)) := hL.continuous.comp hcurvec
    have hEc : Continuous E := continuous_iff_continuousAt.mpr fun t => (hEd t).continuousAt
    have hEa : E a = 0 := by simp [hE]
    constructor
    · intro hode t ht
      let φ : ℝ → ℝ := fun s => L (s, y s) * exp (-E s)
      have hφd : ∀ s ∈ Ioo a b, HasDerivAt φ 0 s := by
        intro s hs
        have h1 := (hg s hs).mul ((hEd s).neg.exp)
        exact h1.congr_deriv (by rw [hode s hs]; ring)
      have hφc : Continuous φ := hgc.mul (hEc.neg.rexp)
      rcases eq_or_lt_of_le ht.1 with hta | hta
      · subst hta; simp
      · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope φ (fun _ => (0 : ℝ)) hta
          hφc.continuousOn (fun s hs => hφd s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
        have hsl : φ t = φ a := by
          have hne : t - a ≠ 0 := (sub_pos.mpr hta).ne'
          have := hcd.symm
          rw [div_eq_zero_iff] at this
          rcases this with h0 | h0
          · linarith
          · exact absurd h0 hne
        simp only [φ, hEa, neg_zero, exp_zero, mul_one] at hsl
        rw [← hsl, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    · intro hform t ht
      have hG : HasDerivAt (fun s => L (a, y a) * exp (E s))
          (L (a, y a) * (exp (E t) * vertical h (t, y t))) t :=
        ((hEd t).exp).const_mul _
      have hev : (fun s => L (s, y s)) =ᶠ[nhds t] (fun s => L (a, y a) * exp (E s)) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact hform s ⟨hs.1.le, hs.2.le⟩
      have h2 := hG.congr_of_eventuallyEq hev
      rw [(hg t ht).unique h2, hform t ⟨ht.1.le, ht.2.le⟩]
      ring
  · intro H P
    rw [Polynomial.ext_iff]
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_derivative, hdx]
  · intro H P hH hP heq
    obtain ⟨M, hM⟩ : ∃ M, H.natDegree = M + 2 := ⟨H.natDegree - 2, by omega⟩
    have hHl : H.coeff (M + 2) ≠ 0 := by
      rw [← hM]; exact Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hM)
    have hPl : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have hH' : (Polynomial.derivative H).natDegree ≤ M + 1 :=
      (Polynomial.natDegree_derivative_le H).trans (by omega)
    have hH'c : (Polynomial.derivative H).coeff (M + 1) = H.coeff (M + 2) * ((M : Polynomial ℝ) + 1 + 1) := by
      rw [Polynomial.coeff_derivative]; push_cast; ring
    have hco := congrArg (fun Q : Bivar => Q.coeff (P.natDegree + (M + 1))) heq
    simp only [Polynomial.coeff_add, hdx] at hco
    have hdx0 : (P.coeff (P.natDegree + (M + 1))).derivative = 0 := by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    rw [hdx0, zero_add, Polynomial.coeff_mul_add_eq_of_natDegree_le le_rfl hH', hH'c] at hco
    rcases Nat.eq_zero_or_pos P.natDegree with hn | hn
    · exfalso
      have hP' : Polynomial.derivative P = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hn]; simp
      rw [hP', mul_zero, Polynomial.coeff_zero] at hco
      have : P.coeff P.natDegree * (H.coeff (M + 2) * ((M : Polynomial ℝ) + 1 + 1)) ≠ 0 := by
        refine mul_ne_zero hPl (mul_ne_zero hHl ?_)
        exact_mod_cast (show ((M + 2 : ℕ) : Polynomial ℝ) ≠ 0 by exact_mod_cast (by omega : M + 2 ≠ 0))
      exact this hco.symm
    · obtain ⟨n', hn'⟩ : ∃ n', P.natDegree = n' + 1 := ⟨P.natDegree - 1, by omega⟩
      have hP' : (Polynomial.derivative P).natDegree ≤ n' :=
        (Polynomial.natDegree_derivative_le P).trans (by omega)
      have hidx : P.natDegree + (M + 1) = (M + 2) + n' := by omega
      rw [hidx, Polynomial.coeff_mul_add_eq_of_natDegree_le (le_of_eq hM) hP', Polynomial.coeff_derivative,
        ← hn'] at hco
      have hcast1 : ((n' : Polynomial ℝ) + 1) = ((n' + 1 : ℕ) : Polynomial ℝ) := by push_cast; ring
      have hcast2 : ((M : Polynomial ℝ) + 1 + 1) = ((M + 2 : ℕ) : Polynomial ℝ) := by push_cast; ring
      rw [hcast1, hcast2, ← hn'] at hco
      have key : (H.coeff (M + 2) * P.coeff P.natDegree) *
          (((P.natDegree : ℕ) : Polynomial ℝ) - ((M + 2 : ℕ) : Polynomial ℝ)) = 0 := by
        linear_combination hco
      rcases mul_eq_zero.mp key with h0 | h0
      · exact absurd h0 (mul_ne_zero hHl hPl)
      · rw [hM]; exact_mod_cast sub_eq_zero.mp h0
  · intro N
    refine ⟨Polynomial.X ^ (N + 1), Polynomial.X ^ (N + 1), pow_ne_zero _ Polynomial.X_ne_zero,
      by rw [Polynomial.natDegree_X_pow]; omega, ?_⟩
    have h0 : dx (Polynomial.X ^ (N + 1) : Bivar) = 0 := by
      ext1 k
      rw [hdx, Polynomial.coeff_X_pow]
      split_ifs <;> simp
    rw [h0, zero_add, mul_comm]

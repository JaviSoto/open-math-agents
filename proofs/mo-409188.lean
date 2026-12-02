import OMAStatements.S_mo_409188
import Mathlib

/-!
*Model checks.* The group laws, centrality of commutators, smoothness and the dilation identities
are coordinate computations. For the Korányi distance put `A(x, y, z) = (x² + y²) + 4iz`, so that
`rho = |A|²` and `Kdist p q = |A(p⁻¹q)|^{1/2}`. The group law gives
`A(gh) = A(g) + A(h) + 2 z̄ w` with `z = x + iy`, `w = X + iY`, and `|z|² = Re A(g) ≤ |A(g)|`, so
`|A(gh)| ≤ (|A(g)|^{1/2} + |A(h)|^{1/2})²`: the gauge `|A|^{1/2}` is subadditive, which gives the
triangle inequality (Cygan's argument). Homogeneity follows from `rho (dil t g) = t⁴ rho g`.

*The counterexample.* With `a₀ = (-1, -1/2, -1/2)` and `g₀ = (0, -1, -1)`:
`rho g₀ = 17 < 281/16 = rho (a₀⁻¹ g₀)`, while for `h₀ = dil (1/2) g₀`:
`rho (a₀⁻¹ h₀) = 1 < 17/16 = rho h₀`, and `rho a₀ = 89/16 ≥ 1`. Scaling `a₀, g₀` by `dil s` with
`s = M + 1` multiplies all distances by `s` (and `dil (1/2)` commutes with `dil s`), giving
`Kdist 0 a > M` with the same two comparisons.
-/

namespace OMA.S_mo_409188.Aux

open OMA.S_mo_409188

theorem H_ext {g h : H} (h1 : g.1 = h.1) (h2 : g.2.1 = h.2.1) (h3 : g.2.2 = h.2.2) : g = h :=
  Prod.ext h1 (Prod.ext h2 h3)

theorem rho_nonneg (g : H) : 0 ≤ rho g := by unfold rho; positivity

/-- The fourth root of the gauge. -/
noncomputable def N (g : H) : ℝ := Real.sqrt (Real.sqrt (rho g))

/-- The complex number `(x² + y²) + 4 i z`, whose squared modulus is `rho`. -/
def A (g : H) : ℂ := ⟨g.1 ^ 2 + g.2.1 ^ 2, 4 * g.2.2⟩

def zc (g : H) : ℂ := ⟨g.1, g.2.1⟩

theorem norm_A (g : H) : ‖A g‖ = Real.sqrt (rho g) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp only [A, rho]; ring

theorem A_mul (g h : H) :
    A (hmul g h) = A g + A h + 2 * ((starRingEnd ℂ) (zc g) * zc h) := by
  apply Complex.ext <;> simp [A, hmul, zc] <;> ring

theorem norm_zc_le (g : H) : ‖zc g‖ ≤ Real.sqrt ‖A g‖ := by
  apply Real.le_sqrt_of_sq_le
  have h1 : ‖zc g‖ ^ 2 = g.1 ^ 2 + g.2.1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [zc]; ring
  rw [h1]
  have := Complex.re_le_norm (A g)
  simpa [A] using this

theorem N_eq (g : H) : N g = Real.sqrt ‖A g‖ := by rw [N, norm_A]

theorem N_mul_le (g h : H) : N (hmul g h) ≤ N g + N h := by
  rw [N_eq, N_eq, N_eq]
  have hsg := Real.sqrt_nonneg ‖A g‖
  have hsh := Real.sqrt_nonneg ‖A h‖
  have key : ‖A (hmul g h)‖ ≤ (Real.sqrt ‖A g‖ + Real.sqrt ‖A h‖) ^ 2 := by
    rw [A_mul]
    have e1 : ‖A g + A h + 2 * ((starRingEnd ℂ) (zc g) * zc h)‖ ≤
        ‖A g‖ + ‖A h‖ + ‖2 * ((starRingEnd ℂ) (zc g) * zc h)‖ := norm_add₃_le
    have e2 : ‖(2 : ℂ) * ((starRingEnd ℂ) (zc g) * zc h)‖ = 2 * (‖zc g‖ * ‖zc h‖) := by
      rw [norm_mul, norm_mul, Complex.norm_conj]; norm_num
    have e3 := mul_le_mul (norm_zc_le g) (norm_zc_le h) (norm_nonneg _) hsg
    have sg := Real.sq_sqrt (norm_nonneg (A g))
    have sh := Real.sq_sqrt (norm_nonneg (A h))
    nlinarith
  calc Real.sqrt ‖A (hmul g h)‖ ≤ Real.sqrt ((Real.sqrt ‖A g‖ + Real.sqrt ‖A h‖) ^ 2) :=
        Real.sqrt_le_sqrt key
    _ = Real.sqrt ‖A g‖ + Real.sqrt ‖A h‖ := Real.sqrt_sq (by positivity)

theorem assoc (a b c : H) : hmul (hmul a b) c = hmul a (hmul b c) := by
  apply H_ext <;> simp only [hmul] <;> ring

theorem rho_hinv (g : H) : rho (hinv g) = rho g := by simp only [rho, hinv]; ring

theorem rho_eq_zero (g : H) : rho g = 0 ↔ g = 0 := by
  constructor
  · intro h
    simp only [rho] at h
    have hz : g.2.2 = 0 := by nlinarith [sq_nonneg ((g.1 ^ 2 + g.2.1 ^ 2)), sq_nonneg g.2.2]
    have hp : g.1 ^ 2 + g.2.1 ^ 2 = 0 := by
      have : (g.1 ^ 2 + g.2.1 ^ 2) ^ 2 = 0 := by nlinarith [sq_nonneg g.2.2]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have hx : g.1 = 0 := by nlinarith [sq_nonneg g.1, sq_nonneg g.2.1]
    have hy : g.2.1 = 0 := by nlinarith [sq_nonneg g.1, sq_nonneg g.2.1]
    exact H_ext hx hy hz
  · rintro rfl; simp [rho]

theorem dil_rho (t : ℝ) (g : H) : rho (dil t g) = t ^ 4 * rho g := by
  simp only [rho, dil]; ring

theorem kdist_eq (p q : H) : Kdist p q = N (hmul (hinv p) q) := rfl

theorem homothety (t : ℝ) (ht : 0 < t) (a b : H) : Kdist (dil t a) (dil t b) = t * Kdist a b := by
  have e : hmul (hinv (dil t a)) (dil t b) = dil t (hmul (hinv a) b) := by
    apply H_ext <;> simp only [hmul, hinv, dil] <;> ring
  rw [kdist_eq, kdist_eq, e, N, N, dil_rho]
  have h4 : Real.sqrt (t ^ 4) = t ^ 2 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [Real.sqrt_mul (by positivity), h4, Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]

theorem model : ModelChecks where
  assoc := assoc
  unit a := ⟨by apply H_ext <;> simp [hmul], by apply H_ext <;> simp [hmul]⟩
  inverse a := ⟨by apply H_ext <;> simp [hmul, hinv] <;> ring,
    by apply H_ext <;> simp [hmul, hinv] <;> ring⟩
  mul_smooth := by unfold hmul; fun_prop
  inv_smooth := by unfold hinv; fun_prop
  commutator_central a b c := by
    apply H_ext <;> simp only [hmul, hinv] <;> ring
  metric_nonneg a b := Real.sqrt_nonneg _
  metric_zero a b := by
    rw [kdist_eq, N, Real.sqrt_eq_zero (Real.sqrt_nonneg _),
      Real.sqrt_eq_zero (rho_nonneg _), rho_eq_zero]
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun g : H => g.2.1) h
      have h3 := congrArg (fun g : H => g.2.2) h
      simp only [hmul, hinv, Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
      have e1 : a.1 = b.1 := by linarith
      have e2 : a.2.1 = b.2.1 := by linarith
      apply H_ext e1 e2
      rw [e1, e2] at h3
      nlinarith
    · rintro rfl; apply H_ext <;> simp [hmul, hinv] <;> ring
  metric_symm a b := by
    rw [kdist_eq, kdist_eq]
    have e : hmul (hinv b) a = hinv (hmul (hinv a) b) := by
      apply H_ext <;> simp only [hmul, hinv] <;> ring
    rw [e]; simp only [N, rho_hinv]
  metric_triangle a b c := by
    rw [kdist_eq, kdist_eq, kdist_eq]
    have e : hmul (hinv a) c = hmul (hmul (hinv a) b) (hmul (hinv b) c) := by
      apply H_ext <;> simp only [hmul, hinv] <;> ring
    rw [e]
    exact N_mul_le _ _
  metric_left a b c := by
    rw [kdist_eq, kdist_eq]
    congr 1
    apply H_ext <;> simp only [hmul, hinv] <;> ring
  metric_continuous := by
    unfold Kdist rho hmul hinv; fun_prop
  dil_smooth := by unfold dil; fun_prop
  dil_mul t a b := by apply H_ext <;> simp only [hmul, dil] <;> ring
  dil_one a := by apply H_ext <;> simp [dil]
  dil_comp s t a := by apply H_ext <;> simp only [dil] <;> ring
  homothety := homothety

theorem N_lt {g h : H} (hlt : rho g < rho h) : N g < N h := by
  unfold N
  apply Real.sqrt_lt_sqrt (Real.sqrt_nonneg _)
  exact Real.sqrt_lt_sqrt (rho_nonneg _) hlt

end OMA.S_mo_409188.Aux

open OMA.S_mo_409188 OMA.S_mo_409188.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_409188.main := by
  refine ⟨model, fun M hM => ?_⟩
  set s : ℝ := M + 1 with hs
  have hs0 : 0 < s := by linarith
  let a0 : H := (-1, -1/2, -1/2)
  let g0 : H := (0, -1, -1)
  have hz : dil s (0 : H) = 0 := by apply H_ext <;> simp [dil]
  have hd : dil (1 / 2) (dil s g0) = dil s (dil (1 / 2) g0) := by
    apply H_ext <;> simp only [dil] <;> ring
  refine ⟨dil s a0, dil s g0, ?_, ?_, ?_⟩
  · rw [← hz, homothety s hs0]
    have h1 : 1 ≤ Kdist 0 a0 := by
      rw [kdist_eq, N]
      have hr : rho (hmul (hinv 0) a0) = 89 / 16 := by
        simp only [rho, hmul, hinv, a0, Prod.fst_zero, Prod.snd_zero]; norm_num
      rw [hr]
      rw [show (1 : ℝ) = Real.sqrt (Real.sqrt 1) by simp]
      apply Real.sqrt_le_sqrt
      apply Real.sqrt_le_sqrt
      norm_num
    nlinarith
  · rw [← hz, homothety s hs0, homothety s hs0]
    apply mul_lt_mul_of_pos_left _ hs0
    rw [kdist_eq, kdist_eq]
    apply N_lt
    simp only [rho, hmul, hinv, a0, g0, Prod.fst_zero, Prod.snd_zero]; norm_num
  · rw [hd, ← hz, homothety s hs0, homothety s hs0]
    apply mul_lt_mul_of_pos_left _ hs0
    rw [kdist_eq, kdist_eq]
    apply N_lt
    simp only [rho, hmul, hinv, dil, a0, g0, Prod.fst_zero, Prod.snd_zero]; norm_num

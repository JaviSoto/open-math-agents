import OMAStatements.S_mo_218598
import Mathlib

/-!
The largest number of symmetric points on `S^m` is `m + 2`.

*Upper bound.* For a symmetric tuple `p₁, …, pₙ` with `n ≥ 3`, every ordered pair of distinct
indices can be moved to every other by a permutation, and the corresponding isometry preserves
distances, so all pairwise distances agree; for unit vectors this means all pairwise inner
products equal one value `c < 1`. The vectors `uᵢ = pᵢ₊₁ - p₁` then have Gram matrix
`(1 - c)(I + J)`, which is positive definite, so they are linearly independent in `ℝ^{m+1}` and
`n - 1 ≤ m + 1`.

*Attainment.* The vertices of a regular simplex inscribed in `S^m`: `aeₖ + b𝟙` for
`k = 0, …, m` and `r𝟙`, with `a = √(m+2)/√(m+1)`, `b = (1 - √(m+2))/(√(m+1)(m+1))`,
`r = -1/√(m+1)`. These are `m + 2` unit vectors with all pairwise inner products `-1/(m+1)`.
For such a family, the reflection in the perpendicular bisector hyperplane of `pᵢ, pⱼ` (which
passes through the origin) swaps `pᵢ` and `pⱼ` and fixes every other `pₖ`. Transpositions generate
all permutations, so every permutation is realized by a linear isometry, which restricts to an
isometry of the sphere.
-/

namespace OMA.S_mo_218598.Aux

open OMA.S_mo_218598 Finset RealInnerProductSpace

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

theorem mem_sphere_iff {m : ℕ} (x : E m) :
    x ∈ Metric.sphere (0 : E m) 1 ↔ ‖x‖ = 1 := mem_sphere_zero_iff_norm

/-- A linear isometry of `ℝ^{m+1}` restricts to an isometry of the unit sphere. -/
noncomputable def sphereIso {m : ℕ} (L : E m ≃ₗᵢ[ℝ] E m) : Sphere m ≃ᵢ Sphere m where
  toFun x := ⟨L x, by
    rw [mem_sphere_iff, LinearIsometryEquiv.norm_map]; exact (mem_sphere_iff _).1 x.2⟩
  invFun x := ⟨L.symm x, by
    rw [mem_sphere_iff, LinearIsometryEquiv.norm_map]; exact (mem_sphere_iff _).1 x.2⟩
  left_inv x := by ext1; simp
  right_inv x := by ext1; simp
  isometry_toFun := by
    intro x y
    show edist (L x) (L y) = edist (x : E m) y
    exact L.isometry.edist_eq _ _

/-- Unit vectors with a common pairwise inner product: every permutation is realized by a
linear isometry, built from reflections in perpendicular bisectors. -/
theorem perm_realized {m n : ℕ} (v : Fin n → E m) (hv : ∀ i, ‖v i‖ = 1) (c : ℝ)
    (hc : ∀ i j, i ≠ j → ⟪v i, v j⟫ = c) (σ : Equiv.Perm (Fin n)) :
    ∃ L : E m ≃ₗᵢ[ℝ] E m, ∀ a, L (v a) = v (σ a) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨LinearIsometryEquiv.refl ℝ _, fun a => rfl⟩
  | swap_mul f x y hxy ih =>
    obtain ⟨Lf, hLf⟩ := ih
    let K : Submodule ℝ (E m) := (ℝ ∙ (v x - v y))ᗮ
    let R := K.reflection
    have hRx : R (v x) = v y := Submodule.reflection_sub (by rw [hv, hv])
    have hRy : R (v y) = v x := by
      rw [← hRx]; exact Submodule.reflection_reflection K (v x)
    have hRk : ∀ k, k ≠ x → k ≠ y → R (v k) = v k := by
      intro k hkx hky
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left,
        hc x k (Ne.symm hkx), hc y k (Ne.symm hky), sub_self]
    refine ⟨Lf.trans R, fun a => ?_⟩
    rw [LinearIsometryEquiv.trans_apply, hLf, Equiv.Perm.mul_apply]
    by_cases ha : f a = x
    · rw [ha, Equiv.swap_apply_left, hRx]
    · by_cases hb : f a = y
      · rw [hb, Equiv.swap_apply_right, hRy]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb, hRk _ ha hb]

/-- The all-ones vector. -/
noncomputable def ones (m : ℕ) : E m := WithLp.toLp 2 (fun _ => 1)

theorem inner_single_ones {m : ℕ} (k : Fin (m + 1)) :
    ⟪EuclideanSpace.single k (1 : ℝ), ones m⟫ = 1 := by
  rw [EuclideanSpace.inner_single_left]; simp [ones]

theorem inner_ones_single {m : ℕ} (k : Fin (m + 1)) :
    ⟪ones m, EuclideanSpace.single k (1 : ℝ)⟫ = 1 := by
  rw [real_inner_comm, inner_single_ones]

theorem inner_ones_ones (m : ℕ) : ⟪ones m, ones m⟫ = (m + 1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [ones]

theorem inner_single_single {m : ℕ} (k l : Fin (m + 1)) :
    ⟪EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ)⟫ =
      if k = l then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left]
  by_cases h : k = l
  · subst h; simp
  · simp [h, Ne.symm h, EuclideanSpace.single_apply]

noncomputable def aC (m : ℕ) : ℝ := Real.sqrt (m + 2) / Real.sqrt (m + 1)
noncomputable def bC (m : ℕ) : ℝ := (1 - Real.sqrt (m + 2)) / (Real.sqrt (m + 1) * (m + 1))
noncomputable def rC (m : ℕ) : ℝ := -1 / Real.sqrt (m + 1)

theorem L1 (m : ℕ) : rC m * (rC m * (m + 1)) = 1 := by
  have hN : (0 : ℝ) < m + 1 := by positivity
  have hs : Real.sqrt (m + 1) ^ 2 = m + 1 := Real.sq_sqrt hN.le
  have hs0 : Real.sqrt (m + 1) ≠ 0 := by positivity
  unfold rC
  field_simp
  linear_combination (-1 : ℝ) * hs

theorem L2 (m : ℕ) : rC m * (aC m + bC m * (m + 1)) = -1 / ((m : ℝ) + 1) := by
  have hN : (0 : ℝ) < m + 1 := by positivity
  have hs : Real.sqrt (m + 1) ^ 2 = m + 1 := Real.sq_sqrt hN.le
  have hs0 : Real.sqrt (m + 1) ≠ 0 := by positivity
  unfold rC aC bC
  field_simp
  linear_combination hs

theorem L3 (m : ℕ) : aC m ^ 2 + 2 * aC m * bC m + bC m ^ 2 * (m + 1) = 1 := by
  have hN : (0 : ℝ) < m + 1 := by positivity
  have hs : Real.sqrt (m + 1) ^ 2 = m + 1 := Real.sq_sqrt hN.le
  have ht : Real.sqrt (m + 2) ^ 2 = m + 2 := Real.sq_sqrt (by positivity)
  have hs0 : Real.sqrt (m + 1) ≠ 0 := by positivity
  unfold aC bC
  field_simp
  linear_combination (m : ℝ) * ht - ((m : ℝ) + 1) * hs

theorem L4 (m : ℕ) : 2 * aC m * bC m + bC m ^ 2 * (m + 1) = -1 / ((m : ℝ) + 1) := by
  have hN : (0 : ℝ) < m + 1 := by positivity
  have hs : Real.sqrt (m + 1) ^ 2 = m + 1 := Real.sq_sqrt hN.le
  have ht : Real.sqrt (m + 2) ^ 2 = m + 2 := Real.sq_sqrt (by positivity)
  have hs0 : Real.sqrt (m + 1) ≠ 0 := by positivity
  unfold aC bC
  field_simp
  linear_combination hs - ht

/-- The vertices of a regular simplex inscribed in the unit sphere of `ℝ^{m+1}`. -/
noncomputable def w (m : ℕ) : Option (Fin (m + 1)) → E m
  | none => rC m • ones m
  | some k => aC m • EuclideanSpace.single k 1 + bC m • ones m

theorem w_inner (m : ℕ) (α β : Option (Fin (m + 1))) :
    ⟪w m α, w m β⟫ = if α = β then (1 : ℝ) else -1 / ((m : ℝ) + 1) := by
  rcases α with _ | k <;> rcases β with _ | l
  · simp only [w, if_true, real_inner_smul_left, real_inner_smul_right, inner_ones_ones]
    exact L1 m
  · simp only [w, reduceCtorEq, if_false, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, inner_ones_ones, real_inner_comm (ones m), inner_single_ones, inner_ones_single]
    linear_combination L2 m
  · simp only [w, reduceCtorEq, if_false, inner_add_left, real_inner_smul_left,
      real_inner_smul_right, inner_ones_ones, inner_single_ones, inner_ones_single]
    linear_combination L2 m
  · simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_ones_ones, inner_single_ones, inner_ones_single, inner_single_single,
      Option.some.injEq]
    by_cases hkl : k = l
    · simp only [hkl, if_true]
      linear_combination L3 m
    · simp only [hkl, if_false]
      linear_combination L4 m

theorem exists_symmetric (m : ℕ) : ∃ p : Fin (m + 2) → Sphere m, IsSymmetricTuple p := by
  let e := finSuccEquiv (m + 1)
  let v : Fin (m + 2) → E m := fun i => w m (e i)
  have hv1 : ∀ i, ‖v i‖ = 1 := by
    intro i
    have h := w_inner m (e i) (e i)
    rw [if_pos rfl, real_inner_self_eq_norm_sq] at h
    have := norm_nonneg (v i)
    nlinarith [h]
  have hvc : ∀ i j, i ≠ j → ⟪v i, v j⟫ = -1 / ((m : ℝ) + 1) := by
    intro i j hij
    have h := w_inner m (e i) (e j)
    rw [if_neg (fun h' => hij (e.injective h'))] at h
    exact h
  let p : Fin (m + 2) → Sphere m := fun i => ⟨v i, (mem_sphere_iff _).2 (hv1 i)⟩
  refine ⟨p, ?_, fun σ => ?_⟩
  · intro i j hij
    by_contra hne
    have h1 := hvc i j hne
    have h2 : ⟪v i, v j⟫ = 1 := by
      have : v i = v j := congrArg Subtype.val hij
      rw [← this, real_inner_self_eq_norm_sq, hv1]; norm_num
    rw [h1] at h2
    have hN : (0 : ℝ) < m + 1 := by positivity
    have : -1 / ((m : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hN
    linarith
  · obtain ⟨L, hL⟩ := perm_realized v hv1 _ hvc σ
    exact ⟨sphereIso L, fun i => Subtype.ext (hL i)⟩

/-- A permutation sending `i ↦ k` and `j ↦ l`. -/
theorem exists_perm {n : ℕ} (i j k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin n), σ i = k ∧ σ j = l := by
  let j' := Equiv.swap i k j
  have hj' : j' ≠ k := by
    intro h
    have : Equiv.swap i k j = Equiv.swap i k i := by rw [Equiv.swap_apply_left]; exact h
    exact hij (Equiv.injective _ this).symm
  refine ⟨Equiv.swap j' l * Equiv.swap i k, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hj') hkl]
  · rw [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left j' l

theorem upper_bound {m n : ℕ} (p : Fin n → Sphere m) (hp : IsSymmetricTuple p) : n ≤ m + 2 := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  let x : Fin (n' + 1) → E m := fun i => (p i : E m)
  have hx1 : ∀ i, ‖x i‖ = 1 := fun i => (mem_sphere_iff _).1 (p i).2
  have hxinj : Function.Injective x := fun i j h => hp.1 (Subtype.ext h)
  -- all pairwise distances agree
  have hdist : ∀ i j k l, i ≠ j → k ≠ l → dist (x i) (x j) = dist (x k) (x l) := by
    intro i j k l hij hkl
    obtain ⟨σ, hσi, hσj⟩ := exists_perm i j k l hij hkl
    obtain ⟨f, hf⟩ := hp.2 σ
    have := f.dist_eq (p i) (p j)
    rw [hf, hf, hσi, hσj] at this
    exact this.symm
  have h0 : (0 : Fin (n' + 1)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  set c := ⟪x 0, x 1⟫ with hc_def
  have hinner : ∀ i j, i ≠ j → ⟪x i, x j⟫ = c := by
    intro i j hij
    have hd : ‖x i - x j‖ = ‖x 0 - x 1‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]; exact hdist i j 0 1 hij h0
    have e1 := norm_sub_sq_real (x i) (x j)
    have e2 := norm_sub_sq_real (x 0) (x 1)
    rw [hx1, hx1] at e1 e2
    rw [hd] at e1
    linarith
  have hc1 : c < 1 := by
    have e2 := norm_sub_sq_real (x 0) (x 1)
    rw [hx1, hx1] at e2
    have : x 0 - x 1 ≠ 0 := sub_ne_zero.2 (fun h => h0 (hxinj h))
    have := norm_pos_iff.2 this
    nlinarith
  let u : Fin n' → E m := fun i => x i.succ - x 0
  have hu : ∀ i j, ⟪u i, u j⟫ = (1 - c) * (1 + if i = j then 1 else 0) := by
    intro i j
    have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
    have hj0 : j.succ ≠ 0 := Fin.succ_ne_zero j
    simp only [u, inner_sub_left, inner_sub_right, hinner _ _ hi0, hinner _ _ (Ne.symm hj0)]
    have h00 : ⟪x 0, x 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx1]; norm_num
    rw [h00]
    by_cases hij : i = j
    · subst hij
      have : ⟪x i.succ, x i.succ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx1]; norm_num
      rw [this, if_pos rfl]; ring
    · rw [hinner _ _ (fun h => hij (Fin.succ_injective _ h)), if_neg hij]; ring
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hzero : ⟪∑ a, g a • u a, ∑ b, g b • u b⟫ = 0 := by rw [hg, inner_zero_left]
    have hrow : ∀ a, (∑ b, g a * (g b * ((1 - c) * (1 + if a = b then 1 else 0)))) =
        (1 - c) * g a * (∑ b, g b) + (1 - c) * g a ^ 2 := by
      intro a
      have hterm : ∀ b, g a * (g b * ((1 - c) * (1 + if a = b then 1 else 0))) =
          (1 - c) * g a * g b + (if a = b then (1 - c) * g a ^ 2 else 0) := by
        intro b
        by_cases h : a = b
        · subst h; simp only [if_true]; ring
        · simp only [h, if_false]; ring
      rw [Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_add_distrib, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ a), Finset.mul_sum]
    have hexp : ⟪∑ a, g a • u a, ∑ b, g b • u b⟫ =
        (1 - c) * ((∑ a, g a) ^ 2 + ∑ a, g a ^ 2) := by
      rw [sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hu, hrow]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hexp] at hzero
    have hpos : 0 < 1 - c := by linarith
    have hsum : (∑ a, g a) ^ 2 + ∑ a, g a ^ 2 = 0 := by
      rcases mul_eq_zero.1 hzero with h | h
      · linarith
      · exact h
    have hsq : ∑ a, g a ^ 2 = 0 := by
      have h1 := sq_nonneg (∑ a, g a)
      have h2 : 0 ≤ ∑ a, g a ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg (g a))
      linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (g a))).1 hsq i
      (Finset.mem_univ i)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin] at hcard
  omega

end OMA.S_mo_218598.Aux

open OMA.S_mo_218598.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_218598.main := by
  intro m
  refine ⟨exists_symmetric m, ?_⟩
  rintro n ⟨p, hp⟩
  exact upper_bound p hp

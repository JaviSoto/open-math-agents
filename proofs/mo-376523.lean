import OMAStatements.S_mo_376523
import Mathlib

/-!
No: already for `k = ℝ` no representing algebra exists, in any degree `n ≥ 2`.

If `A` represents `K ↦ K_n^M(K)` naturally on finite extensions of `ℝ`, then naturality along the
inclusion `ℝ → ℂ` and injectivity of `φ ↦ (ℝ → ℂ) ∘ φ` on `A →ₐ[ℝ] ℝ` force
`K_n^M(ℝ) → K_n^M(ℂ)` to be injective. It is not:

* in `K_n^M(ℂ)`, `{-1, -1, …} = {i², -1, …} = 2{i, -1, …} = {i, (-1)², …} = {i, 1, …} = 0`
  by multilinearity alone;
* in `K_n^M(ℝ)`, the sign symbol `(v₁, …, v_n) ↦ ∏ sgn(vᵢ) ∈ ℤ/2` is multilinear and kills the
  Steinberg relations (if `vᵢ + vⱼ = 1` they are not both negative), and it takes the value `1`
  on `{-1, …, -1}`, so this class is nonzero.
-/

namespace OMA.S_mo_376523.Aux

open OMA.S_mo_376523

/-- The sign of a nonzero real number, additively in `ZMod 2`. -/
noncomputable def sgn (x : ℝˣ) : ZMod 2 := if (x : ℝ) < 0 then 1 else 0

theorem sgn_mul (a b : ℝˣ) : sgn (a * b) = sgn a + sgn b := by
  have ha : (a : ℝ) ≠ 0 := a.ne_zero
  have hb : (b : ℝ) ≠ 0 := b.ne_zero
  unfold sgn
  rw [Units.val_mul]
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · rw [if_neg (not_lt.2 (mul_pos_of_neg_of_neg ha' hb').le), if_pos ha', if_pos hb']; decide
  · rw [if_pos (mul_neg_of_neg_of_pos ha' hb'), if_pos ha', if_neg (not_lt.2 hb'.le)]; decide
  · rw [if_pos (mul_neg_of_pos_of_neg ha' hb'), if_neg (not_lt.2 ha'.le), if_pos hb']; decide
  · rw [if_neg (not_lt.2 (mul_pos ha' hb').le), if_neg (not_lt.2 ha'.le),
      if_neg (not_lt.2 hb'.le)]; decide

/-- The sign symbol on words. -/
noncomputable def symb (n : ℕ) : Words n ℝ →+ ZMod 2 :=
  FreeAbelianGroup.lift (fun v => ∏ i, sgn (v i))

theorem relations_le_ker (n : ℕ) : relations n ℝ ≤ (symb n).ker := by
  unfold relations
  apply (AddSubgroup.closure_le (symb n).ker).2
  intro w hw
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
  cases hw with
  | multilinear v i a b =>
    simp only [map_sub, symb, FreeAbelianGroup.lift_apply_of]
    have key : ∀ c : ℝˣ, (∏ j, sgn (Function.update v i c j)) =
        sgn c * ∏ j ∈ Finset.univ \ {i}, sgn (v j) := by
      intro c
      have e : (fun j => sgn (Function.update v i c j)) =
          Function.update (fun j => sgn (v j)) i (sgn c) := by
        funext j; exact Function.apply_update (fun _ x => sgn x) v i c j
      rw [e, Finset.prod_update_of_mem (Finset.mem_univ i)]
    rw [key, key, key, sgn_mul]
    ring
  | steinberg v i j hij hs =>
    simp only [symb, FreeAbelianGroup.lift_apply_of]
    by_cases hi : ((v i : ℝˣ) : ℝ) < 0
    · have hj : ¬ ((v j : ℝˣ) : ℝ) < 0 := by intro hj; linarith
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [sgn, hj])
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [sgn, hi])

/-- The class of `{-1, …, -1}` is nonzero in `K_n^M(ℝ)`. -/
theorem real_ne_zero (n : ℕ) :
    classOf (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ))) ≠ (0 : Milnor n ℝ) := by
  intro h
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h
  have := relations_le_ker n h
  rw [AddMonoidHom.mem_ker] at this
  simp only [symb, FreeAbelianGroup.lift_apply_of] at this
  have hs : sgn (-1 : ℝˣ) = 1 := by simp [sgn]
  simp only [hs, Finset.prod_const_one] at this
  exact one_ne_zero this

/-- The class of `{-1, …, -1}` vanishes in `K_n^M(ℂ)` for `n ≥ 2`, as `-1 = i²`. -/
theorem complex_eq_zero (n : ℕ) (hn : 2 ≤ n) :
    classOf (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℂˣ))) = (0 : Milnor n ℂ) := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let I : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hII : I * I = -1 := by ext; simp [I]
  let w : Fin n → ℂˣ := fun _ => -1
  let u : Fin n → ℂˣ := Function.update w i0 I
  have rel : ∀ (v : Fin n → ℂˣ) (k : Fin n) (a b : ℂˣ),
      classOf (FreeAbelianGroup.of (Function.update v k (a * b))) =
        classOf (FreeAbelianGroup.of (Function.update v k a)) +
          classOf (FreeAbelianGroup.of (Function.update v k b)) := by
    intro v k a b
    have hr : FreeAbelianGroup.of (Function.update v k (a * b)) -
        FreeAbelianGroup.of (Function.update v k a) - FreeAbelianGroup.of (Function.update v k b) ∈
        relations n ℂ := AddSubgroup.subset_closure (Relation.multilinear v k a b)
    have := (QuotientAddGroup.eq_zero_iff _).2 hr
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub] at this
    simp only [QuotientAddGroup.mk'_apply]
    rw [sub_sub, sub_eq_zero] at this
    exact this
  -- step 1: `[w] = 2 [u]`
  have e1 : w = Function.update w i0 (I * I) := by
    funext k; by_cases hk : k = i0
    · subst hk; simp [w, hII]
    · simp [w, hk]
  have s1 : classOf (FreeAbelianGroup.of w) = classOf (FreeAbelianGroup.of u) +
      classOf (FreeAbelianGroup.of u) := by
    rw [e1]; exact rel w i0 I I
  -- step 2: `2 [u] = [u with the second slot replaced by 1]`
  have e2 : u = Function.update u i1 (-1) := by
    funext k; by_cases hk : k = i1
    · subst hk; simp [u, w, Function.update_of_ne (Ne.symm h01)]
    · simp [hk]
  have s2 : classOf (FreeAbelianGroup.of (Function.update u i1 1)) =
      classOf (FreeAbelianGroup.of u) + classOf (FreeAbelianGroup.of u) := by
    have := rel u i1 (-1) (-1)
    have hm : (-1 : ℂˣ) * (-1) = 1 := by ext; simp
    rw [hm, ← e2] at this
    simpa using this
  -- step 3: a symbol with an entry `1` vanishes
  have s3 : classOf (FreeAbelianGroup.of (Function.update u i1 1)) = (0 : Milnor n ℂ) := by
    have := rel u i1 1 1
    rw [mul_one] at this
    have h := congrArg (fun x => x - classOf (FreeAbelianGroup.of (Function.update u i1 1))) this
    simp only [sub_self, add_sub_cancel_right] at h
    exact h.symm
  show classOf (FreeAbelianGroup.of w) = 0
  rw [s1, ← s2, s3]

end OMA.S_mo_376523.Aux

open OMA.S_mo_376523 OMA.S_mo_376523.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_376523.main := by
  intro n hn hall
  obtain ⟨A, _, _, e, he⟩ := hall ℝ
  let f : ℂ →ₐ[ℝ] ℂ := AlgHom.id ℝ ℂ
  let g : ℝ →ₐ[ℝ] ℂ := Algebra.ofId ℝ ℂ
  let x : Words n ℝ := FreeAbelianGroup.of (fun _ => (-1 : ℝˣ))
  have hmap : FreeAbelianGroup.map (fun v i => Units.map g.toMonoidHom (v i)) x =
      FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℂˣ)) := by
    simp only [x, FreeAbelianGroup.map_of_apply]
    congr 1
    funext i
    ext
    simp [g]
  have h1 := he ℝ ℂ g x
  have h0 := he ℝ ℂ g 0
  rw [hmap, complex_eq_zero n hn] at h1
  simp only [map_zero] at h0
  have hinj : Function.Injective (fun φ : A →ₐ[ℝ] ℝ => g.comp φ) := by
    intro φ ψ h
    ext a
    have := congrArg (fun χ : A →ₐ[ℝ] ℂ => χ a) h
    simpa [g] using this
  have heq : e ℝ (classOf x) = e ℝ 0 := hinj (h1.symm.trans h0)
  exact real_ne_zero n ((e ℝ).injective heq)

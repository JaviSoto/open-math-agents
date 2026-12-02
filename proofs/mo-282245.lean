import OMAStatements.S_mo_282245
import Mathlib

/-!
In the integral basis `b` the pairing `E` has block matrix `(0, D; -D, 0)` with
`D = diag(d₁, …, d_g)`: `E x (b (inl i)) = -dᵢ xᵢ'` and `E x (b (inr i)) = dᵢ xᵢ`.

* If `E : Λ → Λ^∨` is bijective, the coordinate functional at `b (inr i)` is `E x` for some `x`;
  evaluating at `b (inr i)` gives `dᵢ xᵢ = 1`, so `dᵢ ∣ 1` and `dᵢ = 1` (as `dᵢ > 0`).
* If every `dᵢ = 1`, `E` is the standard symplectic pairing: `E x` determines all coordinates of
  `x` (injective), and any functional `φ` equals `E x` for the `x` with coordinates
  `xᵢ = φ(b (inr i))`, `xᵢ' = -φ(b (inl i))` (surjective, by agreement on the basis).

The analytic hypotheses (the real extension, complex-structure invariance, positivity) are not
needed for the equivalence.
-/

open OMA.S_mo_282245 in
theorem OMA.solution : type_of% @OMA.S_mo_282245.main := by
  intro g Λ b r _full E R _extends _alt _invariant _positive d pos _div leftBlock rightBlock
  constructor
  · -- if some `d i ≥ 2`, the coordinate functional at `b (inr i)` is not in the image
    rintro ⟨_, hsurj⟩ i
    obtain ⟨x, hx⟩ := hsurj (b.coord (Sum.inr i))
    have h := congrArg (fun φ : Module.Dual ℤ Λ => φ (b (Sum.inr i))) hx
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h
    rw [rightBlock] at h
    have hdvd : d i ∣ 1 := ⟨_, h.symm⟩
    have := Int.eq_one_of_dvd_one (pos i).le hdvd
    exact this
  · -- all `d i = 1`: `E` is the standard symplectic pairing, an isomorphism
    intro hd
    have hl : ∀ x i, E x (b (Sum.inl i)) = -(b.equivFun x (Sum.inr i)) := by
      intro x i; rw [leftBlock, hd, one_mul]
    have hr : ∀ x i, E x (b (Sum.inr i)) = b.equivFun x (Sum.inl i) := by
      intro x i; rw [rightBlock, hd, one_mul]
    constructor
    · intro x y hxy
      apply b.equivFun.injective
      funext j
      rcases j with i | i
      · have := congrArg (fun φ : Module.Dual ℤ Λ => φ (b (Sum.inr i))) hxy
        simpa [hr] using this
      · have := congrArg (fun φ : Module.Dual ℤ Λ => φ (b (Sum.inl i))) hxy
        simpa [hl] using this
    · intro φ
      let c : Fin g ⊕ Fin g → ℤ := fun j => match j with
        | Sum.inl i => φ (b (Sum.inr i))
        | Sum.inr i => -φ (b (Sum.inl i))
      refine ⟨b.equivFun.symm c, b.ext fun j => ?_⟩
      rcases j with i | i
      · rw [hl, LinearEquiv.apply_symm_apply]; simp [c]
      · rw [hr, LinearEquiv.apply_symm_apply]

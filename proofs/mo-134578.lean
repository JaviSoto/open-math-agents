import OMAStatements.S_mo_134578
import Mathlib

/-!
`N = ∑_g ρ g` lands in the invariants (reindex by left multiplication) and kills every
`ρ g m - m` (reindex by right multiplication), so it kills their span `R`. The corestriction
to the invariants descends to `D : M ⧸ R → invariants`. The map `ker N → M ⧸ R`,
`x ↦ [x]`, has kernel `R ∩ ker N` and range `(ker N) / R = ker D` (`Submodule.ker_liftQ`).
The first isomorphism theorem then gives `(ker N) / (R ∩ ker N) ≃ ker D`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_134578.main := by
  intro k _ G _ _ M _ _ ρ R
  let N : M →ₗ[k] M := ∑ g : G, ρ g
  have hN : ∀ m, N m = ∑ g : G, ρ g m := fun m => by simp [N, LinearMap.sum_apply]
  have hmul : ∀ a b : G, ∀ m : M, ρ a (ρ b m) = ρ (a * b) m := fun a b m => by
    rw [map_mul]; rfl
  have hinv : ∀ m, N m ∈ ρ.invariants := by
    intro m h
    rw [hN, map_sum]
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => rfl)
  have hRker : R ≤ LinearMap.ker N := by
    rw [Submodule.span_le]
    rintro x ⟨g, m, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hN]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => rfl)
  let N' : M →ₗ[k] ρ.invariants := N.codRestrict ρ.invariants hinv
  have hRker' : R ≤ LinearMap.ker N' := by
    intro x hx
    have := hRker hx
    simp only [LinearMap.mem_ker] at this ⊢
    ext; simp [N', this]
  let D : (M ⧸ R) →ₗ[k] ρ.invariants := R.liftQ N' hRker'
  refine ⟨N, D, hN, hRker, fun m => by simp [D, N'], ?_⟩
  let f : LinearMap.ker N →ₗ[k] M ⧸ R := R.mkQ.comp (LinearMap.ker N).subtype
  have hkerf : LinearMap.ker f = R.comap (LinearMap.ker N).subtype := by
    simp [f, LinearMap.ker_comp]
  have hrangef : LinearMap.range f = LinearMap.ker D := by
    rw [Submodule.ker_liftQ, LinearMap.range_comp, Submodule.range_subtype]
    congr 1
    ext x
    simp [N']
  exact ⟨(Submodule.quotEquivOfEq _ _ hkerf.symm).trans
    ((f.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ hrangef))⟩

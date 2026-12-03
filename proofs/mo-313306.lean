import OMAStatements.S_mo_313306
import Mathlib

open OMA.S_mo_313306

/-!
d(x, y) = (x + y, x + 2y) has all column entries nonzero and is invertible, so range d ⊓ axis = axis has dimension 1 while the quotient by range d is zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_313306.main := by
  let d : Plane →ₗ[ℚ] Plane :=
    { toFun := fun p => (p.1 + p.2, p.1 + 2 * p.2)
      map_add' := by intro x y; ext <;> simp <;> ring
      map_smul' := by intro c x; ext <;> simp <;> ring }
  have hsurj : LinearMap.range d = ⊤ :=
    LinearMap.range_eq_top.mpr fun q => ⟨(2 * q.1 - q.2, q.2 - q.1), by ext <;> simp [d] <;> ring⟩
  have hax : Module.finrank ℚ axis = 1 := by
    rw [axis, LinearMap.ker_snd, LinearMap.finrank_range_of_inj LinearMap.inl_injective]
    simp
  have hq : Module.finrank ℚ (Plane ⧸ (⊤ : Submodule ℚ Plane)) = 0 :=
    Module.finrank_zero_of_subsingleton
  refine ⟨d, by simp [d], by simp [d], by simp [d], by simp [d], ?_, ?_⟩
  · rw [hsurj, top_inf_eq, hax]
    norm_num
  · rw [hax, hsurj, hq]
    norm_num

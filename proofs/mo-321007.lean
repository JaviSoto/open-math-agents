import OMAStatements.S_mo_321007
import Mathlib

/-!
The claimed isomorphism fails by one dimension.
`Standard n` is the kernel of the surjective sum map `ℚⁿ → ℚ`, of dimension `n - 1`, so the
tensor square has dimension `(n - 1)²`. The target has dimension
`2 · C(n-1, 2) + 1 + (n - 1) = (n - 1)² + 1` (each `WedgeCoords n` has `C(n-1, 2)` coordinates;
the genuine Specht module `(n-2, 2)` has `C(n-1, 2) - 1`). For `n = 4` this is `9 ≠ 10`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321007.main) := by
  intro h
  obtain ⟨e⟩ := h 4 le_rfl
  let σ := ∑ i : Fin 4, LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) i
  have hsurj : Function.Surjective σ := by
    intro c
    refine ⟨Pi.single 0 c, ?_⟩
    simp [σ, LinearMap.sum_apply, Pi.single_apply]
  have hstd : Module.finrank ℚ (OMA.S_mo_321007.Standard 4) = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker σ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrn
    show Module.finrank ℚ (LinearMap.ker σ) = 3
    omega
  have hw : Module.finrank ℚ (OMA.S_mo_321007.WedgeCoords 4) = 3 := by
    rw [Module.finrank_fintype_fun_eq_card]
    decide
  have h1 := e.finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, hstd, hw, Module.finrank_self] at h1
  omega

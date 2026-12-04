import OMAStatements.S_mo_293113
import Mathlib

open OMA.S_mo_293113

/-!
Spans of conjugated diagonal matrix units in SU(2).
For any `g`, `g e₁ g† = 1 - g e₀ g†`, so for `N ≤ 2` the span lies in the span of `1` and the
`N` matrices `g_α e₀ g_α†`, which has dimension at most `N + 1 ≤ 3`.
For `N = 3`, take `g = (1, A, B)` with `A = [[3/5, -4/5], [4/5, 3/5]]` and
`B = [[3/5, 4i/5], [4i/5, 3/5]]` in SU(2): the resulting projections together with `e₀, e₁`
produce every matrix unit, so the span is all of `M₂(ℂ)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_293113.main := by
  have hE : E 1 = 1 - E 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, Matrix.single_apply]
  have hU : ∀ u : SU2, (u : Matrix (Fin 2) (Fin 2) ℂ) * star (u : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    fun u => Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp u.2).1
  constructor
  · intro N hN g
    have hsub : Submodule.span ℂ (ops g) ≤ Submodule.span ℂ (Set.range (fun o : Option (Fin N) =>
        o.elim (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (fun a => (g a : Matrix (Fin 2) (Fin 2) ℂ) * E 0 * star (g a : Matrix (Fin 2) (Fin 2) ℂ)))) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨i, a⟩, rfl⟩
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · exact Submodule.subset_span ⟨some a, rfl⟩
      · have h : (g a : Matrix (Fin 2) (Fin 2) ℂ) * E 1 * star (g a : Matrix (Fin 2) (Fin 2) ℂ) =
            1 - (g a : Matrix (Fin 2) (Fin 2) ℂ) * E 0 * star (g a : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [hE, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]
        show (g a : Matrix (Fin 2) (Fin 2) ℂ) * E 1 * star (g a : Matrix (Fin 2) (Fin 2) ℂ) ∈ _
        rw [h]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨none, rfl⟩)
          (Submodule.subset_span ⟨some a, rfl⟩)
    calc Module.finrank ℂ (Submodule.span ℂ (ops g))
        ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (fun o : Option (Fin N) =>
          o.elim (1 : Matrix (Fin 2) (Fin 2) ℂ)
            (fun a => (g a : Matrix (Fin 2) (Fin 2) ℂ) * E 0 *
              star (g a : Matrix (Fin 2) (Fin 2) ℂ))))) := Submodule.finrank_mono hsub
      _ ≤ Fintype.card (Option (Fin N)) := finrank_range_le_card _
      _ < 4 := by simp; omega
  · let A : Matrix (Fin 2) (Fin 2) ℂ := !![3/5, -4/5; 4/5, 3/5]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![3/5, 4/5 * Complex.I; 4/5 * Complex.I, 3/5]
    have hA : A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_ofNat, map_div₀, map_neg, map_mul, Complex.conj_I, Matrix.vecMul, dotProduct] <;> norm_num
      · simp [A, Matrix.det_fin_two]
        norm_num
    have hB : B ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_ofNat, map_div₀, map_neg, map_mul, Complex.conj_I, Matrix.vecMul, dotProduct] <;> ring_nf <;>
          simp [Complex.I_sq] <;> norm_num
      · simp [B, Matrix.det_fin_two]
        ring_nf
        simp [Complex.I_sq]
        norm_num
    let g : Fin 3 → SU2 := ![1, ⟨A, hA⟩, ⟨B, hB⟩]
    have hmem : ∀ p : Fin 2 × Fin 3, (g p.2 : Matrix (Fin 2) (Fin 2) ℂ) * E p.1 *
        star (g p.2 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Submodule.span ℂ (ops g) :=
      fun p => Submodule.subset_span ⟨p, rfl⟩
    have h00 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ∈ Submodule.span ℂ (ops g) := by
      have := hmem (0, 0)
      simpa [g, E] using this
    have h11 : Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) ∈ Submodule.span ℂ (ops g) := by
      have := hmem (1, 0)
      simpa [g, E] using this
    have hPA : A * E 0 * star A = !![9/25, 12/25; 12/25, 16/25] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.single_apply, map_ofNat, map_div₀, map_neg, map_mul, Complex.conj_I, Matrix.vecMul, dotProduct] <;>
        norm_num
    have hPB : B * E 0 * star B = !![9/25, -(12/25) * Complex.I; 12/25 * Complex.I, 16/25] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.single_apply, map_ofNat, map_div₀, map_neg, map_mul, Complex.conj_I, Matrix.vecMul, dotProduct] <;>
        ring_nf <;> (try simp only [Complex.I_sq]) <;> ring_nf
    have hA0 : (!![9/25, 12/25; 12/25, 16/25] : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Submodule.span ℂ (ops g) := by
      rw [← hPA]
      exact hmem (0, 1)
    have hB0 : (!![9/25, -(12/25) * Complex.I; 12/25 * Complex.I, 16/25] :
        Matrix (Fin 2) (Fin 2) ℂ) ∈ Submodule.span ℂ (ops g) := by
      rw [← hPB]
      exact hmem (0, 2)
    have h01 : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) ∈ Submodule.span ℂ (ops g) := by
      have key : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) =
          (25 / 24 : ℂ) • (!![9/25, 12/25; 12/25, 16/25] : Matrix (Fin 2) (Fin 2) ℂ)
          + (25 / 24 * Complex.I : ℂ) •
            (!![9/25, -(12/25) * Complex.I; 12/25 * Complex.I, 16/25] : Matrix (Fin 2) (Fin 2) ℂ)
          - ((9 / 24 : ℂ) + 9 / 24 * Complex.I) • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)
          - ((16 / 24 : ℂ) + 16 / 24 * Complex.I) • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply, Complex.ext_iff] <;> norm_num
      rw [key]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ hA0) (Submodule.smul_mem _ _ hB0)) (Submodule.smul_mem _ _ h00))
        (Submodule.smul_mem _ _ h11)
    have h10 : Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) ∈ Submodule.span ℂ (ops g) := by
      have key : Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) =
          (25 / 24 : ℂ) • (!![9/25, 12/25; 12/25, 16/25] : Matrix (Fin 2) (Fin 2) ℂ)
          - (25 / 24 * Complex.I : ℂ) •
            (!![9/25, -(12/25) * Complex.I; 12/25 * Complex.I, 16/25] : Matrix (Fin 2) (Fin 2) ℂ)
          - ((9 / 24 : ℂ) - 9 / 24 * Complex.I) • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)
          - ((16 / 24 : ℂ) - 16 / 24 * Complex.I) • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply, Complex.ext_iff] <;> norm_num
      rw [key]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ hA0) (Submodule.smul_mem _ _ hB0)) (Submodule.smul_mem _ _ h00))
        (Submodule.smul_mem _ _ h11)
    have htop : Submodule.span ℂ (ops g) = ⊤ := by
      rw [eq_top_iff]
      intro M _
      rw [Matrix.matrix_eq_sum_single M]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
      have hs : Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [hs]
      refine Submodule.smul_mem _ _ ?_
      fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · exact h10
      · exact h11
    refine ⟨g, ?_⟩
    rw [htop, finrank_top, Module.finrank_matrix]
    simp

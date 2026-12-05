import OMAStatements.S_mo_487238
import Mathlib

/-!
Weights of the cotangent fibre `(V ⧸ p)*`. `D H` is diagonal in the basis `b`, so each coordinate
functional is a weight vector: `coordᵢ ∘ D H = aᵢ(H) · coordᵢ`.
* If `f ≠ 0` on `V ⧸ p` is a weight vector of weight `μ`, then `f [bᵢ] ≠ 0` for some `i` with
  `aᵢₖ > 0`. Otherwise `f ∘ mkQ` vanishes on the basis, since `bᵢ ∈ p` when `aᵢₖ ≤ 0`.
  Evaluating at `bᵢ` gives `μ = -aᵢ`.
* Conversely, for `aᵢₖ > 0` the functional `coordᵢ` kills `p`. It descends to a nonzero weight
  vector of weight `-aᵢ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_487238.main := by
  intro n k I V _ _ b a D hD p hp μ
  have hcoordD : ∀ H x i, b.coord i (D H x) = OMA.S_mo_487238.evalRoot (a i) H * b.coord i x := by
    intro H x i
    have hc : (b.coord i).comp (D H) = OMA.S_mo_487238.evalRoot (a i) H • b.coord i := by
      apply b.ext
      intro j
      rw [LinearMap.comp_apply, hD, map_smul, LinearMap.smul_apply]
      simp only [Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    exact LinearMap.congr_fun hc x
  constructor
  · rintro ⟨f, hf0, hf⟩
    have hex : ∃ i, 0 < a i k ∧ f (p.mkQ (b i)) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hf0
      apply Submodule.linearMap_qext
      apply b.ext
      intro i
      by_cases hi : 0 < a i k
      · simpa using hcon i hi
      · have hbi : b i ∈ p := hp ▸ Submodule.subset_span ⟨i, not_lt.mp hi, rfl⟩
        simp [(Submodule.Quotient.mk_eq_zero p).mpr hbi]
    obtain ⟨i, hi, hfi⟩ := hex
    refine ⟨i, hi, fun H => ?_⟩
    have h1 := hf H (b i)
    rw [hD, map_smul, map_smul, smul_eq_mul] at h1
    apply mul_right_cancel₀ hfi
    linear_combination -h1
  · rintro ⟨i, hi, hμ⟩
    have hker : p ≤ LinearMap.ker (b.coord i) := by
      rw [hp, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      have hji : j ≠ i := fun h' => by subst h'; exact absurd hj (not_le.mpr hi)
      exact Finsupp.single_eq_of_ne (Ne.symm hji)
    refine ⟨p.liftQ (b.coord i) hker, fun h0 => ?_, fun H x => ?_⟩
    · have := LinearMap.congr_fun h0 (p.mkQ (b i))
      simp at this
    · simp only [Submodule.mkQ_apply, Submodule.liftQ_apply]
      rw [hcoordD, hμ]
      ring

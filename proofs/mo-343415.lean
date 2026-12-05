import OMAStatements.S_mo_343415
import Mathlib

open OMA.S_mo_343415

/-!
Hypercyclic vectors are cyclic, and both sets are large.
* `HC ⊆ C`: a dense orbit has dense span.
* Every orbit point `Tⁿ x₀` of a hypercyclic vector is hypercyclic. Its orbit is the original
  orbit minus finitely many points, still dense since `X` has no isolated points. So `HC` is
  dense, and hence so is `C`.
* Over a countable basis `B` (no empty members), `HC = ⋂_{U∈B} ⋃ₙ T⁻ⁿ U` and
  `C = ⋂_{U∈B} ⋃_c {x | ∑ cᵢ Tⁱ x ∈ U}`. Each inner union is open, so both sets are `Gδ`.
* `HC` is a dense `Gδ`, hence residual, and `C \ HC ⊆ HCᶜ` is meagre.
-/

theorem OMA.solution : type_of% @OMA.S_mo_343415.main := by
  intro 𝕜 X _ _ _ _ _ _ T hne
  obtain ⟨x0, hx0⟩ := hne
  have hsub : HC T ⊆ C T := fun x hx => Dense.mono Submodule.subset_span hx
  have hnb : ∀ x : X, Filter.NeBot (nhdsWithin x {x}ᶜ) := fun x => by
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    exact Module.punctured_nhds_neBot ℝ X x
  have hiter : ∀ n, T^[n] x0 ∈ HC T := by
    intro n
    have hsub' : orbit T x0 \ ((fun k : ℕ => T^[k] x0) '' Set.Iio n) ⊆ orbit T (T^[n] x0) := by
      rintro _ ⟨⟨k, rfl⟩, hk⟩
      have hkn : n ≤ k := by
        by_contra h
        exact hk ⟨k, Set.mem_Iio.mpr (not_le.mp h), rfl⟩
      refine ⟨k - n, ?_⟩
      show T^[k - n] (T^[n] x0) = T^[k] x0
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkn]
    exact (Dense.sdiff_finite hx0 ((Set.finite_Iio n).image _)).mono hsub'
  have hHCdense : Dense (HC T) := hx0.mono (by rintro _ ⟨n, rfl⟩; exact hiter n)
  obtain ⟨B, hBc, hB0, hB⟩ := TopologicalSpace.exists_countable_basis X
  haveI : Countable B := hBc.to_subtype
  have hne' : ∀ U : B, (U : Set X).Nonempty := fun U =>
    Set.nonempty_iff_ne_empty.mpr (fun he => hB0 (he ▸ U.2))
  have hHCGδ : IsGδ (HC T) := by
    have heq : HC T = ⋂ U : B, ⋃ n : ℕ, (T^[n]) ⁻¹' (U : Set X) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage]
      show Dense (orbit T x) ↔ _
      rw [hB.dense_iff]
      constructor
      · intro h U
        obtain ⟨_, hy, n, rfl⟩ := h U U.2 (hne' U)
        exact ⟨n, hy⟩
      · intro h o ho _
        obtain ⟨n, hn⟩ := h ⟨o, ho⟩
        exact ⟨_, hn, n, rfl⟩
    rw [heq]
    exact IsGδ.iInter_of_isOpen fun U =>
      isOpen_iUnion fun n => (hB.isOpen U.2).preimage (T.continuous.iterate n)
  have hCGδ : IsGδ (C T) := by
    have heq : C T = ⋂ U : B, ⋃ c : ℕ →₀ 𝕜,
        {x | (c.sum fun i a => a • T^[i] x) ∈ (U : Set X)} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_iUnion]
      show Dense ((Submodule.span 𝕜 (orbit T x) : Set X)) ↔ _
      rw [hB.dense_iff]
      constructor
      · intro h U
        obtain ⟨y, hyU, hy⟩ := h U U.2 (hne' U)
        obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (SetLike.mem_coe.mp hy)
        exact ⟨c, hyU⟩
      · intro h o ho _
        obtain ⟨c, hc⟩ := h ⟨o, ho⟩
        exact ⟨_, hc, SetLike.mem_coe.mpr (Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩)⟩
    rw [heq]
    refine IsGδ.iInter_of_isOpen fun U => isOpen_iUnion fun c => (hB.isOpen U.2).preimage ?_
    unfold Finsupp.sum
    exact continuous_finset_sum _ fun i _ => continuous_const.smul (T.continuous.iterate i)
  refine ⟨hsub, hHCdense.mono hsub, hCGδ, ?_⟩
  have hres : HC T ∈ residual X := residual_of_dense_Gδ hHCGδ hHCdense
  show (C T \ HC T)ᶜ ∈ residual X
  exact Filter.mem_of_superset hres (fun x hx hx' => hx'.2 hx)

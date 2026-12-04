import OMAStatements.S_mo_132867
import Mathlib

open scoped BigOperators
open MvPolynomial
open OMA.S_mo_132867

/-!
Redundancy test via the Rabinowitsch trick.
(1) If `p` vanishes on `V(S)`, the Nullstellensatz gives `p^k ∈ ⟨S⟩`; then with `u = y·p`,
`1 = u^k + (1 - u^k)` and `(1 - u) ∣ (1 - u^k)` put `1` in the auxiliary ideal. Conversely, if
`p(x) ≠ 0` at a zero `x` of `S`, evaluating at `(1/p(x), x)` kills every generator, so the ideal
is proper. (2) Equal zero loci is mutual containment, i.e. part (1) in both directions.
(3) `a = c = 1, b = 0` satisfies `ab + bc = 0` but not `a = -c`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_132867.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ n
    have P1 : ∀ (S : Set (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K),
        (∀ x : Fin n → K, (∀ f ∈ S, eval x f = 0) → eval x p = 0) ↔
          redundancyIdeal S p = ⊤ := by
      intro S p
      constructor
      · intro hvan
        have hrad : p ∈ (Ideal.span S).radical := by
          rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
          intro x hx
          have h := hvan x (fun f hf => by
            simpa [coe_aeval_eq_eval] using hx f (Ideal.subset_span hf))
          simpa [coe_aeval_eq_eval] using h
        obtain ⟨k, hk⟩ := hrad
        have hmap : rename (R := K) (some : Fin n → Option (Fin n)) (p ^ k) ∈
            redundancyIdeal S p := by
          have hle : Ideal.map (rename (R := K) (some : Fin n → Option (Fin n))) (Ideal.span S) ≤
              redundancyIdeal S p := by
            rw [Ideal.map_span, Ideal.span_le]
            rintro _ ⟨f, hf, rfl⟩
            exact Ideal.subset_span (Or.inl ⟨f, hf, rfl⟩)
          exact hle (Ideal.mem_map_of_mem _ hk)
        set u : MvPolynomial (Option (Fin n)) K := X none * rename some p with hu
        have hq : (1 : MvPolynomial (Option (Fin n)) K) - u ∈ redundancyIdeal S p :=
          Ideal.subset_span (Or.inr rfl)
        have hdvd : (1 - u) ∣ 1 - u ^ k := by simpa using sub_dvd_pow_sub_pow (1 : _) u k
        obtain ⟨c, hc⟩ := hdvd
        have h2 : (1 : MvPolynomial (Option (Fin n)) K) - u ^ k ∈ redundancyIdeal S p := by
          rw [hc]
          exact Ideal.mul_mem_right c _ hq
        have h3 : u ^ k ∈ redundancyIdeal S p := by
          rw [hu, mul_pow, ← map_pow]
          exact Ideal.mul_mem_left _ _ hmap
        rw [Ideal.eq_top_iff_one]
        have h4 := Ideal.add_mem _ h3 h2
        simpa using h4
      · intro hJ x hx
        by_contra hp
        let y : Option (Fin n) → K := fun o => Option.elim o (eval x p)⁻¹ x
        have hle : redundancyIdeal S p ≤ RingHom.ker (eval y) := by
          unfold redundancyIdeal
          rw [Ideal.span_le]
          rintro g (⟨f, hf, rfl⟩ | hg)
          · simp only [SetLike.mem_coe, RingHom.mem_ker, eval_rename]
            exact hx f hf
          · rw [Set.mem_singleton_iff] at hg
            subst hg
            simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, map_mul, eval_X,
              eval_rename]
            show 1 - (eval x p)⁻¹ * eval x p = 0
            rw [inv_mul_cancel₀ hp, sub_self]
        have h1 : (1 : MvPolynomial (Option (Fin n)) K) ∈ RingHom.ker (eval y) :=
          hle (hJ ▸ Submodule.mem_top)
        simp at h1
    exact P1
  · intro K _ _ n S T
    have P1 : ∀ (S : Set (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K),
        (∀ x : Fin n → K, (∀ f ∈ S, eval x f = 0) → eval x p = 0) ↔
          redundancyIdeal S p = ⊤ := by
      intro S p
      constructor
      · intro hvan
        have hrad : p ∈ (Ideal.span S).radical := by
          rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
          intro x hx
          have h := hvan x (fun f hf => by
            simpa [coe_aeval_eq_eval] using hx f (Ideal.subset_span hf))
          simpa [coe_aeval_eq_eval] using h
        obtain ⟨k, hk⟩ := hrad
        have hmap : rename (R := K) (some : Fin n → Option (Fin n)) (p ^ k) ∈
            redundancyIdeal S p := by
          have hle : Ideal.map (rename (R := K) (some : Fin n → Option (Fin n))) (Ideal.span S) ≤
              redundancyIdeal S p := by
            rw [Ideal.map_span, Ideal.span_le]
            rintro _ ⟨f, hf, rfl⟩
            exact Ideal.subset_span (Or.inl ⟨f, hf, rfl⟩)
          exact hle (Ideal.mem_map_of_mem _ hk)
        set u : MvPolynomial (Option (Fin n)) K := X none * rename some p with hu
        have hq : (1 : MvPolynomial (Option (Fin n)) K) - u ∈ redundancyIdeal S p :=
          Ideal.subset_span (Or.inr rfl)
        have hdvd : (1 - u) ∣ 1 - u ^ k := by simpa using sub_dvd_pow_sub_pow (1 : _) u k
        obtain ⟨c, hc⟩ := hdvd
        have h2 : (1 : MvPolynomial (Option (Fin n)) K) - u ^ k ∈ redundancyIdeal S p := by
          rw [hc]
          exact Ideal.mul_mem_right c _ hq
        have h3 : u ^ k ∈ redundancyIdeal S p := by
          rw [hu, mul_pow, ← map_pow]
          exact Ideal.mul_mem_left _ _ hmap
        rw [Ideal.eq_top_iff_one]
        have h4 := Ideal.add_mem _ h3 h2
        simpa using h4
      · intro hJ x hx
        by_contra hp
        let y : Option (Fin n) → K := fun o => Option.elim o (eval x p)⁻¹ x
        have hle : redundancyIdeal S p ≤ RingHom.ker (eval y) := by
          unfold redundancyIdeal
          rw [Ideal.span_le]
          rintro g (⟨f, hf, rfl⟩ | hg)
          · simp only [SetLike.mem_coe, RingHom.mem_ker, eval_rename]
            exact hx f hf
          · rw [Set.mem_singleton_iff] at hg
            subst hg
            simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, map_mul, eval_X,
              eval_rename]
            show 1 - (eval x p)⁻¹ * eval x p = 0
            rw [inv_mul_cancel₀ hp, sub_self]
        have h1 : (1 : MvPolynomial (Option (Fin n)) K) ∈ RingHom.ker (eval y) :=
          hle (hJ ▸ Submodule.mem_top)
        simp at h1
    have hz : ∀ (U : Set (MvPolynomial (Fin n) K)) (x : Fin n → K),
        x ∈ zeroLocus K (Ideal.span U) ↔ ∀ f ∈ U, eval x f = 0 := by
      intro U x
      constructor
      · intro h f hf
        simpa [coe_aeval_eq_eval] using h f (Ideal.subset_span hf)
      · intro h q hq
        have hle : Ideal.span U ≤ RingHom.ker (eval x) := by
          rw [Ideal.span_le]
          intro f hf
          simpa [RingHom.mem_ker] using h f hf
        simpa [coe_aeval_eq_eval, RingHom.mem_ker] using hle hq
    simp only [← P1]
    constructor
    · intro hEq
      constructor
      · intro p hp x hx
        have hxS : x ∈ zeroLocus K (Ideal.span (S : Set (MvPolynomial (Fin n) K))) := by
          rw [← hEq]
          exact (hz _ x).mpr hx
        exact (hz _ x).mp hxS p hp
      · intro p hp x hx
        have hxT : x ∈ zeroLocus K (Ideal.span (T : Set (MvPolynomial (Fin n) K))) := by
          rw [hEq]
          exact (hz _ x).mpr hx
        exact (hz _ x).mp hxT p hp
    · rintro ⟨h1, h2⟩
      ext x
      rw [hz, hz]
      exact ⟨fun hx p hp => h1 p hp x hx, fun hx p hp => h2 p hp x hx⟩
  · intro h
    have := h 1 0 1 (by ring)
    norm_num at this

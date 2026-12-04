import OMAStatements.S_mo_416549
import Mathlib

/-!
(→) In OnePoint ℕ the finite points are isolated and ∞ is not ({∞} open would make ℕ compact); transport along the homeomorphism. (←) Enumerate X \ {p} by ℕ and send ∞ to p. Continuity at ∞: an open U ∋ p has compact complement made of isolated points, hence finite, so cofinitely many n land in U. A continuous bijection from a compact space to a Hausdorff space is a homeomorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_416549.main := by
  intro X _ _ _ _ _
  -- in OnePoint ℕ exactly the finite points are isolated
  have key : ∀ y : OnePoint ℕ, IsOpen ({y} : Set (OnePoint ℕ)) ↔ y ≠ OnePoint.infty := by
    intro y
    induction y using OnePoint.rec with
    | infty =>
      simp only [ne_eq, not_true_eq_false, iff_false]
      intro h
      have h' := (OnePoint.isOpen_iff_of_mem (s := ({OnePoint.infty} : Set (OnePoint ℕ))) rfl).mp h
      have hc : IsCompact (Set.univ : Set ℕ) := by
        have := h'.2
        convert this using 1
        ext n; simp
      exact Set.infinite_univ (hc.finite_of_discrete)
    | coe n =>
      simp only [ne_eq, OnePoint.coe_ne_infty, not_false_eq_true, iff_true]
      have : ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) = (↑) '' ({n} : Set ℕ) := by simp
      rw [this, OnePoint.isOpen_image_coe]
      exact isOpen_discrete _
  constructor
  · rintro ⟨h⟩
    refine ⟨h.symm OnePoint.infty, fun x => ?_⟩
    rw [← h.isOpen_image, Set.image_singleton, key]
    exact not_congr h.eq_symm_apply.symm
  · rintro ⟨p, hp⟩
    have hinf : Infinite ({p}ᶜ : Set X) :=
      Set.infinite_coe_iff.mpr (Set.infinite_univ.diff (Set.finite_singleton p) |>.mono
        (fun x hx => by simpa using hx.2))
    have : Encodable ({p}ᶜ : Set X) := Encodable.ofCountable _
    have : Denumerable ({p}ᶜ : Set X) := Denumerable.ofEncodableOfInfinite _
    let e : ℕ ≃ ({p}ᶜ : Set X) := (Denumerable.eqv ({p}ᶜ : Set X)).symm
    let F : OnePoint ℕ → X := fun z => OnePoint.elim z p (fun n => (e n : X))
    have Finf : F OnePoint.infty = p := rfl
    have Fcoe : ∀ n : ℕ, F n = e n := fun n => rfl
    have hcont : Continuous F := by
      rw [OnePoint.continuous_iff_from_nat, Finf, ← Nat.cofinite_eq_atTop]
      rw [tendsto_nhds]
      intro U hU hpU
      have hK : IsCompact Uᶜ := hU.isClosed_compl.isCompact
      have hfin : (Uᶜ).Finite := by
        obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : (Uᶜ : Set X) => ({x.1} : Set X))
          (fun x => (hp x).mpr (fun h => x.2 (h ▸ hpU))) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩)
        refine (t.finite_toSet.image Subtype.val).subset fun x hx => ?_
        obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ht hx)
        rw [Set.mem_singleton_iff] at hxi
        exact ⟨i, hi, hxi.symm⟩
      rw [Filter.mem_cofinite]
      refine (hfin.preimage ((Subtype.val_injective.comp e.injective).injOn)).subset ?_
      intro n hn
      simpa [Fcoe] using hn
    have hbij : Function.Bijective F := by
      constructor
      · intro a b hab
        induction a using OnePoint.rec <;> induction b using OnePoint.rec
        · rfl
        · rename_i m; exfalso; have := (e m).2; simp only [Finf, Fcoe] at hab; exact this (hab ▸ rfl)
        · rename_i m; exfalso; have := (e m).2; simp only [Finf, Fcoe] at hab; exact this hab
        · rename_i m n; simp only [Fcoe] at hab
          exact congrArg _ (e.injective (Subtype.ext hab))
      · intro x
        by_cases hx : x = p
        · exact ⟨OnePoint.infty, by rw [Finf, hx]⟩
        · exact ⟨(e.symm ⟨x, hx⟩ : ℕ), by rw [Fcoe]; simp⟩
    exact ⟨(hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij)).symm⟩

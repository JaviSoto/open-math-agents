import OMAStatements.S_mo_410630
import Mathlib

/-!
All three alternatives fail.
* Q2 (uniqueness from A6): in ℚ take g₀ = g₁ = ½·id and gᵣ = 0 for r ≥ 2; A6 holds, but 1 = 1 + 0 is a second decomposition.
* Q4 and Q3 (with uniqueness): in ℚ × ℚ grade by the two coordinates. A6 and uniqueness hold, but 1 = (1, 1) is not of grade 0, and (0, 1) is a nonzero grade-1 element satisfying the A6.2 identities.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410630.main) := by
  -- sums of sequences supported on {0, 1}
  have key : ∀ (M : Type) [AddCommMonoid M] (f : ℕ → M), (∀ r, 2 ≤ r → f r = 0) →
      ∀ N, ∑ r ∈ Finset.range (N + 2), f r = f 0 + f 1 := by
    intro M _ f hf N
    induction N with
    | zero => simp [Finset.sum_range_succ]
    | succ N ih => rw [Finset.sum_range_succ, ih, hf (N + 2) (by omega), add_zero]
  -- Example 2: ℚ × ℚ graded by the two coordinates
  let g2 : ℕ → ℚ × ℚ →+ ℚ × ℚ := fun r =>
    AddMonoidHom.prodMap (AddMonoidHom.mulLeft (if r = 0 then (1 : ℚ) else 0))
      (AddMonoidHom.mulLeft (if r = 1 then (1 : ℚ) else 0))
  have g2_apply : ∀ r x, g2 r x =
      ((if r = 0 then (1 : ℚ) else 0) * x.1, (if r = 1 then (1 : ℚ) else 0) * x.2) := by
    intro r x; rfl
  have g2_zero : ∀ r x, 2 ≤ r → g2 r x = 0 := by
    intro r x hr
    rw [g2_apply, if_neg (by omega), if_neg (by omega)]
    simp
  have A6_2 : OMA.S_mo_410630.A6 (ℚ × ℚ) g2 := by
    refine ⟨fun A => ⟨2, fun r hr => g2_zero r A hr⟩, fun A N hN => ?_, fun lam hlam A r => ?_⟩
    · rcases N with _ | _ | N
      · have h0 := hN 0 (by omega); have h1 := hN 1 (by omega)
        rw [g2_apply] at h0 h1
        simp only [if_pos, if_neg, Prod.ext_iff] at h0 h1
        simp at h0 h1 ⊢
        exact Prod.ext h0 h1
      · have h1 := hN 1 (by omega)
        rw [g2_apply] at h1
        simp at h1
        simp [g2_apply, Prod.ext_iff, h1]
      · rw [key _ (fun r => g2 r A) (fun r hr => g2_zero r A hr), g2_apply, g2_apply]
        simp [Prod.ext_iff]
    · have h2 : lam.2 = 0 := by
        have := congrArg Prod.snd hlam
        rw [g2_apply] at this
        simp at this
        exact this.symm
      refine ⟨?_, mul_comm _ _⟩
      rw [g2_apply, g2_apply]
      simp only [Prod.fst_mul, Prod.snd_mul, Prod.ext_iff, Prod.mk_mul_mk, h2]
      constructor <;> ring
  have U_2 : OMA.S_mo_410630.Unique (ℚ × ℚ) g2 := by
    intro A N B hB hA r hr
    have hBz : ∀ s, 2 ≤ s → B s = 0 := by
      intro s hs; obtain ⟨x, hx⟩ := hB s; rw [← hx, g2_zero s x hs]
    have hB0 : (B 0).2 = 0 := by
      obtain ⟨x, hx⟩ := hB 0; rw [← hx, g2_apply]; simp
    have hB1 : (B 1).1 = 0 := by
      obtain ⟨x, hx⟩ := hB 1; rw [← hx, g2_apply]; simp
    rcases N with _ | _ | N
    · omega
    · have hr0 : r = 0 := by omega
      subst hr0
      rw [Finset.sum_range_one] at hA
      rw [hA, g2_apply]
      simp [Prod.ext_iff, hB0]
    · rw [key _ B hBz] at hA
      rw [hA, g2_apply]
      rcases (by omega : r = 0 ∨ r = 1 ∨ 2 ≤ r) with h | h | h
      · subst h; simp [Prod.ext_iff, hB0, hB1]
      · subst h; simp [Prod.ext_iff, hB0, hB1]
      · rw [hBz r h, if_neg (by omega), if_neg (by omega)]; simp; rfl
  intro h
  rcases h with h1 | h2 | h3
  · -- Example 1: ℚ with g₀ = g₁ = ½·id
    let g1 : ℕ → ℚ →+ ℚ := fun r => AddMonoidHom.mulLeft (if r < 2 then (1 / 2 : ℚ) else 0)
    have g1_apply : ∀ r x, g1 r x = (if r < 2 then (1 / 2 : ℚ) else 0) * x := by
      intro r x; rfl
    have hA6 : OMA.S_mo_410630.A6 ℚ g1 := by
      refine ⟨fun A => ⟨2, fun r hr => by rw [g1_apply, if_neg (by omega)]; simp⟩,
        fun A N hN => ?_, fun lam hlam A r => ?_⟩
      · rcases N with _ | _ | N
        · have := hN 0 (by omega); rw [g1_apply] at this; simp at this; simp [this]
        · have := hN 1 (by omega); rw [g1_apply] at this; simp at this
          simp [this, g1_apply]
        · rw [key _ (fun r => g1 r A) (fun r hr => by
            show g1 r A = 0; rw [g1_apply, if_neg (by omega)]; simp), g1_apply, g1_apply]
          simp; ring
      · have : lam = 0 := by rw [g1_apply] at hlam; simp at hlam; linarith
        subst this; simp
    have := h1 ℚ g1 hA6 1 2 (fun r => if r = 0 then 1 else 0)
      (fun r => by
        by_cases hr : r = 0
        · subst hr; exact ⟨2, by rw [g1_apply]; norm_num⟩
        · exact ⟨0, by rw [map_zero, if_neg hr]⟩)
      (by simp [Finset.sum_range_succ]) 0 (by norm_num)
    rw [g1_apply] at this
    norm_num at this
  · obtain ⟨x, hx⟩ := h2 (ℚ × ℚ) g2 A6_2 U_2
    have := congrArg Prod.snd hx
    rw [g2_apply] at this
    simp at this
  · have := h3 (ℚ × ℚ) g2 A6_2 U_2 1 one_ne_zero (0, 1) ⟨(0, 1), by rw [g2_apply]; simp⟩
      (fun A s => by
        refine ⟨?_, mul_comm _ _⟩
        rw [g2_apply, g2_apply]
        simp only [Prod.ext_iff, Prod.mk_mul_mk, Prod.fst_mul, Prod.snd_mul]
        constructor <;> ring)
    simp [Prod.ext_iff] at this

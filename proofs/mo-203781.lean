import OMAStatements.S_mo_203781
import Mathlib

open OMA.S_mo_203781

/-!
Frame transitions after base change, and involution-symmetric refinements.
(1) If `F i * g i j = F j`, then `(p (F i) * a i) * b = p (F j) * a j` iff
`b = (a i)⁻¹ * p (g i j) * a j` (cancellation in a group), and `g i j * g j k = g i k`
(cancel `F i`) gives the cocycle law for `t`. (2) `GeneralLinearGroup.map s` is a homomorphism
acting entrywise, so (1) applies, and conjugation by `a⁻¹` realizes the change of frame.
(3) `V (i, j) = U i ∩ σ⁻¹ (U j)` is open, refines `U`, covers `X`, and `σ⁻¹ V (i, j) = V (j, i)`
because `σ` is an involution.
-/

theorem OMA.solution : type_of% @OMA.S_mo_203781.main := by
  refine ⟨fun {G H} _ _ p => ?_, fun {R S} _ _ {n} _ _ s => ?_, ?_⟩
  · unfold FrameRule
    intro ι F a g hg
    dsimp only
    refine ⟨fun i j b => ?_, fun i j k => ?_⟩
    · rw [← hg i j, map_mul]
      constructor
      · intro h
        calc b = (a i)⁻¹ * (p (F i))⁻¹ * (p (F i) * a i * b) := by group
          _ = (a i)⁻¹ * (p (F i))⁻¹ * (p (F i) * p (g i j) * a j) := by rw [h]
          _ = (a i)⁻¹ * p (g i j) * a j := by group
      · rintro rfl
        group
    · have hc : g i j * g j k = g i k :=
        mul_left_cancel (a := F i) (by rw [← mul_assoc, hg i j, hg j k, hg i k])
      rw [← hc, map_mul]
      group
  · refine ⟨Matrix.GeneralLinearGroup.map s, ?_, fun g i j => rfl,
      fun a => ⟨MulAut.conj a⁻¹, fun g => by simp [MulAut.conj_apply]⟩⟩
    unfold FrameRule
    set p := Matrix.GeneralLinearGroup.map (n := n) s
    intro ι F a g hg
    dsimp only
    refine ⟨fun i j b => ?_, fun i j k => ?_⟩
    · rw [← hg i j, map_mul]
      constructor
      · intro h
        calc b = (a i)⁻¹ * (p (F i))⁻¹ * (p (F i) * a i * b) := by group
          _ = (a i)⁻¹ * (p (F i))⁻¹ * (p (F i) * p (g i j) * a j) := by rw [h]
          _ = (a i)⁻¹ * p (g i j) * a j := by group
      · rintro rfl
        group
    · have hc : g i j * g j k = g i k :=
        mul_left_cancel (a := F i) (by rw [← mul_assoc, hg i j, hg j k, hg i k])
      rw [← hc, map_mul]
      group
  · intro X ι _ σ hσ hinv U hU hcov
    refine ⟨fun q => U q.1 ∩ σ ⁻¹' U q.2,
      fun q => ⟨(hU q.1).inter ((hU q.2).preimage hσ), Set.inter_subset_left⟩,
      fun x => ?_, fun q => ?_⟩
    · obtain ⟨i, hi⟩ := hcov x
      obtain ⟨j, hj⟩ := hcov (σ x)
      exact ⟨(i, j), hi, hj⟩
    · ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, Prod.fst_swap, Prod.snd_swap, hinv x]
      exact and_comm

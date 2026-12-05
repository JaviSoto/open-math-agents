import OMAStatements.S_mo_270727
import Mathlib

open MeasureTheory
open scoped Pointwise
open OMA.S_mo_270727

/-!
For `x ↦ e + c • x`, Lebesgue measure scales by `|c|^(d+1)`: write the image as a translate
of `c • T` (`Measure.addHaar_smul`, translation invariance). The preimage under
`a x = b + √δ • x` is the image under the inverse affine map, with factor `(√δ)^{-(d+1)}`.
The superlevel set `{y ∈ a '' Q | t < ‖f y‖}` is the image of `{x ∈ Q | t < ‖f (a x)‖}`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_270727.main := by
  intro d δ hδ b S Q f t a J
  have hc : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hfin : Module.finrank ℝ (Space d) = d + 1 := by simp [Space]
  have himg : ∀ (c : ℝ) (e : Space d) (T : Set (Space d)),
      volume ((fun x : Space d => e + c • x) '' T) = ENNReal.ofReal (|c| ^ (d + 1)) * volume T := by
    intro c e T
    have : (fun x : Space d => e + c • x) '' T = (fun x => e + x) '' (c • T) := by
      rw [← Set.image_smul, Set.image_image]
    rw [this, Set.image_add_left, measure_preimage_add, Measure.addHaar_smul, hfin, abs_pow]
  have ha_bij : Function.Bijective a := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨(Real.sqrt δ)⁻¹ • (y - b), ?_⟩⟩
    · have h1 : Real.sqrt δ • x = Real.sqrt δ • y := add_left_cancel hxy
      exact smul_right_injective _ hc.ne' h1
    · simp only [a, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]; abel
  refine ⟨?_, ?_, ?_⟩
  · rw [himg, abs_of_pos hc]
  · have hpre : a ⁻¹' S = (fun x : Space d => (-(Real.sqrt δ)⁻¹ • b) + (Real.sqrt δ)⁻¹ • x) '' S := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, a]
      constructor
      · intro hx
        refine ⟨b + Real.sqrt δ • x, hx, ?_⟩
        rw [smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, neg_smul]; abel
      · rintro ⟨y, hy, rfl⟩
        convert hy using 1
        simp only [smul_add, smul_smul, smul_neg, mul_inv_cancel₀ hc.ne', one_smul, neg_smul]
        abel
    rw [hpre, himg, abs_inv, abs_of_pos hc, inv_pow]
  · have hset : {y ∈ a '' Q | t < ‖f y‖} = a '' {x ∈ Q | t < ‖f (a x)‖} := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, hy⟩
    rw [hset]
    show volume ((fun x : Space d => b + Real.sqrt δ • x) '' _) = _
    rw [himg, abs_of_pos hc]

import OMAStatements.S_mo_445912
import Mathlib

open scoped InnerProductSpace

/-!
Symmetry gives a⟪x,y⟫ - b‖y‖² = a⟪x,y⟫ + b‖x‖², so b(‖x‖² + ‖y‖²) = 0 and b = 0 unless x = y = 0; then a nonzero component is an eigenvector, and conversely (v, 0) solves the system.
-/

theorem OMA.solution : type_of% @OMA.S_mo_445912.main := by
  intro V _ _ T hT
  have p1 : ∀ (a b : ℝ) (x y : V), T x = a • x - b • y → T y = a • y + b • x →
      (x, y) ≠ (0, 0) → b = 0 := by
    intro a b x y hx hy hne
    have h := hT x y
    rw [hx, hy] at h
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at h
    have hs : b * (‖x‖ ^ 2 + ‖y‖ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hs with hb | hn
    · exact hb
    · exfalso
      apply hne
      have hx0 : ‖x‖ = 0 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖, norm_nonneg x]
      have hy0 : ‖y‖ = 0 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖, norm_nonneg y]
      simp [norm_eq_zero.mp hx0, norm_eq_zero.mp hy0]
  refine ⟨p1, fun a b => ⟨?_, ?_⟩⟩
  · rintro ⟨x, y, hne, hx, hy⟩
    have hb := p1 a b x y hx hy hne
    subst hb
    simp only [zero_smul, sub_zero, add_zero] at hx hy
    refine ⟨rfl, ?_⟩
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨y, fun h => hne (by simp [h]), hy⟩
    · exact ⟨x, hx0, hx⟩
  · rintro ⟨rfl, v, hv, hTv⟩
    exact ⟨v, 0, by simp [hv], by simp [hTv], by simp⟩

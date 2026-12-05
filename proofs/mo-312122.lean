import OMAStatements.S_mo_312122
import Mathlib

open MeasureTheory Set
open OMA.S_mo_312122

/-!
Lower bound for the bottom of the Dirichlet form. For a test function `u`, the weight
`g = ‖Du‖²` is continuous with compact support, hence integrable on the ball, and `a * g` is
integrable since `a` is a.e. bounded there. Then `energy a u ≥ m ∫ g = m · energy 1 u ≥ m / C`
by `a ≥ m` and the Poincaré hypothesis `1 ≤ C · energy 1 u`. Taking the infimum over the
nonempty set of test energies (`le_csInf`) gives `m / C ≤ bottom a`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_312122.main := by
  intro d _ a m M C hm hC ha hbd hP hex
  have hmC : 0 < m / C := div_pos hm hC
  refine ⟨hmC, ?_⟩
  have key : ∀ u, Test u → m / C ≤ energy a u := by
    intro u hu
    have hP1 := hP u hu
    obtain ⟨hsmooth, hcs, -, -⟩ := hu
    set g : Space d → ℝ := fun x => ‖fderiv ℝ u x‖ ^ 2 with hg
    have hgc : Continuous g := ((hsmooth.continuous_fderiv (by simp)).norm.pow 2)
    have hgs : HasCompactSupport g := by
      have := (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L => ‖L‖ ^ 2) (by simp)
      exact this
    have hgi : IntegrableOn g (Ball d) := (hgc.integrable_of_hasCompactSupport hgs).integrableOn
    have hagi : IntegrableOn (fun x => a x * g x) (Ball d) := by
      refine hgi.bdd_mul (c := max |m| |M|) ha.aestronglyMeasurable ?_
      filter_upwards [hbd] with x hx
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have := le_abs_self m; have := le_max_left |m| |M|; linarith [hx.1]
      · have := le_abs_self M; have := le_max_right |m| |M|; linarith [hx.2]
    have hE1 : energy (fun _ : Space d => 1) u = ∫ x in Ball d, g x := by
      simp [energy, hg]
    have hmono : m * ∫ x in Ball d, g x ≤ energy a u := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hgi.const_mul m) hagi ?_
      filter_upwards [hbd] with x hx
      exact mul_le_mul_of_nonneg_right hx.1 (by positivity)
    rw [hE1] at hP1
    calc m / C ≤ m * ∫ x in Ball d, g x := by
          rw [div_le_iff₀ hC]
          nlinarith
      _ ≤ energy a u := hmono
  obtain ⟨u0, hu0⟩ := hex
  exact le_csInf ⟨energy a u0, u0, hu0, rfl⟩ (by rintro r ⟨u, hu, rfl⟩; exact key u hu)

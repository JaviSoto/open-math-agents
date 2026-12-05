import OMAStatements.S_mo_106407
import Mathlib

open MeasureTheory

/-!
The unrestricted Neumann existence claim is false. Take `f ≡ 1`, which is integrable on the
unit disk (finite measure). Testing the weak Neumann equation with the constant function
`φ ≡ 1` (which is allowed, since boundary values are not restricted) makes the left side
`∫ fderiv φ (g x) = 0`, while the right side is `∫_disk 1 = volume(disk) > 0`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106407.main) := by
  intro h
  have hfin : volume OMA.S_mo_106407.disk ≠ ⊤ := measure_ball_lt_top.ne
  have hpos : volume OMA.S_mo_106407.disk ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : OMA.S_mo_106407.Plane) one_pos).ne'
  obtain ⟨u, g, -, hN⟩ := h (fun _ => 1) (integrableOn_const hfin)
  have := hN (fun _ => 1) contDiff_const
  simp at this
  exact absurd (ENNReal.toReal_eq_zero_iff _ |>.mp (by simpa [Measure.real] using this.symm)) (by tauto)

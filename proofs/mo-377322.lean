import OMAStatements.S_mo_377322
import Mathlib

open MulOpposite
open OMA.S_mo_377322

/-!
Bimodule maps out of the regular bimodule correspond to central points.
A map `f` is determined by `f 1`, which is central since `r • f 1 = f r = op r • f 1`.
Conversely a central point `m` gives `r ↦ r • m`, which respects both actions by
`mul_smul` and `SMulCommClass`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_377322.main := by
  intro R M _ _ _ _ _
  let toPt : RegularBimoduleMaps R M → CentralPoints R M := fun f =>
    ⟨f.1 1, fun r => by
      have h1 := f.2.1 r 1
      have h2 := f.2.2 1 r
      rw [mul_one] at h1
      rw [one_mul] at h2
      rw [← h1, h2]⟩
  let toMap : CentralPoints R M → RegularBimoduleMaps R M := fun m =>
    ⟨{ toFun := fun r => r • m.1
       map_zero' := zero_smul R m.1
       map_add' := fun a b => add_smul a b m.1 },
     fun a b => by
       show (a * b) • m.1 = a • (b • m.1)
       rw [mul_smul],
     fun a b => by
       show (a * b) • m.1 = MulOpposite.op b • (a • m.1)
       rw [mul_smul, m.2 b, smul_comm]⟩
  refine ⟨⟨toPt, toMap, fun f => ?_, fun m => ?_⟩, fun f => rfl⟩
  · apply Subtype.ext
    apply AddMonoidHom.ext
    intro r
    show r • f.1 1 = f.1 r
    rw [← f.2.1 r 1, mul_one]
  · apply Subtype.ext
    show (1 : R) • m.1 = m.1
    rw [one_smul]

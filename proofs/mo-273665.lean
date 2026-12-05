import OMAStatements.S_mo_273665
import Mathlib

/-!
If every object is injective, the right derived functors are values of `F`.
In degree `0`, `R⁰F ≅ F` for left exact `F` (`Functor.rightDerivedZeroIsoSelf`).
In degree `n + 1`, `Rⁿ⁺¹F(M) = 0` because `M` is injective, and an additive functor sends a
zero object `Z` to a zero object, so `Rⁿ⁺¹F(M) ≅ F(Z)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_273665.main := by
  intro A B _ _ _ _ _ _ F _ _ M i
  rcases i with _ | n
  · exact ⟨M, ⟨(F.rightDerivedZeroIsoSelf).app M⟩⟩
  · obtain ⟨Z, hZ⟩ := CategoryTheory.Limits.HasZeroObject.zero (C := A)
    exact ⟨Z, ⟨CategoryTheory.Limits.IsZero.iso
      (F.isZero_rightDerived_obj_injective_succ n M) (F.map_isZero hZ)⟩⟩

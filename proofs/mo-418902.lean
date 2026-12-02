import OMAStatements.S_mo_418902
import Mathlib

/-!
In finite dimension every linear subspace is closed (`Submodule.closed_of_finiteDimensional`), so the two irreducibility notions quantify over the same subspaces.
-/

theorem OMA.solution : type_of% @OMA.S_mo_418902.main := by
  intro G V _ _ _ _ rho
  constructor
  · intro h W _ hW
    exact h W hW
  · intro h W hW
    exact h W (Submodule.closed_of_finiteDimensional W) hW

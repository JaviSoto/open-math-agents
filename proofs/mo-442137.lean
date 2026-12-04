import OMAStatements.S_mo_442137
import Mathlib

open CategoryTheory
open OMA.S_mo_442137

/-!
Existential image ⊣ preimage ⊣ universal image, as adjunctions of poset categories.
Both are Galois connections in Mathlib (`Set.image_preimage`, `Set.preimage_kernImage`),
and `GaloisConnection.adjunction` turns a Galois connection into an adjunction between the
associated functors; `allImage f` is `Set.kernImage f`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_442137.main := by
  intro _ _ f
  exact ⟨⟨(Set.image_preimage (f := f)).adjunction⟩, ⟨(Set.preimage_kernImage (f := f)).adjunction⟩⟩

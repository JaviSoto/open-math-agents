import OMAStatements.S_mo_429191
import Mathlib

open CategoryTheory
universe v u

/-!
A sieve on X is determined by its set of arrows, a subset of Σ Y, (Y ⟶ X), which is 𝒰-small since C is small and its hom types live in Type v; so Sieve X injects into a small type.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429191.main := by
  intro C _ _ X
  let F : Sieve X → Set (Σ Y : C, Y ⟶ X) := fun S => {p | S.arrows p.2}
  have hinj : Function.Injective F := by
    intro S T h
    ext Y f
    have := congrArg (fun s => (⟨Y, f⟩ : Σ Y : C, Y ⟶ X) ∈ s) h
    simpa [F] using this
  exact small_of_injective hinj

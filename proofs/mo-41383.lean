import OMAStatements.S_mo_41383
import Mathlib

open CategoryTheory

/-!
Componentwise morphisms `f a ⟶ g a` do not make the induced categories equivalent.
In the preorder `Fin 3`, take `A = Bool`, `f` constantly `0` and `g` sending `true ↦ 1`,
`false ↦ 2`; the morphisms `0 ⟶ 1`, `0 ⟶ 2` exist. In the category induced by `f` every pair
of objects is connected (all are `0`), so an equivalence would transport a morphism
`false ⟶ true` into the category induced by `g` (via the counit), giving `2 ≤ 1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41383.main) := by
  intro h
  let g : Bool → Fin 3 := fun b => if b then 1 else 2
  obtain ⟨e⟩ := h (Fin 3) Bool (fun _ => 0) g
    (fun b => CategoryTheory.homOfLE (by cases b <;> decide))
  let x : CategoryTheory.InducedCategory (Fin 3) g := false
  let y : CategoryTheory.InducedCategory (Fin 3) g := true
  let m : e.inverse.obj x ⟶ e.inverse.obj y :=
    CategoryTheory.InducedCategory.homMk (CategoryTheory.homOfLE le_rfl)
  let k : x ⟶ y := e.counitIso.inv.app x ≫ e.functor.map m ≫ e.counitIso.hom.app y
  have hle : g false ≤ g true := CategoryTheory.leOfHom k.hom
  exact absurd hle (by decide)

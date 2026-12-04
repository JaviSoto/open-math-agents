import OMAStatements.S_mo_462945
import Mathlib

open OMA.S_mo_462945

/-!
Operations on models with commuting inputs are represented by unary free-model elements.
Evaluation `eval t` is natural in model homomorphisms (both sides are homomorphisms out of the free
model on one generator that agree on the generator). Every operation `η` with `η(gen 0) = t` equals
`eval t` by naturality, giving uniqueness and the (←) direction; for (→), `eval t` commutes with each
operation symbol because it does so on the free model of the matching arity and homomorphisms out of
that model reach every tuple.
-/

theorem OMA.solution : type_of% @OMA.S_mo_462945.main := by
  intro S arity n valid F t
  have nat : ∀ (X Y : Model arity n) (hX : valid X) (hY : valid Y) (ψ : Hom X Y)
      (y : X.carrier), eval (F 1) t Y hY (ψ.map y) = ψ.map (eval (F 1) t X hX y) := by
    intro X Y hX hY ψ y
    unfold eval
    let C : Hom (F 1).model Y :=
      ⟨fun z => ψ.map (((F 1).lift X hX (fun _ => y)).map z),
        fun s x => by simp only [Hom.op], fun i x => by simp only [Hom.input]⟩
    have hC : C = (F 1).lift Y hY (fun _ => ψ.map y) :=
      (F 1).lift_unique Y hY _ C (fun j => by simp only [C, (F 1).lift_gen])
    rw [← hC]
  have hid : eval (F 1) t (F 1).model (F 1).isValid ((F 1).gen 0) = t := by
    unfold eval
    have h : (⟨id, fun _ _ => rfl, fun _ _ => rfl⟩ : Hom (F 1).model (F 1).model) =
        (F 1).lift _ (F 1).isValid (fun _ => (F 1).gen 0) :=
      (F 1).lift_unique _ _ _ _ (fun j => by rw [Subsingleton.elim j 0]; rfl)
    rw [← h]
    rfl
  have hrep : ∀ (η : Operation valid), η.apply (F 1).model (F 1).isValid ((F 1).gen 0) = t →
      ∀ X h x, η.apply X h x = eval (F 1) t X h x := by
    intro η hη X h x
    unfold eval
    rw [← hη, η.natural (F 1).model X (F 1).isValid h, (F 1).lift_gen]
  constructor
  · intro hs
    refine ⟨⟨fun X h x => eval (F 1) t X h x, ?_, ?_⟩, hid, ?_⟩
    · intro X h s x
      show eval (F 1) t X h (X.op s x) = X.op s (fun j => eval (F 1) t X h (x j))
      have hsA : eval (F 1) t (F (arity s)).model (F (arity s)).isValid
          ((F (arity s)).model.op s (F (arity s)).gen) =
          (F (arity s)).model.op s
            (fun j => eval (F 1) t (F (arity s)).model (F (arity s)).isValid
              ((F (arity s)).gen j)) := hs s
      have h1 : ((F (arity s)).lift X h x).map ((F (arity s)).model.op s (F (arity s)).gen) =
          X.op s x := by
        rw [Hom.op]
        congr 1
        funext j
        exact (F (arity s)).lift_gen X h x j
      rw [← h1, nat (F (arity s)).model X (F (arity s)).isValid h, hsA, Hom.op]
      congr 1
      funext j
      rw [← nat (F (arity s)).model X (F (arity s)).isValid h, (F (arity s)).lift_gen]
    · intro X Y hX hY φ x
      exact (nat X Y hX hY φ x).symm
    · intro η hη
      have key := hrep η hη
      cases η with
      | mk app pres natu =>
        congr 1
        funext X h x
        exact key X h x
  · rintro ⟨η, hη, -⟩ s
    simp only [← hrep η hη]
    exact η.preserves _ _ s _

import OMAStatements.S_mo_459416
import Mathlib

open CategoryTheory
open OMA.S_mo_459416

/-!
Pasten Lemma 5.2: α-derivations form a functor on A-modules.
`Der(A,α)(U)` is the A-submodule of `A → U` cut out by `D (α r) = 0` and the Leibniz rule
(closed under addition and scalars because `A` is commutative). A module map `f` acts by
post-composition, which preserves both conditions; functoriality holds definitionally, and the
inclusion of the submodule gives the injective natural map `ι` with range exactly the α-derivations.
-/

theorem OMA.solution : type_of% @OMA.S_mo_459416.main := by
  intro A _ R _ α
  let derSub : ∀ U : ModuleCat A, Submodule A (A → U) := fun U =>
    { carrier := {D | IsAlphaDer α D}
      add_mem' := by
        intro D E hD hE
        simp only [Set.mem_setOf_eq, IsAlphaDer] at hD hE ⊢
        refine And.intro (fun r => ?_) (fun a b => ?_)
        · simp [hD.1 r, hE.1 r]
        · simp only [Pi.add_apply, hD.2, hE.2, smul_add]
          abel
      zero_mem' := by
        simp only [Set.mem_setOf_eq, IsAlphaDer]
        exact And.intro (fun r => rfl) (fun a b => by simp)
      smul_mem' := by
        intro c D hD
        simp only [Set.mem_setOf_eq, IsAlphaDer] at hD ⊢
        refine And.intro (fun r => ?_) (fun a b => ?_)
        · simp [hD.1 r]
        · simp only [Pi.smul_apply, hD.2, smul_add]
          rw [smul_comm c a, smul_comm c b] }
  have hmap : ∀ {U V : ModuleCat A} (f : U ⟶ V) (D : derSub U),
      f.hom ∘ (D : A → U) ∈ derSub V := by
    intro U V f D
    have hD : IsAlphaDer α (D : A → U) := D.2
    show IsAlphaDer α (f.hom ∘ (D : A → U))
    simp only [IsAlphaDer] at hD ⊢
    refine And.intro (fun r => ?_) (fun a b => ?_)
    · simp [hD.1 r]
    · simp [hD.2 a b]
  let F : ModuleCat A ⥤ ModuleCat A :=
    { obj := fun U => ModuleCat.of A (derSub U)
      map := fun {U V} f => ModuleCat.ofHom
        { toFun := fun D => ⟨f.hom ∘ (D : A → U), hmap f D⟩
          map_add' := fun D E => by
            apply Subtype.ext
            funext a
            simp
          map_smul' := fun c D => by
            apply Subtype.ext
            funext a
            simp }
      map_id := fun U => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro D
        rfl
      map_comp := fun f g => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro D
        rfl }
  refine ⟨F, fun U => (derSub U).subtype, fun U => Subtype.val_injective, fun U => ?_,
    fun U V f x => rfl⟩
  ext D
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2
  · intro hD
    exact ⟨⟨D, hD⟩, rfl⟩

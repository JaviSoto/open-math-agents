import OMAStatements.S_mo_11647
import Mathlib

open OMA.S_mo_11647

/-!
Equality v = a is expressed as v < a + 1 ∧ ¬ v < a; a finite set (or finite relation) is the finite disjunction of these equalities; x < n is a single atom, and a relation on Fin n is the finite set of its value pairs.
-/

theorem OMA.solution : type_of% @OMA.S_mo_11647.main := by
  -- `v = a` is expressible as `v < a + 1 ∧ ¬ v < a`
  have heq : ∀ {V : Type} (v : V) (a : ℕ) (f : V → ℕ),
      (Formula.conj (.ltNum v (a + 1)) (.neg (.ltNum v a))).Holds f ↔ f v = a := by
    intro V v a f
    simp only [Formula.Holds]
    omega
  -- finite disjunctions
  have hor : ∀ {V α : Type} (l : List α) (g : α → Formula V) (f : V → ℕ),
      (l.foldr (fun a acc => Formula.disj (g a) acc) .falsum).Holds f ↔ ∃ a ∈ l, (g a).Holds f := by
    intro V α l g f
    induction l with
    | nil => simp [Formula.Holds]
    | cons a l ih => simp [List.foldr, Formula.Holds, ih]
  have part2 : ∀ E : Finset (ℕ × ℕ), ∃ q : Formula Bool,
      ∀ x y, q.Holds (two x y) ↔ (x, y) ∈ E := by
    intro E
    refine ⟨E.toList.foldr (fun p acc => Formula.disj
      (Formula.conj (Formula.conj (.ltNum false (p.1 + 1)) (.neg (.ltNum false p.1)))
        (Formula.conj (.ltNum true (p.2 + 1)) (.neg (.ltNum true p.2)))) acc) .falsum,
      fun x y => ?_⟩
    rw [hor]
    constructor
    · rintro ⟨p, hp, h⟩
      simp only [Formula.Holds, two] at h
      have h1 : x = p.1 := by omega
      have h2 : y = p.2 := by omega
      rw [Finset.mem_toList] at hp
      rw [show (x, y) = p from Prod.ext h1 h2]
      exact hp
    · intro h
      refine ⟨(x, y), Finset.mem_toList.mpr h, ?_⟩
      simp only [Formula.Holds, two]
      omega
  refine ⟨fun A => ?_, part2, fun n R => ?_⟩
  · refine ⟨A.toList.foldr (fun a acc =>
      Formula.disj (Formula.conj (.ltNum () (a + 1)) (.neg (.ltNum () a))) acc) .falsum,
      fun x => ?_⟩
    rw [hor]
    constructor
    · rintro ⟨a, ha, h⟩
      rw [heq] at h
      simp only [one] at h
      rw [h]
      exact Finset.mem_toList.mp ha
    · intro h
      exact ⟨x, Finset.mem_toList.mpr h, by rw [heq]; rfl⟩
  · classical
    obtain ⟨q, hq⟩ := part2 (((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => R p.1 p.2)).image (fun p => (p.1.val, p.2.val)))
    refine ⟨.ltNum () n, q, fun x => by simp [Formula.Holds, one], fun i j => ?_⟩
    rw [hq]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
      Prod.exists]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      rw [← Fin.ext ha, ← Fin.ext hb]
      exact hab
    · intro h
      exact ⟨i, j, h, rfl, rfl⟩

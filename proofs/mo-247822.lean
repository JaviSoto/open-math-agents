import OMAStatements.S_mo_247822
import Mathlib

/-!
If S has two elements, Cantor gives #X(n+1) < #S ^ #X(n+1) = #X n, an infinite descending chain of cardinals. Conversely, for empty S alternate empty and one-point types, and for a singleton S take PUnit everywhere.
-/

theorem OMA.solution : type_of% @OMA.S_mo_247822.main := by
  intro S
  constructor
  · rintro ⟨X, hX⟩
    by_contra hS
    rw [not_subsingleton_iff_nontrivial] at hS
    have h1 : (1 : Cardinal) < Cardinal.mk S := Cardinal.one_lt_iff_nontrivial.mpr hS
    have key : ∀ n, Cardinal.mk (X (n + 1)) < Cardinal.mk (X n) := by
      intro n
      obtain ⟨e⟩ := hX n
      rw [Cardinal.mk_congr e, ← Cardinal.power_def]
      exact Cardinal.cantor' _ h1
    obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ (r := (· < ·)) (fun n => Cardinal.mk (X n))
    exact hn (key n)
  · intro hS
    rcases isEmpty_or_nonempty S with hE | hN
    · refine ⟨fun n => ULift (Fin ((n + 1) % 2)), fun n => ?_⟩
      rw [← Cardinal.eq, ← Cardinal.power_def, Cardinal.mk_eq_zero S]
      simp only [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have e1 : (n + 1) % 2 = 1 := by omega
        have e2 : (n + 1 + 1) % 2 = 0 := by omega
        rw [e1, e2]
        simp
      · have e1 : (n + 1) % 2 = 0 := by omega
        have e2 : (n + 1 + 1) % 2 = 1 := by omega
        rw [e1, e2]
        simp
    · have : Unique S := uniqueOfSubsingleton (Classical.choice hN)
      exact ⟨fun _ => PUnit, fun _ => ⟨Equiv.ofUnique _ _⟩⟩

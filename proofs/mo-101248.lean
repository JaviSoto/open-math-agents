import OMAStatements.S_mo_101248
import Mathlib

open Polynomial

/-!
The statement fails over the finite field `ZMod 2`.
`J = (X² + X)` is invariant under every translation `X ↦ X + a` (`a ∈ {0, 1}`), since
`(X + 1)² + (X + 1) = X² + X` in characteristic 2. But the coproduct-style map sends
`X² + X` to `(C X + X)² + (C X + X) = C (X² + X) + X² + X`, whose coefficient of `X²` is `1 ∉ J`
(`X² + X` is not a unit), so `J` is not contained in the comap of `map C J`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101248.main) := by
  intro hmain
  have hZ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  classical
  set g : (ZMod 2)[X] := X ^ 2 + X with hg
  set J : Ideal (ZMod 2)[X] := Ideal.span {g} with hJ
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have h2' : (2 : ((ZMod 2)[X])[X]) = 0 := CharTwo.two_eq_zero
  have hinv : ∀ a : ZMod 2, J ≤ Ideal.comap (OMA.S_mo_101248.translation a) J := by
    intro a
    rw [hJ, Ideal.span_le, Set.singleton_subset_iff]
    show OMA.S_mo_101248.translation a g ∈ Ideal.span {g}
    have ha := hZ a
    have ht : OMA.S_mo_101248.translation a g = g := by
      rcases ha with rfl | rfl
      · simp [OMA.S_mo_101248.translation, hg]
      · simp only [OMA.S_mo_101248.translation, hg, coe_eval₂RingHom, eval₂_add, eval₂_X_pow,
          eval₂_X, map_one]
        linear_combination (X + 1) * h2
    rw [ht]
    exact Ideal.subset_span rfl
  have hle := (hmain (ZMod 2) J).mp hinv
  have hgJ : g ∈ J := Ideal.subset_span rfl
  have hmem := hle hgJ
  rw [Ideal.mem_comap, Ideal.mem_map_C_iff] at hmem
  have hc := hmem 2
  have hru : OMA.S_mo_101248.rightUnit (ZMod 2) g = Polynomial.C g + X ^ 2 + X := by
    simp only [OMA.S_mo_101248.rightUnit, hg, coe_eval₂RingHom, eval₂_add, eval₂_X_pow, eval₂_X,
      map_add, map_pow]
    linear_combination (Polynomial.C X * X) * h2'
  have hval : (OMA.S_mo_101248.rightUnit (ZMod 2) g).coeff 2 = 1 := by
    rw [hru]
    simp [coeff_C, coeff_X]
  rw [hval, hJ, Ideal.mem_span_singleton] at hc
  have hu := isUnit_of_dvd_one hc
  have hdeg : g.natDegree = 2 := by
    rw [hg, natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  omega

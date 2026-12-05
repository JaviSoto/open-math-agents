import OMAStatements.S_mo_126508
import Mathlib

open OMA.S_mo_126508

/-!
Algebraic curvature identities.
* `tr (Jac v) = ∑ v_i v_j Ric_ij` by exchanging finite sums, and `Ric` is symmetric by pair symmetry.
  A symmetric quadratic form that vanishes identically is zero: evaluate at `e_i` and `e_i + e_j`.
* Scalar curvature: `∑_i Ric_ii = ∑_{i,j} R_ijij`. Split this by `i < j` and `j < i`; the diagonal
  terms `R_iiii` vanish by antisymmetry, and `R_jiji = R_ijij`, so the two halves agree.
-/

theorem OMA.solution : type_of% @OMA.S_mo_126508.main := by
  intro n _ R h1 h2 h3 h4
  have hsym : ∀ i j, Ric R i j = Ric R j i := by
    intro i j; unfold Ric
    exact Finset.sum_congr rfl fun a _ => h3 a i a j
  have hsw : ∀ a b, R a b a b = R b a b a := fun a b => by rw [h1 a b a b, h2 b a a b, neg_neg]
  have hdiag : ∀ i, R i i i i = 0 := fun i => by have := h1 i i i i; linarith
  have htr : ∀ v, Matrix.trace (Jac R v) = ∑ i, ∑ j, v i * v j * Ric R i j := by
    intro v
    simp only [Matrix.trace, Matrix.diag, Jac, Ric, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  refine ⟨⟨fun h v => by rw [htr]; simp [h], fun h i j => ?_⟩, htr, fun i => rfl, ?_⟩
  · have hq : ∀ v : Fin n → ℝ, ∑ i, ∑ j, v i * v j * Ric R i j = 0 := fun v => (htr v) ▸ h v
    have hii : ∀ i, Ric R i i = 0 := by
      intro i
      have := hq (Pi.single i 1)
      simpa [Pi.single_apply] using this
    by_cases hij : i = j
    · subst hij; exact hii i
    · have := hq (Pi.single i 1 + Pi.single j 1)
      simp only [Pi.add_apply, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib,
        ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at this
      rw [hii i, hii j, hsym j i] at this
      linarith
  · have hS : ∑ i, Ric R i i = ∑ i, ∑ j, R i j i j := by
      unfold Ric; exact Finset.sum_comm
    rw [hS]
    simp_rw [Finset.sum_filter]
    have hsplit : ∀ i j, R i j i j =
        (if i < j then R i j i j else 0) + (if j < i then R i j i j else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, not_lt.mpr h.le]
      · simp [hdiag]
      · simp [h, not_lt.mpr h.le]
    have hB : ∑ i, ∑ j, (if j < i then R i j i j else 0) =
        ∑ i, ∑ j, (if i < j then R i j i j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsw j i]
    calc ∑ i, ∑ j, R i j i j
        = ∑ i, ∑ j, ((if i < j then R i j i j else 0) + (if j < i then R i j i j else 0)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
      _ = ∑ i, ∑ j, (if i < j then R i j i j else 0) +
            ∑ i, ∑ j, (if j < i then R i j i j else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
      _ = 2 * ∑ i, ∑ j, (if i < j then R i j i j else 0) := by rw [hB]; ring

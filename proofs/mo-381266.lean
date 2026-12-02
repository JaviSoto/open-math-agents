import OMAStatements.S_mo_381266
import Mathlib

/-!
All three minima are explicit. For the population problem with `P = Q` uniform on `{0, a}`,
`f = g = x²/2` is admissible (`xy ≤ x²/2 + y²/2`) with value `a²/2`, and any admissible pair has
`f 0 + g 0 ≥ 0` and `f a + g a ≥ a²`, so the minimum is `a²/2`. For a sample repeating the point
`c` in both marginals, constant potentials `c²/2` give the value `c²`, and `f i + g i ≥ c²` for each
`i` shows this is minimal; so the empirical minima are `0` (for `c = 0`) and `a²` (for `c = a`).
Both gaps equal `a²/2`, which exceeds any proposed bound `B` once `a = |B| + 2`.
-/

namespace OMA.S_mo_381266.Aux

open OMA.S_mo_381266

theorem sc : StrongConvexOn Set.univ 1 (fun x : ℝ => x ^ 2 / 2) := by
  rw [strongConvexOn_iff_convex]
  have : (fun x : ℝ => x ^ 2 / 2 - 1 / (2 : ℝ) * ‖x‖ ^ 2) = fun _ => 0 := by
    funext x; rw [Real.norm_eq_abs, sq_abs]; ring
  rw [this]
  exact convexOn_const 0 convex_univ

theorem pop (a : ℝ) : IsLeast (population a) (a ^ 2 / 2) := by
  constructor
  · refine ⟨fun x => x ^ 2 / 2, fun x => x ^ 2 / 2, sc, sc, fun x y => ?_, by ring⟩
    nlinarith [sq_nonneg (x - y)]
  · rintro v ⟨f, g, _, _, h, rfl⟩
    have h0 := h 0 0
    have ha := h a a
    linarith

theorem emp (n : ℕ) (hn : 0 < n) (c : ℝ) :
    IsLeast (empirical (fun _ : Fin n => c) (fun _ => c)) (c ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · refine ⟨fun _ => c ^ 2 / 2, fun _ => c ^ 2 / 2, fun _ => 0, fun _ => 0,
      fun i j => by nlinarith, fun i j => by simp, fun i j => by simp, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · rintro v ⟨f, g, df, dg, h, _, _, rfl⟩
    have hsum : (n : ℝ) * c ^ 2 ≤ (∑ i, f i) + ∑ i, g i := by
      rw [← Finset.sum_add_distrib]
      have : ∀ i ∈ (Finset.univ : Finset (Fin n)), c ^ 2 ≤ f i + g i := by
        intro i _; have := h i i; nlinarith
      have := Finset.card_nsmul_le_sum _ _ _ this
      simpa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
    rw [le_div_iff₀ hn']
    linarith

end OMA.S_mo_381266.Aux

open OMA.S_mo_381266.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_381266.main := by
  intro n hn B
  set a : ℝ := |B| + 2 with ha
  have ha0 : 0 < a := by positivity
  refine ⟨a, ha0, a ^ 2 / 2, 0, a ^ 2, pop a, ?_, emp n hn a, ?_, ?_⟩
  · have := emp n hn 0
    simpa using this
  · have := le_abs_self B
    nlinarith [abs_nonneg B]
  · have := le_abs_self B
    nlinarith [abs_nonneg B]

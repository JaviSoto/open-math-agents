import OMAStatements.S_mo_470961
import Mathlib

/-!
Binomial thinning of the lazy walk. Write `h = hit 1 (q/p) T` for the nonlazy walk and
`G n x = ∑_{s ⊆ range n} p^|s| (1-p)^(n-|s|) h |s| x`. We show `hit p q T n x = G n x` for
every start `x`, by induction on `n`. Splitting subsets of `range (n+1)` by whether they
contain `n` (`Finset.sum_powerset_insert`) gives
`G (n+1) x = (1-p) G n x + ∑ p^|s|(1-p)^(n-|s|) · p h (|s|+1) x`. Off the target,
`p h (k+1) x = (p+q)/2 · h k (x+1) + (p-q)/2 · h k (x-1)`, which is the lazy recursion.
At the target, `G n T = (p + (1-p))^n = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_470961.main := by
  intro p q hp hp1 hq T hT n
  have hp0 : p ≠ 0 := hp.ne'
  set h := OMA.S_mo_470961.hit 1 (q / p) T with hh
  let G : ℕ → ℤ → ℝ := fun n x =>
    ∑ s ∈ (Finset.range n).powerset, p ^ s.card * (1 - p) ^ (n - s.card) * h s.card x
  have hhT : ∀ k, h k T = 1 := by
    intro k; cases k <;> simp [hh, OMA.S_mo_470961.hit]
  have hhs : ∀ k x, x ≠ T →
      p * h (k + 1) x = (p + q) / 2 * h k (x + 1) + (p - q) / 2 * h k (x - 1) := by
    intro k x hx
    rw [hh]
    simp only [OMA.S_mo_470961.hit, if_neg hx]
    field_simp
    ring
  have hGT : ∀ n, G n T = 1 := by
    intro n
    simp only [G, hhT, mul_one]
    have hb := Finset.sum_pow_mul_eq_add_pow p (1 - p) (Finset.range n)
    rw [Finset.card_range] at hb
    rw [hb]
    simp
  have hGsucc : ∀ n x, G (n + 1) x = (1 - p) * G n x +
      ∑ s ∈ (Finset.range n).powerset, p ^ s.card * (1 - p) ^ (n - s.card) * (p * h (s.card + 1) x) := by
    intro n x
    simp only [G]
    rw [Finset.range_add_one, Finset.sum_powerset_insert Finset.notMem_range_self, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hcard : s.card ≤ n := by
        simpa using Finset.card_le_card (Finset.mem_powerset.mp hs)
      rw [show n + 1 - s.card = (n - s.card) + 1 by omega, pow_succ]
      ring
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hns : n ∉ s := fun h' => by
        have := Finset.mem_powerset.mp hs h'
        simp at this
      rw [Finset.card_insert_of_notMem hns, show n + 1 - (s.card + 1) = n - s.card by omega,
        pow_succ]
      ring
  have key : ∀ n x, OMA.S_mo_470961.hit p q T n x = G n x := by
    intro n
    induction n with
    | zero => intro x; simp [G, hh, OMA.S_mo_470961.hit]
    | succ n ih =>
      intro x
      by_cases hx : x = T
      · subst hx
        rw [hGT]
        simp [OMA.S_mo_470961.hit]
      · rw [hGsucc]
        have hsum : ∑ s ∈ (Finset.range n).powerset,
            p ^ s.card * (1 - p) ^ (n - s.card) * (p * h (s.card + 1) x) =
            (p + q) / 2 * G n (x + 1) + (p - q) / 2 * G n (x - 1) := by
          simp only [G, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hhs _ _ hx]
          ring
        rw [hsum, OMA.S_mo_470961.hit, if_neg hx, ih, ih, ih]
        ring
  exact key n 0

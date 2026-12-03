import OMAStatements.S_mo_75176
import Mathlib

open OMA.S_mo_75176

/-!
C(2k,k) ≤ 4^k bounds each term by (C(m,k)2^k)(C(n,k)2^k); the diagonal sum is at most the product of the full sums, which are 3^m and 3^n by the binomial theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_75176.main := by
  intro m n _ _
  have h3 : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), m.choose k * 2 ^ k = 3 ^ m := by
    intro m
    rw [show (3 : ℕ) = 2 + 1 by norm_num, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, mul_comm, Nat.cast_id]
  have hle : ∀ (s : Finset ℕ) (f g : ℕ → ℕ),
      ∑ k ∈ s, f k * g k ≤ (∑ k ∈ s, f k) * ∑ k ∈ s, g k := by
    intro s f g
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk =>
      Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk)
  unfold hyper3F2
  set s := Finset.range (min m n + 1)
  calc ∑ k ∈ s, m.choose k * n.choose k * (2 * k).choose k
      ≤ ∑ k ∈ s, (m.choose k * 2 ^ k) * (n.choose k * 2 ^ k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hc : (2 * k).choose k ≤ 2 ^ k * 2 ^ k := by
          rw [← pow_add, ← two_mul]; exact Nat.choose_le_two_pow _ _
        calc m.choose k * n.choose k * (2 * k).choose k
            ≤ m.choose k * n.choose k * (2 ^ k * 2 ^ k) := Nat.mul_le_mul_left _ hc
          _ = (m.choose k * 2 ^ k) * (n.choose k * 2 ^ k) := by ring
    _ ≤ (∑ k ∈ s, m.choose k * 2 ^ k) * ∑ k ∈ s, n.choose k * 2 ^ k := hle _ _ _
    _ ≤ (∑ k ∈ Finset.range (m + 1), m.choose k * 2 ^ k) *
          ∑ k ∈ Finset.range (n + 1), n.choose k * 2 ^ k := by
        apply Nat.mul_le_mul
        · exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.mpr (Nat.succ_le_succ (Nat.min_le_left m n)))
            (fun _ _ _ => Nat.zero_le _)
        · exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.mpr (Nat.succ_le_succ (Nat.min_le_right m n)))
            (fun _ _ _ => Nat.zero_le _)
    _ = 3 ^ (m + n) := by rw [h3, h3, pow_add]

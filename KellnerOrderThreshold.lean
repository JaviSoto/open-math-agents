import Mathlib

/-! The exact derivative-order threshold in Kellner's digit-product criterion. -/

namespace OMA.KellnerOrderThreshold

open Finset

/-- Distance from t to the next multiple of p, counting t itself. -/
def gap (t p : ℕ) := if t % p = 0 then 0 else p - t % p

def bases (t : ℕ) := t.primesLE.filter (fun p => p ≤ (p.digits t).sum)

def threshold (t : ℕ) := (bases t).sup (gap t) + 1

/-- The product in Kellner's Theorem 13 is empty for n = t+k-1. -/
def integralCriterion (t k : ℕ) : Prop :=
  ∀ p ∈ bases t, ∃ i < k, p ∣ t+i

theorem next_multiple {t p k : ℕ} (hp : 0 < p) :
    (∃ i < k, p ∣ t+i) ↔ gap t p < k := by
  have rlt := Nat.mod_lt t hp
  unfold gap
  split_ifs with zero
  · constructor
    · rintro ⟨_,lt,_⟩; omega
    · intro pos
      exact ⟨0,pos, by simpa using Nat.dvd_of_mod_eq_zero zero⟩
  · constructor
    · rintro ⟨i,lt,dvd⟩
      by_contra! ge
      have hi : i < p := by omega
      have sumlt : t%p+i < p := by omega
      have mod := Nat.mod_eq_zero_of_dvd dvd
      rw [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt sumlt] at mod
      omega
    · intro lt
      refine ⟨_, lt, Nat.dvd_of_mod_eq_zero ?_⟩
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show p - t%p < p by omega),
        show t%p + (p - t%p) = p by omega, Nat.mod_self]

theorem threshold_iff (t k : ℕ) (hk : 0 < k) :
    threshold t ≤ k ↔ integralCriterion t k := by
  unfold threshold integralCriterion
  rw [show (bases t).sup (gap t) + 1 ≤ k ↔ (bases t).sup (gap t) ≤ k-1 by omega,
    Finset.sup_le_iff]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro mem
  have hp := (Nat.mem_primesLE.mp (Finset.mem_filter.mp mem).1).2.pos
  rw [next_multiple hp]
  omega

private theorem two_digits {t p : ℕ} (hp : 1 < p) (top : t < p^2) :
    (p.digits t).sum = t % p + t / p := by
  by_cases ht : t = 0
  · simp [ht]
  rw [Nat.digits_def' hp (Nat.pos_of_ne_zero ht), List.sum_cons]
  have hlt : t/p < p := (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [sq] using top)
  by_cases h : t / p = 0
  · simp [h]
  · rw [Nat.digits_of_lt p (t/p) h hlt]; simp

/-- The whole interval t ≤ k² has integral k-th derivative, including perfect squares. -/
theorem initial_interval {t k : ℕ} (hk : 0 < k) (ht : t ≤ k^2) : threshold t ≤ k := by
  apply (threshold_iff t k hk).2
  intro p mem
  obtain ⟨hp,ds⟩ := mem_filter.mp mem
  have pr := (Nat.mem_primesLE.mp hp).2
  rw [next_multiple pr.pos]
  unfold gap
  split_ifs with h
  · exact hk
  have rem := Nat.mod_lt t pr.pos
  by_cases small : p ≤ k
  · omega
  have mul : k*k < k*p := Nat.mul_lt_mul_of_pos_left (by omega) hk
  have quot : t/p < k := (Nat.div_lt_iff_lt_mul pr.pos).2
    (ht.trans_lt (by simpa [sq] using mul))
  have pp : t < p^2 := by
    have := Nat.mul_le_mul_right p (show k ≤ p by omega)
    nlinarith
  rw [two_digits pr.one_lt pp] at ds
  omega

end OMA.KellnerOrderThreshold

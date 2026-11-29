import KellnerOrderThreshold

namespace OMA.KellnerFirstObstruction

open Finset OMA.KellnerOrderThreshold

/-- The prime factors of the denominator in Kellner's Theorem 13. -/
def factors (t k : ℕ) := (bases t).filter (fun p => k ≤ gap t p)

private theorem digit_step {p : ℕ} (hp : 1 < p) (t : ℕ) :
    (p.digits t).sum = t%p + (p.digits (t/p)).sum := by
  by_cases h : t = 0
  · simp [h]
  · rw [Nat.digits_def' hp (by omega),List.sum_cons]

private theorem digit_le {p : ℕ} (hp : 1 < p) (t : ℕ) : (p.digits t).sum ≤ t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases zero : t = 0
    · simp [zero]
    · rw [digit_step hp]
      have down := ih (t/p) (Nat.div_lt_self (by omega) hp)
      have mul := Nat.mul_le_mul_right (t/p) (show 1 ≤ p by omega)
      have eqn := Nat.mod_add_div t p
      omega

/-- The first possible t where prime p survives is (k+1)p-k. -/
theorem first_bound {t k p : ℕ} (hk : 0 < k) (mem : p ∈ factors t k) :
    k < p ∧ (k+1)*p ≤ t+k := by
  obtain ⟨base,dist⟩ := mem_filter.mp mem
  obtain ⟨hp,digs⟩ := mem_filter.mp base
  have pr := (Nat.mem_primesLE.mp hp).2
  unfold gap at dist
  split_ifs at dist with zero
  · omega
  have rem := Nat.mod_lt t pr.pos
  rw [digit_step pr.one_lt] at digs
  have sd := digit_le pr.one_lt (t/p)
  have eqn := Nat.mod_add_div t p
  refine ⟨by omega,?_⟩
  by_cases eq : t/p = k
  · rw [eq] at digs sd eqn
    nlinarith
  · have prod := Nat.mul_le_mul_left p (show k+1 ≤ t/p by omega)
    nlinarith [Nat.zero_le (t%p)]

private theorem attains {k p : ℕ} (hk : 0 < k) (pr : p.Prime) (kp : k < p) :
    p ∈ factors ((p-k)+p*k) k := by
  have rpos : 0 < p-k := by omega
  have rlt : p-k < p := by omega
  have md : ((p-k)+p*k)%p = p-k := by simp [Nat.mod_eq_of_lt rlt]
  have qt : ((p-k)+p*k)/p = k := by simp [Nat.add_mul_div_left,pr.pos,Nat.div_eq_of_lt rlt]
  have ds : (p.digits ((p-k)+p*k)).sum = p := by
    rw [digit_step pr.one_lt,md,qt,Nat.digits_of_lt p k (by omega) kp]
    simp; omega
  have ge : p ≤ (p-k)+p*k := by nlinarith [Nat.mul_le_mul_left p hk]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨ge,pr⟩,ds.ge⟩,
    by simp [gap,md, show p-k ≠ 0 by omega]; omega⟩

/-- Below the first singular degree the denominator support is empty; at that degree
it consists of just P, the smallest prime greater than the derivative order k. -/
theorem initial {k P : ℕ} (hk : 0 < k) (pr : P.Prime) (kp : k < P)
    (least : ∀ p : ℕ, p.Prime → k < p → P ≤ p) :
    (∀ t < (P-k)+P*k, factors t k = ∅) ∧ factors ((P-k)+P*k) k = {P} := by
  have eqn : (P-k)+P*k+k=(k+1)*P := by
    have : P-k+k=P := by omega
    nlinarith
  have below {t p : ℕ} (mem : p ∈ factors t k) : P ≤ p ∧ (k+1)*P ≤ t+k := by
    obtain ⟨gt,bd⟩ := first_bound hk mem
    have base := (mem_filter.mp mem).1
    have hp := (Nat.mem_primesLE.mp (mem_filter.mp base).1).2
    have ple := least p hp gt
    exact ⟨ple,(Nat.mul_le_mul_left (k+1) ple).trans bd⟩
  constructor
  · intro t ht
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have := (below hp).2
    omega
  · ext p
    rw [mem_singleton]
    constructor
    · intro hp
      have bd := (first_bound hk hp).2
      rw [eqn] at bd
      have := (below hp).1
      exact le_antisymm (by nlinarith) this
    · rintro rfl
      exact attains hk pr kp

/-- Max Alekseyev's 2012 two-final-digits question follows from the sharp
square-root cutoff, with all the remaining degrees verified directly. -/
theorem alekseyev (large : ∀ n : ℕ, 192 < n → ∃ p : ℕ, p.Prime ∧ n < p^2 ∧
    p ≤ n%p+n/p) {n : ℕ} (hn : 78 < n) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ n%p+(n/p)%p := by
  by_cases h : 192 < n
  · obtain ⟨p,pr,lt,ds⟩ := large n h
    have pos : n/p < p := (Nat.div_lt_iff_lt_mul pr.pos).2 (by simpa [sq] using lt)
    refine ⟨p,pr,?_,by simpa [Nat.mod_eq_of_lt pos] using ds⟩
    by_contra! small
    have := pr.two_le
    have : p=2 := by omega
    subst p; omega
  · have finite : ∀ n : Fin 193, 78 < n.val → ∃ p ∈ Finset.range 194,
        p.Prime ∧ 3 ≤ p ∧ p ≤ n.val%p+(n.val/p)%p := by decide +kernel
    obtain ⟨p,_,w⟩ := finite ⟨n,by omega⟩ hn
    exact ⟨p,w⟩

end OMA.KellnerFirstObstruction

import Mathlib

/-! A failed large-prime test rejects an entire interval of endpoint values
for Erdős 396. The converse is exact once the finitely many small primes
are checked against the whole window. -/
namespace OMA.Erdos396SkipWindows
open Nat Finset

theorem stable {m p d : ℕ} (hp : p.Prime) (hm : p ∣ m) (cutoff : 2*d+1 < p) :
    (m+d).centralBinom.factorization p = m.centralBinom.factorization p := by
  induction d with
  | zero => simp
  | succ d ih =>
    have den : ¬p∣m+d+1 := by
      intro dvd
      have sub : p ∣ (m+d+1)-m := Nat.dvd_sub dvd hm
      have bound := Nat.le_of_dvd (by omega : 0 < (m+d+1)-m) sub
      omega
    have num : ¬p∣2*(m+d)+1 := by
      intro dvd
      have sub := Nat.dvd_sub dvd (dvd_mul_of_dvd_right hm 2)
      have bound := Nat.le_of_dvd (by omega : 0 < (2*(m+d)+1)-2*m) sub
      omega
    have even : ¬p∣2 := fun d => by have := Nat.le_of_dvd (by decide : 0<2) d; omega
    have nnum : ¬p∣2*(2*(m+d)+1) := fun h => (hp.dvd_mul.mp h).elim even num
    have eq := congrArg (fun n : ℕ => n.factorization p) (succ_mul_centralBinom_succ (m+d))
    rw [Nat.factorization_mul (Nat.succ_ne_zero (m+d)) (centralBinom_ne_zero _),
      Nat.factorization_mul (show 2*(2*(m+d)+1) ≠ 0 by positivity) (centralBinom_ne_zero _)] at eq
    simp only [Finsupp.add_apply, factorization_eq_zero_of_not_dvd den,
      factorization_eq_zero_of_not_dvd nnum, zero_add] at eq
    exact eq.trans (ih (by omega))

theorem reject {m p d length : ℕ} (positive : 0 < m) (hp : p.Prime) (large : 2*length < p)
    (offset : d < length) (fail : m.centralBinom.factorization p < m.factorization p) :
    ¬(m+d).descFactorial length ∣ (m+d).centralBinom := by
  have hm : p ∣ m := by
    by_contra! notDvd
    rw [factorization_eq_zero_of_not_dvd notDvd] at fail
    omega
  have term : m ∣ (m+d).descFactorial length := by
    rw [descFactorial_eq_prod_range]
    simpa only [Nat.add_sub_cancel] using
      Finset.dvd_prod_of_mem (fun j => m+d-j) (mem_range.mpr offset)
  intro window
  have le := (factorization_le_iff_dvd positive.ne' (centralBinom_ne_zero _)).mpr
    (term.trans window) p
  rw [stable hp hm (by omega : 2*d+1<p)] at le
  omega

theorem window {n length : ℕ} (pos : length ≤ n)
    (small : ∀ p, p.Prime → p≤2*length →
      (n.descFactorial length).factorization p ≤ n.centralBinom.factorization p)
    (terms : ∀ d<length, ∀ p, p.Prime → 2*length<p → p∣n-d →
      (n-d).factorization p ≤ (n-d).centralBinom.factorization p) :
    n.descFactorial length ∣ n.centralBinom := by
  apply (factorization_le_iff_dvd (descFactorial_pos.mpr pos).ne' (centralBinom_ne_zero _)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases low : p≤2*length
    · exact small p hp low
    have asSum : (n.descFactorial length).factorization p =
        ∑ i ∈ range length, (n-i).factorization p := by
      rw [descFactorial_eq_prod_range, factorization_prod_apply]
      intro i hi
      have := mem_range.mp hi
      omega
    rw [asSum]
    by_cases existsTerm : ∃ d<length, p∣n-d
    · obtain ⟨d, hd, dvd⟩ := existsTerm
      rw [Finset.sum_eq_single d]
      · have atEnd := stable hp dvd (by omega : 2*d+1<p)
        rw [show n-d+d=n by omega] at atEnd
        exact (terms d hd p hp (by omega) dvd).trans_eq atEnd.symm
      · intro i hi ne
        apply factorization_eq_zero_of_not_dvd
        intro other
        have hi := mem_range.mp hi
        rcases lt_or_gt_of_ne ne with lt|gt
        · have diff : p ∣ (n-i)-(n-d) := Nat.dvd_sub other dvd
          have := Nat.le_of_dvd (by omega : 0 < (n-i)-(n-d)) diff
          omega
        · have diff : p ∣ (n-d)-(n-i) := Nat.dvd_sub dvd other
          have := Nat.le_of_dvd (by omega : 0 < (n-d)-(n-i)) diff
          omega
      · exact fun miss => (miss (mem_range.mpr hd)).elim
    · apply le_trans (b:=0) _ (Nat.zero_le _)
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro i hi
      exact factorization_eq_zero_of_not_dvd (fun dvd=>existsTerm ⟨i,mem_range.mp hi,dvd⟩)
  · simp [factorization_eq_zero_of_not_prime _ hp]

#print axioms reject
#print axioms window
end OMA.Erdos396SkipWindows

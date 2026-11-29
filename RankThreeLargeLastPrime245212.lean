import CofactorWindow245212
import RankThreeDiscreteDefect245212

/-! The last-prime lower bound extends the integer-defect argument to
rectangles whose sides can be larger than the middle prime. -/
namespace OMA.RankThreeLargeLastPrime245212

open Nat Finset ArithmeticFunction OMA.Smooth245212
open scoped ArithmeticFunction.sigma

private theorem last_prime {h q c : ℕ} (hp : 0 < h) (qp : q.Prime) (cp : 0 < c)
    (cop : h.Coprime q) (hit : OeisA245212.a (h*q^c) = (σ 1 (h*q^c):ℤ)) :
    (2*q+1)*W h < 2*q*(2*(h*σ 0 h)) := by
  let H := 2*(h*σ 0 h)
  let A := W h
  let C := c+1
  have cop' := cop.pow_right c
  have exact_gap := (CofactorHarmonic245212.gap hp (Nat.one_lt_pow cp.ne' qp.one_lt) cop' hit).1
  rw [sigma_zero_apply_prime_pow qp] at exact_gap
  change A*C+σ 1 h < H*C at exact_gap
  have AH : A≤H := by
    by_contra! bad
    have too := Nat.mul_lt_mul_of_pos_right bad (show 0<C by dsimp [C]; omega)
    omega
  have cut := CofactorWindow245212.weighted (z:=1) hp qp cp (by decide : 0<(1:ℕ))
    (Nat.coprime_one_right _) (by simpa using cop') (by simpa using hit)
  simp only [mul_one,sigma_zero_apply_prime_pow qp] at cut
  change c*(H*C) < ((c+1)*q+c)*(H*C-(A*C+σ 1 h)) at cut
  have co : (c+1)*q+c ≤ c*(2*q+1) := by
    nlinarith only [Nat.mul_le_mul_right q (show c+1≤2*c by omega)]
  have dif : H*C-(A*C+σ 1 h) ≤ (H-A)*C := by
    rw [Nat.sub_mul]
    exact Nat.sub_le_sub_left (Nat.le_add_right _ _) _
  have m := cut.trans_le (Nat.mul_le_mul co dif)
  have n : c*C*H < c*C*((2*q+1)*(H-A)) := by nlinarith only [m]
  have h := Nat.lt_of_mul_lt_mul_left n
  have sum := Nat.sub_add_cancel AH
  change (2*q+1)*A < 2*q*H
  nlinarith only [h,congrArg ((2*q+1)*·) sum]

private theorem weighted_two {p b : ℕ} (pp : p.Prime) (bp : 0 < b) :
    ((b+1)*p+b)*p^(b-1) ≤ W (p^b) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  rw [w_pow pp,sum_range_succ,sum_range_succ,show e+1-1=e by omega,pow_succ]
  nlinarith only [Nat.zero_le (∑ i∈range e, p^i*(i+1))]

theorem above {h p q b c K L : ℕ} (hh : 0 < h) (pp : p.Prime) (qp : q.Prime)
    (pc : h.Coprime p) (qc : h.Coprime q) (pq : p < q) (bp : 0 < b) (cp : 0 < c) (kb : K≤b)
    (guard : 2*L*(2*(h*σ 0 h))*((K+1)*p) ≤ (2*L+1)*W h*((K+1)*p+K))
    (hit : OeisA245212.a (h*p^b*q^c) = (σ 1 (h*p^b*q^c):ℤ)) : L<q := by
  let H := 2*(h*σ 0 h)
  let A := W h
  have normalized : 2*L*H*((b+1)*p) ≤ (2*L+1)*A*((b+1)*p+b) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos K)
    have scaled := Nat.mul_le_mul_right (b+1) guard
    have mono := Nat.mul_le_mul_left ((2*L+1)*A) (show K*(b+1)≤b*(K+1) by nlinarith only [kb])
    dsimp only [A,H] at *
    nlinarith only [scaled,mono]
  let x := h*p^b
  have pos : 0<x := Nat.mul_pos hh (pow_pos pp.pos _)
  have unit : x.Coprime q := qc.mul_left (((Nat.coprime_primes pp qp).mpr pq.ne).pow_left _)
  have cut := last_prime pos qp cp unit hit
  have count : 2*(x*σ 0 x)=H*(b+1)*p^b := by
    dsimp [x,H]
    rw [isMultiplicative_sigma.map_mul_of_coprime (pc.pow_right b),sigma_zero_apply_prime_pow pp]
    ring
  have weight : W x=A*W (p^b) := w_mult.map_mul_of_coprime (pc.pow_right b)
  have product := Nat.mul_le_mul_right (p^(b-1)) normalized
  have anchor : p^b=p*p^(b-1) := by nth_rw 1 [show b=b-1+1 by omega]; rw [pow_succ,mul_comm]
  have roof : 2*L*(2*(x*σ 0 x)) ≤ (2*L+1)*W x := by
    rw [count,weight]
    have two := Nat.mul_le_mul_left ((2*L+1)*A) (weighted_two pp bp)
    conv_lhs => rw [anchor]
    nlinarith only [two,product]
  by_contra! wrong
  have mass : W x ≤ 2*(x*σ 0 x) := by
    by_contra! gt
    have no := Nat.mul_le_mul_left (2*q) gt.le
    nlinarith only [cut,no]
  have m := Nat.mul_le_mul_right (2*(x*σ 0 x)-W x) (show 2*q≤2*L by omega)
  have sum := Nat.sub_add_cancel mass
  nlinarith only [cut,roof,m,congrArg ((2*q)*·) sum,congrArg ((2*L)*·) sum]

#print axioms above

theorem asymmetric_corner {h p q b c B C K : ℕ} (hh : 0 < h) (pp : p.Prime) (qp : q.Prime)
    (pc : h.Coprime p) (qc : h.Coprime q) (pq : p < q) (bp : 0 < b) (cp : 0 < c)
    (bb : b ≤ B) (cc : c ≤ C) (hq : ¬q ∣ 2*(h*σ 0 h))
    (guard : let L := max B C + 1
      2*L*(2*(h*σ 0 h))*((K+1)*p) ≤ (2*L+1)*W h*((K+1)*p+K))
    (hit : OeisA245212.a (h*p^b*q^c) = (σ 1 (h*p^b*q^c):ℤ)) :
    let A := W h; let S := σ 1 h; let T := h*σ 0 h
    let Q := RankThreeFiveRound245212.primeRoof A S p B C
    let E := max (RankThreeFiveRound245212.firstRoof A S p C)
      (Nat.log p (RankThreeDiscreteDefect245212.tailBudget A S B C Q)+1)
    b < max K E ∨ c < E ∨ RankThreeFourSmallFar245212.leading A S (2*T) p c b = 0 := by
  dsimp only
  by_cases small : b<K
  · exact Or.inl (small.trans_le (le_max_left ..))
  have leap := above hh pp qp pc qc pq bp cp (le_of_not_gt small) guard hit
  have left : b+1<q := (Nat.succ_le_succ (bb.trans (le_max_left B C))).trans_lt leap
  have right : c+1<q := (Nat.succ_le_succ (cc.trans (le_max_right B C))).trans_lt leap
  rcases RankThreeDiscreteDefect245212.corner_above_lengths hh pp qp pc qc pq cp
    bb cc left right hq hit with short | short | pole
  · exact Or.inl (short.trans_le (le_max_right ..))
  · exact Or.inr (Or.inl short)
  · exact Or.inr (Or.inr pole)

theorem corner {h p q b c B C K : ℕ} (hh : 0 < h) (pp : p.Prime) (qp : q.Prime)
    (pc : h.Coprime p) (qc : h.Coprime q) (pq : p < q) (bp : 0 < b) (cp : 0 < c)
    (bb : b ≤ B) (cc : c ≤ C) (hq : ¬q ∣ 2*(h*σ 0 h))
    (guard : let L := max B C + 1
      2*L*(2*(h*σ 0 h))*((K+1)*p) ≤ (2*L+1)*W h*((K+1)*p+K))
    (hit : OeisA245212.a (h*p^b*q^c) = (σ 1 (h*p^b*q^c):ℤ)) :
    let A := W h; let S := σ 1 h; let T := h*σ 0 h
    let Q := RankThreeFiveRound245212.primeRoof A S p B C
    let E := max (RankThreeFiveRound245212.firstRoof A S p C)
      (Nat.log p (RankThreeDiscreteDefect245212.tailBudget A S B C Q)+1)
    b < max K E ∨ c < max K E ∨ RankThreeFourSmallFar245212.leading A S (2*T) p c b = 0 := by
  dsimp only
  rcases asymmetric_corner hh pp qp pc qc pq bp cp bb cc hq guard hit with left | right | pole
  · exact Or.inl left
  · exact Or.inr (Or.inl (right.trans_le (le_max_right ..)))
  · exact Or.inr (Or.inr pole)

#print axioms asymmetric_corner
#print axioms corner

end OMA.RankThreeLargeLastPrime245212

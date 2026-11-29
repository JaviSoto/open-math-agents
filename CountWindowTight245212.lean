import CountWindowDirect245212
import SevenCountParity245212
import SevenAffineGap245212

/-! When the middle prime lies far enough past the one-prime pole, a
divisor-count ceiling bounds the nested exponent loops. The exact dyadic
test then rejects pairs before reconstructing the last prime. -/
namespace OMA.CountWindowTight245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.FixedLeastPair245212
open OMA.RankThreeFiveShort245212 (near_degree far_bounds)
open OMA.RankThreeFiveRound245212 (nextDegree next_le)
open OMA.RankThreeFourSmallDecision245212 (capQ)
open OMA.RankThreeFiveCount245212 (atLengths reject_lengths)
open OMA.CofactorEulerPair245212 OMA.KernelPrimeWindow245212
open scoped ArithmeticFunction.sigma
open private OMA.CofactorEulerPair245212.checked from CofactorEulerDecision245212

def ceiling (A S T p : ℕ) : Option ℕ :=
  let D := 2*T-A
  if 4*T < p*D then some (p*S/(p*D-4*T)) else none

def stopAt (limit : Option ℕ) (row prior : ℕ) : ℕ :=
  match limit with
  | none => prior
  | some n => min prior (n/row-1)

private theorem stop_sound {limit : Option ℕ} {row prior e : ℕ}
    (rowpos : 0 < row) (old : e ≤ prior)
    (bound : ∀ n, limit = some n → (e+1)*row ≤ n) : e ≤ stopAt limit row prior := by
  cases limit with
  | none => exact old
  | some n =>
    have fit := (Nat.le_div_iff_mul_le rowpos).mpr (bound n rfl)
    exact le_min old (by omega)

def scan (a h A S T L p : ℕ) : Bool :=
  !trial p ||
    (decide (A*p<2*T*(p-1)) &&
    let limit := ceiling A S T p
    every 1 (stopAt limit 2 (OMA.CountWindowDirect245212.capFirst h A S T p)) fun b =>
      every 1 (stopAt limit (b+1) (nextDegree A S p b)) fun c =>
        decide ((b+1)*(c+1)<L) ||
          decide (¬OMA.SevenCountParity245212.possible a p b c) ||
          atLengths A S T p (b+1) (c+1))

theorem sound {a p q b c L : ℕ} (pp : p.Prime) (qp : q.Prime) (gt : 7 < p) (pq : p < q)
    (bp : 0 < b) (cp : 0 < c) (qc : ¬q∣2*ta 7 6 a)
    (proof : scan a (2^6*7^a) (wt 7 6 a) (sg 7 6 a) (ta 7 6 a) L p=true)
    (hit : OeisA245212.a (2^6*7^a*p^b*q^c)=(σ 1 (2^6*7^a*p^b*q^c):ℤ))
    (count : L≤(b+1)*(c+1)) : False := by
  let h := 2^6*7^a
  have hh : 0<h := by dsimp [h]; positivity
  have cop (r : ℕ) (pr : r.Prime) (gr : 7<r) : h.Coprime r :=
    (((coprime_primes prime_two pr).mpr (by omega)).pow_left 6).mul_left
      (((coprime_primes (by decide : Nat.Prime 7) pr).mpr (by omega)).pow_left a)
  have pc := cop p pp gt
  have cq := cop q qp (gt.trans pq)
  have ⟨wa,ss,tt⟩ : W h=wt 7 6 a ∧ σ 1 h=sg 7 6 a ∧ h*σ 0 h=ta 7 6 a :=
    OMA.SevenAffineGap245212.coefficients a
  change OeisA245212.a (h*p^b*q^c)=(σ 1 (h*p^b*q^c):ℤ) at hit
  change scan a h _ _ _ _ _=true at proof
  rw [←wa,←ss,←tt] at proof
  rw [←tt] at qc
  simp only [scan,(correct p).mpr pp,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at proof
  obtain ⟨low,rows⟩ := proof
  let limit := ceiling (W h) (σ 1 h) (h*σ 0 h) p
  have allowed (n : ℕ) (recognized : limit=some n) : (b+1)*(c+1) ≤ n := by
    have obs := OMA.RankThreeFourSmallHarmonic245212.count_cap hh pp qp pc cq pq bp cp hit
    let D := 2*(h*σ 0 h)-W h
    let S := σ 1 h
    let T := h*σ 0 h
    let N := (b+1)*(c+1)
    change (if 4*T<p*D then some (p*S/(p*D-4*T)) else none)=some n at recognized
    split at recognized
    next far =>
      have cap : p*(D*N-S) ≤ 4*T*N := by
        simpa only [D,S,T,N,←mul_assoc,show 2*2=4 by decide] using obs.2
      have start : S≤D*N := obs.1.le
      have lowTerm := congrArg (p*·) (Nat.sub_add_cancel start)
      have highTerm := congrArg (N*·) (Nat.sub_add_cancel far.le)
      have cut : N*(p*D-4*T)≤p*S := by nlinarith only [cap,lowTerm,highTerm]
      have roof := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt far)).mpr cut
      exact roof.trans_eq (Option.some.inj recognized)
    next _ => contradiction
  have bmax : b≤OMA.CountWindowDirect245212.capFirst h (W h) (σ 1 h) (h*σ 0 h) p := by
    by_cases near : q≤capQ (W h) (h*σ 0 h) p
    · exact le_max_of_le_right (near_degree hh pp qp pc cq pq (by omega) bp cp near qc hit)
    · exact le_max_of_le_left (far_bounds hh pp qp pc cq pq hit low (lt_of_not_ge near)).1
  have bstop := stop_sound (limit:=limit) (by decide : 0<2) bmax fun n yes =>
    (Nat.mul_le_mul_left (b+1) (show 2≤c+1 by omega)).trans (allowed n yes)
  have cmax := next_le hh pp qp pc cq pq cp (le_refl b) hit
  have cstop := stop_sound (limit:=limit) (Nat.succ_pos b) cmax fun n yes => by
    rw [mul_comm]
    exact allowed n yes
  have pair := OMA.CofactorEulerPair245212.checked (OMA.CofactorEulerPair245212.checked rows bp bstop) cp cstop
  have parity := OMA.SevenCountParity245212.sound pp qp gt pq hit
  change (decide ((b+1)*(c+1)<L) ||
    decide (¬OMA.SevenCountParity245212.possible a p b c) ||
    atLengths (W h) (σ 1 h) (h*σ 0 h) p (b+1) (c+1))=true at pair
  rw [reject_lengths hh pp qp pc cq pq cp hit, Bool.or_false] at pair
  simp only [Bool.or_eq_true,decide_eq_true_eq] at pair
  exact pair.elim (fun l => (Nat.not_lt_of_ge count) l) (fun no => no parity)

#print axioms sound
end OMA.CountWindowTight245212

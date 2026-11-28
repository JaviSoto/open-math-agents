import CountResidueBound245212

/-! Consume only the checked interval containing the actual prime. A sharper
analytical cutoff therefore does not require testing unused larger primes. -/
namespace OMA.CountResidueWindow245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.CofactorEulerPair245212 OMA.FixedLeastPair245212 OMA.FixedLeastPoleWindows245212
open scoped ArithmeticFunction.sigma
open private OMA.Large245212.moments from LargeExact245212
open private OMA.CofactorEulerPair245212.checked from CofactorEulerDecision245212

theorem certify {l k a p q b c L U M : ℕ} (lp : l.Prime) (odd : 2<l)
    (pp : p.Prime) (qp : q.Prime) (gt : l<p) (pq : p<q) (bp : 0<b) (cp : 0<c)
    (start : L≤p) (upper : p≤U)
    (limit : (2*ta l k a).primeFactorsList.all (fun v=>decide (v≤M))=true)
    (rangeProof:every L U (either (2^k*l^a) (wt l k a) (sg l k a) (ta l k a) M)=true) :
    OeisA245212.a (2^k*l^a*p^b*q^c)≠(σ 1 (2^k*l^a*p^b*q^c):ℤ) := by
  have tested:=OMA.CofactorEulerPair245212.checked rangeProof start upper
  have cop (r : ℕ) (pr : r.Prime) (gr : l<r) : (2^k*l^a).Coprime r :=
    (((coprime_primes prime_two pr).mpr (by omega)).pow_left k).mul_left
      (((coprime_primes lp pr).mpr (by omega)).pow_left a)
  have inner:=((coprime_primes prime_two lp).mpr (by omega)).pow_left k |>.pow_right a
  have w : W (2^k*l^a)=wt l k a:=by
    rw [w_mult.map_mul_of_coprime inner,←(OMA.Large245212.moments prime_two k).2,←(OMA.Large245212.moments lp a).2];rfl
  have s : σ 1 (2^k*l^a)=sg l k a:=by
    rw [isMultiplicative_sigma.map_mul_of_coprime inner,←(OMA.Large245212.moments prime_two k).1,←(OMA.Large245212.moments lp a).1];rfl
  have t : 2^k*l^a*σ 0 (2^k*l^a)=ta l k a:=by
    rw [isMultiplicative_sigma.map_mul_of_coprime inner,sigma_zero_apply_prime_pow prime_two,sigma_zero_apply_prime_pow lp,ta,OMA.Large245212.tax,OMA.Large245212.tax];ring
  rw [←w,←s,←t] at tested
  rw [←t] at limit
  have pos:=Nat.mul_pos (Nat.two_pow_pos k) (pow_pos lp.pos a)
  intro hit
  have ev:=tested
  let h:=2^k*l^a
  have cases : pole h (W h) (σ 1 h) (h*σ 0 h) M p=true ∨
      OMA.FiveFastNear245212.fast h (W h) (σ 1 h) (h*σ 0 h) M p=true:=by
    unfold either at ev;split at ev
    · simpa only [Bool.or_eq_true] using ev
    · exact Or.inr ev
  rcases cases with hard|fast
  · exact pole_false pos pp qp (cop p pp gt) (cop q qp (by omega)) pq (by omega) bp cp limit hard hit
  · exact OMA.RankThreeFiveShort245212.sound pos pp qp (cop p pp gt) (cop q qp (by omega)) pq (by omega) bp cp
      (OMA.FiveFastNear245212.sound limit fast) hit


#print axioms certify
end OMA.CountResidueWindow245212

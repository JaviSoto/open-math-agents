import SevenExponentProduct245212
import CountResidueWindow245212

/-! On the low side of the middle-prime pole, bound both exponents before
reconstructing the unique last prime. Skip exponent pairs excluded by the
count and exact dyadic order conditions before taking large powers. -/
namespace OMA.CountWindowDirect245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.FixedLeastPair245212
open OMA.RankThreeFiveShort245212 (nearDegree near_degree far_bounds)
open OMA.RankThreeFiveRound245212 (nextDegree next_le)
open OMA.RankThreeFourSmallDecision245212 (capQ lenB)
open OMA.RankThreeFiveCount245212 (atLengths reject_lengths)
open OMA.CofactorEulerPair245212 OMA.KernelPrimeWindow245212
open scoped ArithmeticFunction.sigma
open private OMA.CofactorEulerPair245212.checked from CofactorEulerDecision245212
open private OMA.Large245212.moments from LargeExact245212

def capFirst (h A S T p : ℕ) := max (lenB A S T p) (nearDegree h A S p (capQ A T p))

def scan (h A S T L p : ℕ) (odd : Bool) :=
  !trial p ||
  (decide (A*p<2*T*(p-1)) &&
    every 1 (capFirst h A S T p) (fun b => every 1 (nextDegree A S p b) (fun c=>
      decide ((b+1)*(c+1)<L) ||
        (odd && (decide (¬32∣(b+2)*(c+2)) ||
          (decide (Even b ∧ Even c) && decide (64∣(b+2)*(c+2))))) ||
        atLengths A S T p (b+1) (c+1))))

theorem sound {a p q b c L : ℕ} (pp : p.Prime) (qp : q.Prime) (gt : 7<p) (pq : p<q)
    (bp : 0<b) (cp : 0<c) (C : ¬q∣2*ta 7 6 a)
    (proof : scan (2^6*7^a) (wt 7 6 a) (sg 7 6 a) (ta 7 6 a) L p (decide (Odd a))=true)
    (hit : OeisA245212.a (2^6*7^a*p^b*q^c)=(σ 1 (2^6*7^a*p^b*q^c):ℤ))
    (count : L≤(b+1)*(c+1)) : False := by
  let h:=2^6*7^a
  have hh : 0<h := by dsimp [h]; positivity
  have cop (r) (pr:r.Prime) (gr:7<r) : h.Coprime r :=
    (((coprime_primes prime_two pr).mpr (by omega)).pow_left 6).mul_left
      (((coprime_primes (by decide : Nat.Prime 7) pr).mpr (by omega)).pow_left a)
  have inner:=((coprime_primes prime_two (by decide : Nat.Prime 7)).mpr (by decide)).pow_left 6 |>.pow_right a
  have w : W h=wt 7 6 a := by
    dsimp [h];rw [w_mult.map_mul_of_coprime inner,←(OMA.Large245212.moments prime_two 6).2,←(OMA.Large245212.moments (by decide : Nat.Prime 7) a).2];rfl
  have s : σ 1 h=sg 7 6 a := by
    dsimp [h];rw [isMultiplicative_sigma.map_mul_of_coprime inner,←(OMA.Large245212.moments prime_two 6).1,←(OMA.Large245212.moments (by decide : Nat.Prime 7) a).1];rfl
  have t : h*σ 0 h=ta 7 6 a := by
    dsimp [h];rw [isMultiplicative_sigma.map_mul_of_coprime inner,sigma_zero_apply_prime_pow prime_two,sigma_zero_apply_prime_pow (by decide : Nat.Prime 7),ta,OMA.Large245212.tax,OMA.Large245212.tax];ring
  change scan h _ _ _ _ _ _=true at proof
  rw [←w,←s,←t] at proof
  rw [←t] at C
  simp only [scan,(correct p).mpr pp,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at proof
  obtain ⟨low,rows⟩ := proof
  have bmax : b≤capFirst h (W h) (σ 1 h) (h*σ 0 h) p := by
    by_cases near : q≤capQ (W h) (h*σ 0 h) p
    · exact le_max_of_le_right (near_degree hh pp qp (cop p pp gt) (cop q qp (gt.trans pq)) pq (by omega) bp cp near C hit)
    · exact le_max_of_le_left (far_bounds hh pp qp (cop p pp gt) (cop q qp (gt.trans pq)) pq hit low (lt_of_not_ge near)).1
  have cmax := next_le hh pp qp (cop p pp gt) (cop q qp (gt.trans pq)) pq cp (le_refl b) hit
  have row := OMA.CofactorEulerPair245212.checked (OMA.CofactorEulerPair245212.checked rows bp bmax) cp cmax
  have valid := reject_lengths hh pp qp (cop p pp gt) (cop q qp (gt.trans pq)) pq cp hit
  simp only [valid,Bool.or_false,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true] at row
  rcases row with below | ⟨odd,other⟩
  · omega
  obtain ⟨d,exactly⟩:=OMA.SevenExponentProduct245212.original odd pp qp gt pq hit
  rcases other with bad | ⟨both,bad⟩
  · exact bad d
  · exact exactly both.1 both.2 bad

#print axioms sound

theorem mass_not_dvd {a q:ℕ} (qp:q.Prime) (q7:7<q) (large:a+1<q) :
    ¬q∣2*ta 7 6 a := by
  have mass : 2*ta 7 6 a=2^7*7^(a+1)*(a+1) := by
    unfold ta OMA.Large245212.tax
    rw [pow_succ]; ring
  rw [mass]
  intro d
  rcases qp.dvd_mul.mp d with d|d
  · rcases qp.dvd_mul.mp d with d|d
    · have := Nat.le_of_dvd (by decide : 0<2) (qp.dvd_of_dvd_pow d); omega
    · have := Nat.le_of_dvd (by decide : 0<7) (qp.dvd_of_dvd_pow d); omega
  · exact large.not_ge (Nat.le_of_dvd (Nat.succ_pos a) d)

end OMA.CountWindowDirect245212

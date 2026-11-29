import BacherExactRange
import PrimePowerMestrovic

/-! The finite range criterion for the original divided Bernoulli numerator. -/
namespace OMA.BacherExactOriginal
open Nat Finset
open private OMA.QuarticIff284760.not_regular_den from QuarticIff284760
open private OMA.PrimePowerMestrovic.transfer_sum from PrimePowerMestrovic

def raw (d : ℕ) : ℕ := (bernoulli (d+1)).num.natAbs
def value (d : ℕ) : ℕ := d.gcd ((bernoulli (d+1) / ((d+1:ℕ):ℚ)).num.natAbs)

private theorem raw_value (d : ℕ) : value d = d.gcd (raw d) := by
  let b := bernoulli (d+1)
  have eqn := congrArg Int.natAbs (Rat.num_mul_num_eq_num_mul_gcd b (((d+1:ℕ):ℚ)⁻¹))
  simp only [Rat.inv_natCast_num_of_pos (by omega : 0<d+1),
    Rat.inv_natCast_den_of_pos (by omega : 0<d+1),mul_one,Int.natAbs_mul,
    Int.natAbs_natCast,←div_eq_mul_inv] at eqn
  have gc : b.num.natAbs.gcd (b.den*(d+1)) = b.num.natAbs.gcd (d+1) :=
    Nat.Coprime.gcd_mul_left_cancel_right _ b.reduced.symm
  rw [gc] at eqn
  have nd : d.Coprime (b.num.natAbs.gcd (d+1)) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right d)).of_dvd_right (Nat.gcd_dvd_right ..)
  change d.gcd _ = d.gcd b.num.natAbs
  conv_rhs => rw [eqn]
  exact (Nat.Coprime.gcd_mul_right_cancel_right _ nd.symm).symm

private theorem local_test {L p a x y : ℕ} (closed : ∀ p, p.Prime → p∣L → p-1∣L)
    (pp : p.Prime) (ha : 0<a) (ox : Odd x) (oy : Odd y)
    (px : p^a∣x) (py : p^a∣y) (pl : p^a∣L) (xy : x≡y [MOD L])
    (hit : p^a∣raw x) : p^a∣raw y := by
  let : Fact p.Prime := ⟨pp⟩
  have pd := dvd_pow_self p ha.ne'
  have oddp := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr ox).of_dvd_right (pd.trans px))
  have large := pp.odd_iff.mp oddp
  have pred : p-1∣L := closed p pp (pd.trans pl)
  have evx : Even (x+1) := by obtain ⟨i,hi⟩ := ox; exact ⟨i+1,by omega⟩
  have evy : Even (y+1) := by obtain ⟨i,hi⟩ := oy; exact ⟨i+1,by omega⟩
  have dn : ¬p-1∣y+1 := by
    have nx := OMA.QuarticIff284760.not_regular_den (by omega : 0<x+1) evx (pd.trans hit)
    intro h; apply nx
    exact Nat.modEq_zero_iff_dvd.mp (((xy.of_dvd pred).add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr h))
  have cp : p.Coprime (p-1) := (Nat.coprime_self_sub_right (by omega : 1≤p)).mpr (by simp)
  have tot : (p^a).totient∣L := by
    rw [Nat.totient_prime_pow pp ha]
    exact (cp.pow_left _).mul_dvd_of_dvd_of_dvd
      ((pow_dvd_pow p (by omega : a-1≤a)).trans pl) pred
  have bound := (show a<2^a from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left pp.two_le a)
  have xp := Nat.le_of_dvd ox.pos px
  have yp := Nat.le_of_dvd oy.pos py
  have xg := Nat.le_of_dvd ox.pos (pd.trans px)
  have yg := Nat.le_of_dvd oy.pos (pd.trans py)
  have plus {v : ℕ} (dv : p∣v) (c : ℕ) (hc : 0<c) (small : c<p) : ¬p∣v+c :=
    fun h => (not_le.mpr small) (Nat.le_of_dvd hc ((Nat.dvd_add_right dv).mp h))
  exact OMA.PrimePowerMestrovic.transfer pp large ha (by omega) (by omega)
    (by omega) (by omega) evx evy (plus (pd.trans px) 1 (by decide) (by omega))
    (plus (pd.trans px) 2 (by decide) (by omega))
    (plus (pd.trans py) 2 (by decide) (by omega)) dn ((xy.of_dvd tot).add_right 1) hit

private theorem six_sum_sq (n : ℕ) :
    6*(∑ i∈range n,i^2 : ℕ) + 3*n^2 = 2*n^3+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    nlinarith [ih]

private theorem exclude (t : ℕ) (ot : Odd t) :
    ∃ B : ℕ, ∀ s : ℕ, s.Prime → B<s → ¬s∣raw (t*s) := by
  refine ⟨max (t+4) (raw t),?_⟩
  intro s ps hs bad
  let : Fact s.Prime := ⟨ps⟩
  have os := ps.odd_of_ne_two (by omega)
  have od := ot.mul os
  have et : Even (t+1) := by obtain ⟨i,hi⟩ := ot; exact ⟨i+1,by omega⟩
  have en : Even (t*s+1) := by obtain ⟨i,hi⟩ := od; exact ⟨i+1,by omega⟩
  have sp : s∣t*s := dvd_mul_left .. 
  have no1 : ¬s∣t*s+1 := fun z => ps.not_dvd_one ((Nat.dvd_add_right sp).mp z)
  have no2 : ¬s∣t*s+2 := fun z => (not_le.mpr (by omega : 2<s))
    (Nat.le_of_dvd (by decide) ((Nat.dvd_add_right sp).mp z))
  have residue : t*s+1 ≡ t+1 [MOD s-1] := by
    have h : s ≡ 1 [MOD s-1] := Nat.modEq_sub (by omega)
    simpa only [mul_one] using (h.mul_left t).add_right 1
  have small : ¬s-1∣t+1 := fun h => (not_le.mpr (by omega : t+1<s-1))
    (Nat.le_of_dvd (by omega) h)
  have room := Nat.le_of_dvd od.pos sp
  have big : 3 ≤ s := by omega
  have cong : t*s+1 ≡ t+1 [MOD (s^1).totient] := by
    simpa [Nat.totient_prime ps] using residue
  by_cases one : t=1
  · subst t
    have sum : s^2 ∣ ∑i∈range s,i^(s+1) := by
      have c : s.Coprime ((s-1)+3) := ps.coprime_iff_not_dvd.mpr (by
        rw [show s-1+3=s+2 by omega]; simpa only [one_mul] using no2)
      have h := OMA.CubicBernoulliCriterion284759.even_iff ps.pos (by omega : 0<s-1)
        (show Even (s-1) by obtain ⟨j,hj⟩ := os; exact ⟨j,by omega⟩)
        (fun q pq dv => (Nat.prime_dvd_prime_iff_eq pq ps).mp dv ▸ big) c
      rw [show s-1+2=s+1 by omega] at h
      exact h.mpr (by simpa only [one_mul,raw] using bad)
    have smallsum := OMA.PrimePowerMestrovic.transfer_sum (a:=1) (e:=s+1) (t:=2) ps
      (by decide) (by omega) (by decide) (by simpa using cong)
      (by simpa only [one_mul] using no1) (by simpa using small) (by simpa using sum)
    have dvd : s^2 ∣ ∑i∈range s,i^2 := by simpa using smallsum
    have rhs : s^2∣2*s^3+s := six_sum_sq s ▸ dvd_add (dvd_mul_of_dvd_right dvd 6) (dvd_mul_left ..)
    have rem : s^2∣s := (Nat.dvd_add_right (dvd_mul_of_dvd_right
      (pow_dvd_pow s (by decide : 2≤3)) 2)).mp rhs
    have := Nat.le_of_dvd ps.pos rem
    nlinarith
  · have tt := ot.pos
    have even_bound : 2<t+1 := by omega
    have small_num := OMA.PrimePowerMestrovic.transfer (a:=1) ps big (by decide)
      (by omega) even_bound (by omega) (by omega) en et no1 no2
      (fun z => (not_le.mpr (by omega : t+1+1<s)) (Nat.le_of_dvd (by omega) z)) small cong
      (by simpa only [pow_one,raw] using bad)
    have nonzero : raw t ≠ 0 := by
      intro h
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have z : 2∣raw t := h ▸ dvd_zero _
      exact OMA.QuarticIff284760.not_regular_den (by omega : 0<t+1) et z (one_dvd _)
    exact (not_le.mpr (by omega : raw t < s))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) (by simpa only [pow_one,raw] using small_num))

/-- Any positive even modulus containing m and every predecessor of its own
prime divisors suffices. In particular max(2,m)! always works. -/
theorem finite_test {m L : ℕ} (hL : 0<L) (ev : 2∣L) (ml : m∣L)
    (closed : ∀ p, p.Prime → p∣L → p-1∣L) :
    (∃ d : ℕ, Odd d ∧ value d = m) ↔
      ∃ r < L, Odd r ∧ (r.gcd L).gcd (raw r) = m := by
  simp only [raw_value]
  exact OMA.BacherExactRange.finite_test raw hL ev ml
    (OMA.BacherExactRange.clipped_period raw (local_test closed)) exclude

theorem factorial_test (m : ℕ) (positive : 0 < m) :
    let L := (max 2 m).factorial
    (∃ d : ℕ, Odd d ∧ value d = m) ↔
      ∃ r < L, Odd r ∧ (r.gcd L).gcd (raw r) = m := by
  dsimp only
  refine finite_test (Nat.factorial_pos _) (Nat.dvd_factorial (by decide) (le_max_left ..))
    (Nat.dvd_factorial positive (le_max_right ..)) ?_
  intro p prime dvd
  have bound := prime.dvd_factorial.mp dvd
  have two := prime.two_le
  exact Nat.dvd_factorial (by omega) (by omega)

theorem prime_ray {L r : ℕ} (odd : Odd r)
    (closed : ∀ p, p.Prime → p∣L → p-1∣L) :
    let t := r.gcd L
    ∃ B : ℕ, ∀ s : ℕ, s.Prime → B<s → s ≡ r/t [MOD L/t] →
      Odd (t*s) ∧ t*s ≡ r [MOD L] ∧ value (t*s) = (r.gcd L).gcd (raw r) := by
  simp only [raw_value]
  exact OMA.BacherExactRange.prime_ray raw odd
    (OMA.BacherExactRange.clipped_period raw (local_test closed)) exclude

#print axioms factorial_test
#print axioms prime_ray
end OMA.BacherExactOriginal

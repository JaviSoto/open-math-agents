import SupportGrowthMestrovic
import PowerSumRegular284760

/-! Preserve any prescribed perfect-power coset while adjoining a new prime.
The return lemma makes the starting seed an actual perfect power whenever
the target exponent is coprime to the period of the seed. -/
namespace OMA.PerfectPowerSupportMestrovic
open Nat Finset
open private OMA.PowerSum284760.obstruction from PowerSum284760
open private OMA.PowerSumRegular284760.ico_range from PowerSumRegular284760

theorem extend (H : ℕ → ℕ → Prop)
    (period : ∀ {q a c}, q.Prime → a ≡ c [MOD 2*(q-1)] → H q a → H q c)
    {n p b : ℕ} (hn : 0<n) (pp : p.Prime) (hp : 5≤p) (hb : 0<b)
    (largest : ∀ q∈n.primeFactors, q≤p)
    (old : ∀ q∈n.primeFactors, H q n) (fresh : H p n) :
    ∃ h : ℕ, 0<h ∧ ∀ t : ℕ, 0<t →
      let N := n*(p^(h*t))^b
      N % 4 = n % 4 ∧ N.primeFactors = insert p n.primeFactors ∧
        ∀ q∈N.primeFactors, H q N := by
  obtain ⟨h,hh,base⟩ := OMA.SupportGrowthMestrovic.extend H period hn pp hp largest old fresh
  refine ⟨h,hh,fun t ht => ?_⟩
  simpa only [← pow_mul,mul_assoc] using base (t*b) (mul_pos ht hb)

theorem power_return {n L b r : ℕ} (hb : 0<b) (hr : 0<r) (cp : b.Coprime r)
    (period : n^r ≡ 1 [MOD L]) : ∃ t : ℕ, 0<t ∧ (n^t)^b ≡ n [MOD L] := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.mpr hr).ne'
  have pos : 0<b^(j+1) := pow_pos hb _
  have eb : b^(j+1) ≡ 1 [MOD r] := by simpa only [hj] using (Nat.ModEq.pow_totient cp)
  obtain ⟨w,hw⟩ := eb.symm.dvd'
  have he : b^(j+1)=r*w+1 := by omega
  have base := (period.pow w).mul_right n
  refine ⟨b^j,pow_pos hb _,?_⟩
  rw [← pow_mul,← pow_succ,he,pow_succ,pow_mul]
  simpa only [one_pow,one_mul] using base

theorem square_prime_power_denominator {p a : ℕ} (odd : Odd p) :
    p-1 ∣ (p^(2*a)-1)/2 := by
  obtain ⟨v,hv⟩ := odd
  have h : 1 ≡ p^2 [MOD 2*(p-1)] := by
    apply (Nat.modEq_iff_dvd' (show 0 < p^2 by exact pow_pos (by omega) _)).mpr
    refine ⟨v+1,?_⟩
    rw [hv, show 2*v+1-1=2*v by omega]
    have h' : (2*v+1)^2=2*(2*v)*(v+1)+1 := by ring
    omega
  have da : 2*(p-1)∣p^(2*a)-1 := by simpa only [← pow_mul,one_pow] using (h.pow a).dvd'
  obtain ⟨u,hu⟩ := da
  refine ⟨u,?_⟩
  rw [hu,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]

#print axioms extend
#print axioms power_return
#print axioms square_prime_power_denominator

/-- The least prime factor of the base supplies an obstruction for exponents
divisible by the Euler period. This already excludes the single power of n. -/
theorem least_prime_obstruction {x b : ℕ} (hx : 1<x) (ox : Odd x) (hb : 0<b)
    (multiple : (2*(x.minFac-1)).totient ∣ b) :
    ¬x^b ∣ ∑ i∈Icc 1 (x^b-1), i^((x^b-1)/2) := by
  let p := x.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have px : p∣x := Nat.minFac_dvd _
  have oddp : Odd p := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr ox).of_dvd_right px)
  have cp : x.Coprime (2*(p-1)) := by
    apply Nat.coprime_of_dvd
    intro q pr qx ql
    have pq : p≤q := Nat.minFac_le_of_dvd pr.two_le qx
    rcases pr.dvd_mul.mp ql with two|sub
    · exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt two qx) (Nat.coprime_two_left.mpr ox)
    · have pp2 : 2≤p := pp.two_le
      have qr : q≤p-1 := Nat.le_of_dvd (by omega) sub
      omega
  obtain ⟨t,ht⟩ := multiple
  have qe : x^b ≡ 1 [MOD 2*(p-1)] := by
    simpa only [ht,pow_mul,one_pow,p] using (Nat.ModEq.pow_totient cp).pow t
  have qr := qe.symm.dvd'
  obtain ⟨u,hu⟩ := qr
  have dv : p-1∣(x^b-1)/2 := ⟨u,by rw [hu,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]⟩
  have small : 3≤x := by obtain ⟨k,h⟩ := ox; omega
  have big : 3≤x^b := small.trans (Nat.le_self_pow hb.ne' _)
  have ex : 0<(x^b-1)/2 := by omega
  have pr : p∣x^b := px.trans (dvd_pow_self _ hb.ne')
  rw [show Icc 1 (x^b-1)=Ico 1 (x^b) by ext i;simp;omega,
    OMA.PowerSumRegular284760.ico_range (f:=fun i:ℕ=>i^((x^b-1)/2)) (by omega)
      (zero_pow ex.ne')]
  exact OMA.PowerSum284760.obstruction pp oddp ex dv _ (by omega) pr

#print axioms least_prime_obstruction
end OMA.PerfectPowerSupportMestrovic

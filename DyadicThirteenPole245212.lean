import DyadicEndpointLimits245212
import DyadicRationalEuler245212

/-! A close rational approximation to the Euler pole at dyadic order twelve
and least odd prime thirteen. The perturbation is controlled by 13^a. -/
namespace OMA.DyadicThirteenPole245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.DyadicOddPole245212
open scoped ArithmeticFunction.sigma

abbrev mass (a : ℕ) := OMA.DyadicEndpointPole245212.mass 13 a
abbrev lead (a : ℕ) := OMA.DyadicEndpointPole245212.lead 13 a

/-- A much smaller coefficient than the original prime power controls the
Euler pole, even when the exponent of thirteen is close to 8191. -/
theorem precision {a : ℕ} (long : 64≤a) (below : W (base 12 13 a)<H 12 13 a) :
    a < 8192 ∧ mass a ≤ 10^10 ∧ 0 < lead a ∧ lead a ≤ 100000 ∧
      mass a * G 12 13 a ≤ lead a * H 12 13 a ∧
      16*(mass a+1)^2*(lead a*H 12 13 a-mass a*G 12 13 a)<G 12 13 a := by
  obtain ⟨length, volume, defect⟩ := OMA.DyadicEndpointPole245212.identities
    (by decide : Nat.Prime 13) (by decide) below
  change a<8192 at length
  change H 12 13 a*144=13*mass a*13^a at volume
  change G 12 13 a*144+98305=13*lead a*13^a at defect
  have mass_bound : mass a≤10^10 := calc
    _ ≤ 8192*8192*144 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ length)
    _ ≤ _ := by decide
  have lead_pos : 0<lead a := by unfold lead OMA.DyadicEndpointPole245212.lead; omega
  have lead_bound : lead a≤100000 := calc
    _ ≤ 12*8192+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _
    _ ≤ _ := by decide
  have equality : (mass a*G 12 13 a)*144+mass a*98305=(lead a*H 12 13 a)*144 := by
    nlinarith only [congrArg (mass a*·) defect,congrArg (lead a*·) volume]
  have side : mass a*G 12 13 a≤lead a*H 12 13 a :=
    Nat.le_of_mul_le_mul_right (c:=144) (by omega) (by decide)
  have residual : (lead a*H 12 13 a-mass a*G 12 13 a)*144=mass a*98305 := by
    rw [Nat.sub_mul]; omega
  have magnitude : (16*(mass a+1)^2*mass a+1)*98305<13*13^a := calc
    _ ≤ (16*((10:ℕ)^10+1)^2*10^10+1)*98305 := by gcongr
    _ < 13*(13:ℕ)^64 := by decide +kernel
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) long)
  refine ⟨length,mass_bound,lead_pos,lead_bound,side,Nat.lt_of_mul_lt_mul_right (a:=144) ?_⟩
  rw [Nat.mul_assoc, residual]
  nlinarith only [magnitude,defect,Nat.le_mul_of_pos_left (13*13^a) lead_pos]

/-- There are fewer than 8192 anchor exponents. Beyond 63, the middle
prime is larger than six times the anchor length and has an explicit cap. -/
theorem window {a q r b d : ℕ} (long : 64≤a) (qr : q.Prime) (rr : r.Prime)
    (pq : 13<q) (ord : q<r) (bp : 0<b) (dp : 0<d)
    (hit : OeisA245212.a (base 12 13 a*q^b*r^d)=(σ 1 (base 12 13 a*q^b*r^d):ℤ)) :
    a<8192 ∧ 6*(a+1)≤q ∧ q≤2^52 ∧ (base 12 13 a).Coprime q ∧ (base 12 13 a).Coprime r ∧
      W (base 12 13 a)<H 12 13 a := by
  let h := base 12 13 a
  let tail := q^b*r^d
  let C := σ 0 tail
  have prefix_pos : 0<h := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have tail_gt : 1<tail := (Nat.one_lt_pow bp.ne' qr.one_lt).trans_le
    (Nat.le_mul_of_pos_right _ (pow_pos rr.pos _))
  have restated : OeisA245212.a (h*tail)=(σ 1 (h*tail):ℤ) := by
    simpa only [h,tail,mul_assoc] using hit
  have cop {s : ℕ} (sp : s.Prime) (large : 13<s) : h.Coprime s :=
    (((coprime_primes prime_two sp).mpr (by omega)).pow_left 12).mul_left
      (((coprime_primes (by decide : Nat.Prime 13) sp).mpr large.ne).pow_left a)
  have cq := cop qr pq
  have cr := cop rr (pq.trans ord)
  have ct : h.Coprime tail := (cq.pow_right b).mul_right (cr.pow_right d)
  have factors : tail.primeFactors={q,r} := by
    simp [tail,Nat.primeFactors_mul (pow_ne_zero _ qr.ne_zero) (pow_ne_zero _ rr.ne_zero),
      Nat.primeFactors_pow _ bp.ne',Nat.primeFactors_pow _ dp.ne',qr.primeFactors,rr.primeFactors]
  have num : tail.primeFactors.card=2 := by rw [factors]; simp [ord.ne]
  have below : W h<H 12 13 a := by
    by_contra! hi
    have above := Nat.mul_le_mul_right C hi
    have first := (OMA.CofactorHarmonic245212.gap prefix_pos tail_gt ct restated).1
    change W h*C+σ 1 h < H 12 13 a*C at first
    omega
  obtain ⟨length,M,V,_,_,_⟩ := precision long below
  have std := OMA.DyadicEndpointWindow245212.three (by decide : Nat.Prime 13) qr rr
    (by decide) pq ord bp dp hit
  have lower := std.1
  change 12*(a+1)≤2*q at lower
  have smallest : ∀ s ∈ tail.primeFactors, q ≤ s := by rw [factors]; simp [ord.le]
  have gap := OMA.DyadicEndpointWindow245212.original (by decide : Nat.Prime 13) qr (by decide)
    bp (pow_pos rr.pos _) (((coprime_primes qr rr).mpr ord.ne).pow_right d) ct smallest restated
  let w := lead a*C-98292
  have count := gap.1
  change 98292 < lead a*C at count
  have wp : 0<w := Nat.sub_pos_of_lt count
  have reward := gap.2.2 (Or.inl ⟨by decide,by omega⟩)
  change q*w ≤ 2*tail.primeFactors.card*(mass a*C) at reward
  rw [num] at reward
  have ratio : C≤98293*w := by
    have vw : w+98292=lead a*C := Nat.sub_add_cancel count.le
    nlinarith only [vw,Nat.le_mul_of_pos_left C V,Nat.le_mul_of_pos_right 98292 wp]
  have upper : q≤2^52 := by
    apply Nat.le_of_mul_le_mul_right (c:=w) _ wp
    have scale := Nat.mul_le_mul_left (4*mass a) ratio
    have cap := Nat.mul_le_mul_right (4*98293*w) M
    nlinarith only [reward,scale,cap,show 4*98293*(10:ℕ)^10≤2^52 by decide,Nat.zero_le w]
  exact ⟨length,by omega,upper,cq,cr,below⟩

#print axioms precision
#print axioms window
end OMA.DyadicThirteenPole245212

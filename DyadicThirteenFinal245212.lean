import DyadicThirteenCutoff245212
import DyadicThirteenShortWindow245212

/-! Combine the first exponent cutoff with the sharper middle-prime window. -/
namespace OMA.DyadicThirteenFinal245212
open Nat OMA.DyadicOddPole245212
open scoped ArithmeticFunction.sigma
set_option exponentiation.threshold 5200

theorem original {a q r b d : ℕ} (qr : q.Prime) (rr : r.Prime)
    (pq : 13<q) (ord : q<r) (bp : 0<b) (dp : 0<d)
    (hit : OeisA245212.a (2^12*13^a*q^b*r^d)=(σ 1 (2^12*13^a*q^b*r^d):ℤ)) :
    a<1340 := by
  by_contra! large
  have scope : 64≤a := by omega
  have coarse := OMA.DyadicThirteenCutoff245212.original qr rr pq ord bp dp hit
  have first := (OMA.DyadicThirteenPole245212.window scope qr rr pq ord bp dp hit).2.1
  have middle := OMA.DyadicThirteenShortWindow245212.middle scope coarse qr rr pq ord bp dp hit
  have ⟨b_max,d_max⟩ := OMA.DyadicThirteenHeight245212.lengths scope qr rr pq ord bp dp hit
  have ga : a+1≤2048 := coarse
  have gb : b+1≤2^167 := (Nat.succ_le_succ b_max).trans (by decide)
  have gd : d+1≤2^167 := (Nat.succ_le_succ d_max).trans (by decide)
  have gq : q≤2^17 := middle.trans ((Nat.mul_le_mul_left 51 ga).trans (by decide))
  have oct : (2:ℕ)^13-1≤q^3 := calc
    _ ≤ (21:ℕ)^3 := by decide
    _ ≤ _ := Nat.pow_le_pow_left (by omega) 3
  have physical := OMA.AdaptiveIntegerPhysical245212.original (J:=3) (by decide : 8≤12)
    (by decide : Nat.Prime 13) qr rr (by decide) pq ord (by omega) bp dp (by omega) oct hit
  have factor : 64*(13*2^13)*(a+1)*(b+1)*(d+1)*13^2*q^2≤2^410 := calc
    _ ≤ 64*(13*2^13)*2048*(2^167)*(2^167)*13^2*(2^17)^2 := by gcongr
    _ ≤ _ := by decide +kernel
  have upper : 13^a≤(2:ℕ)^4920 := by
    apply physical.trans
    simpa only [←pow_mul] using Nat.pow_le_pow_left factor 12
  have lower : (2:ℕ)^4958≤13^a := calc
    _ = ((2:ℕ)^74)^67 := by rw [←pow_mul]
    _ ≤ ((13:ℕ)^20)^67 := Nat.pow_le_pow_left (by decide +kernel) 67
    _ ≤ _ := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) large
  have impossible := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (lower.trans upper)
  omega

#print axioms original
end OMA.DyadicThirteenFinal245212

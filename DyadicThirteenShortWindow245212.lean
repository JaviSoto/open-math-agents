import DyadicThirteenPole245212
import RankThreeFourSmallHarmonic245212

/-! A linear middle-prime window in the surviving lower part of order twelve. -/
namespace OMA.DyadicThirteenShortWindow245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.DyadicOddPole245212
open OMA.DyadicThirteenPole245212 (mass lead)
open scoped ArithmeticFunction.sigma

theorem middle {a q r b d : ℕ} (long : 64≤a) (short : a<2048)
    (qr : q.Prime) (rr : r.Prime) (pq : 13<q) (ord : q<r) (bp : 0<b) (dp : 0<d)
    (hit : OeisA245212.a (base 12 13 a*q^b*r^d)=(σ 1 (base 12 13 a*q^b*r^d):ℤ)) :
    q≤51*(a+1) := by
  let h := base 12 13 a
  let A := W h
  let Z := H 12 13 a
  let G0 := G 12 13 a
  let C := (b+1)*(d+1)
  let S := σ 1 h
  let E := G0*C-S
  let v := lead a
  let x := 13*13^a
  have hp : 0<h := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  obtain ⟨_,_,_,qc,rc,below⟩ := OMA.DyadicThirteenPole245212.window long qr rr pq ord bp dp hit
  have Gp : 0<G0 := Nat.sub_pos_of_lt below
  have C4 : 4≤C := Nat.mul_le_mul (show 2≤b+1 by omega) (show 2≤d+1 by omega)
  have Cp : 0<C := by omega
  obtain ⟨positive,cap⟩ := OMA.RankThreeFourSmallHarmonic245212.count_cap hp qr rr qc rc ord bp dp hit
  change S<G0*C at positive
  change q*E≤2*Z*C at cap
  have sum : A+G0=Z := Nat.add_sub_of_le below.le
  have source : A*C+S<Z*C := by
    nlinarith only [positive,congrArg (·*C) sum]
  obtain ⟨_,vol,gap⟩ := OMA.DyadicEndpointPole245212.identities
    (by decide : Nat.Prime 13) (by decide) below
  change Z*144=13*mass a*13^a at vol
  change G0*144+98305=13*v*13^a at gap
  rw [Nat.mul_right_comm 13 (mass a)] at vol
  rw [Nat.mul_right_comm 13 v] at gap
  change Z*144=x*mass a at vol
  change G0*144+98305=x*v at gap
  have exactGap := (OMA.DyadicEndpointWindow245212.exact_gap
    (by decide : Nat.Prime 13) (by decide) Cp source).2
  change 98292<98305*C ∧ 144*(Z*C-(A*C+S))+(98305*C-98292)=x*(v*C-98292) at exactGap
  have equal : E=Z*C-(A*C+S) := by
    have res := Nat.sub_add_cancel positive.le
    have res' := Nat.sub_add_cancel source.le
    dsimp only [E] at res ⊢
    nlinarith only [res,res',congrArg (·*C) sum]
  rw [←equal] at exactGap
  have v_min : 73729≤v := by
    change 73729≤12*(8192-(a+1))+1
    omega
  have raw_min : 28561≤x := by
    change 13*13^3≤13*13^a
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have small : 3*98292≤v*C := by
    nlinarith only [Nat.mul_le_mul_right C v_min,Nat.mul_le_mul_left 73719 C4,Nat.zero_le C]
  have wider : 10*C≤v*C-3*98292 := by
    nlinarith only [Nat.mul_le_mul_right C v_min,Nat.mul_le_mul_left 73719 C4,
      Nat.sub_add_cancel small]
  have compensated : 98305*C≤x*(v*C-3*98292) := calc
    _ ≤ (x*10)*C := Nat.mul_le_mul_right _ (by omega)
    _ = x*(10*C) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ wider
  have count : 2*G0*C≤3*E := by
    have first : 98292≤v*C := (by decide : 98292≤3*98292).trans small
    nlinarith only [exactGap.2,congrArg (·*(2*C)) gap,
      Nat.sub_add_cancel exactGap.1.le,congrArg (x*·) (Nat.sub_add_cancel first),
      congrArg (x*·) (Nat.sub_add_cancel small),compensated]
  have Hcap : Z≤17*(a+1)*G0 := by
    have w : (1179648:ℕ)+10000≤17*v := by omega
    have z : 17*98305≤10000*x := by omega
    have t : x*1179648≤(17*G0)*144 := by
      nlinarith only [Nat.mul_le_mul_right x w,z,gap]
    have ident : mass a=1179648*(a+1) := by change 8192*(a+1)*144=_; ring
    apply Nat.le_of_mul_le_mul_right (c:=144) _ (by decide)
    rw [ident] at vol
    nlinarith only [Nat.mul_le_mul_right (a+1) t,vol]
  have total : q*G0≤3*Z := by
    apply Nat.le_of_mul_le_mul_right (c:=C) _ Cp
    nlinarith only [Nat.mul_le_mul_left q count,Nat.mul_le_mul_left 3 cap]
  apply Nat.le_of_mul_le_mul_right (c:=G0) _ Gp
  nlinarith only [total,Nat.mul_le_mul_left 3 Hcap]

#print axioms middle
end OMA.DyadicThirteenShortWindow245212

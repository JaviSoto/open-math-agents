import HalfCubicKorselt284759

/-! A repeated Korselt prime in a Conjecture 15 counterexample requires
a second Bernoulli digit at its own prime index. -/
namespace OMA.HalfCubicRepeated284759
open Nat Finset
open private OMA.PrimePowerMestrovic.crt from PrimePowerMestrovic

theorem second_digit {n p:ℕ} (res:n%4=3) (hp:p.Prime) (large:11≤p)
    (ps:p^2∣n) (korselt:p-1∣n-1) (hit:n^3∣∑i∈Icc 1 (n-1),i^((n-1)/2)) :
    p^2∣(bernoulli ((p-3)/2)).num.natAbs := by
  have pn: p∣n:=(dvd_pow_self p (by decide : 2≠0)).trans ps
  have np:=Nat.le_of_dvd (by omega : 0<n) pn
  have pr:=(OMA.HalfCubicKorselt284759.prime_divisor res hp pn korselt hit).1
  let e:=(n-3)/2
  let t:=(p-3)/2
  have nf:n=2*e+3:=by dsimp [e];omega
  have pf:p=2*t+3:=by dsimp [t];omega
  have op:=hp.odd_of_ne_two (by omega)
  have en:Even e:=⟨e/2,by omega⟩
  have te:Even t:=⟨t/2,by omega⟩
  have first:n≡p [MOD p]:=(Nat.modEq_zero_iff_dvd.mpr pn).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).symm
  have c1:e≡t [MOD p]:=by
    apply Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.mpr op)
    apply Nat.ModEq.add_right_cancel' 3
    simpa only [←nf,←pf] using first
  obtain ⟨k,hk⟩:=korselt
  have ko:Odd k:=by
    rcases Nat.even_or_odd k with ke|od
    · obtain ⟨a,ha⟩:=ke;obtain ⟨b,hb⟩:=op
      rw [show p-1=2*b by omega,ha,show 2*b*(a+a)=4*(b*a) by ring] at hk
      omega
    · exact od
  obtain ⟨j,hj⟩:=ko
  rw [show k=2*j+1 by omega,mul_add,mul_one,show (p-1)*(2*j)=2*((p-1)*j) by ring] at hk
  have c2:e≡t [MOD p-1]:=by
    rw [show e=t+(p-1)*j by omega,mul_comm (p-1) j]
    exact Nat.modEq_add_mul_modulus_iff.mpr .rfl |>.symm
  have unit:¬p∣e:=by
    intro d
    have d3:p∣3:=(Nat.dvd_add_right (dvd_mul_of_dvd_right d 2)).mp (nf ▸ pn)
    have :=Nat.le_of_dvd (by decide : 0<3) d3;omega
  have u1:¬p∣e+1:=by
    intro d
    have one:p∣1:=(Nat.dvd_add_right (dvd_mul_of_dvd_right d 2)).mp (by rwa [show 2*(e+1)+1=n by omega])
    exact hp.not_dvd_one one
  exact OMA.PrimePowerMestrovic.transfer hp (by omega) (by decide : 0<2)
    (by omega) (by omega) (by omega) (by omega) en te unit u1
    (by intro d;have :=Nat.le_of_dvd (by omega : 0<t+1) d;omega)
    (by intro d;have :=Nat.le_of_dvd (by omega : 0<t) d;omega)
    (OMA.PrimePowerMestrovic.crt hp c1 c2) (ps.trans ((OMA.CubicBernoulliAll284759.half_all res).mp hit))

#print axioms second_digit
end OMA.HalfCubicRepeated284759

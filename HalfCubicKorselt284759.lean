import CubicDivisorDescent284759
import BernoulliList284759

/-! A Korselt prime divisor of a Meštrović Conjecture 15 example must itself
be a prime example. This applies to all prime powers and Carmichael numbers
in the relevant residue class. -/
namespace OMA.HalfCubicKorselt284759
open Nat Finset
open private OMA.QuarticIff284760.not_regular_den from QuarticIff284760

theorem prime_divisor {n p:ℕ} (res:n%4=3) (hp:p.Prime) (pn:p∣n) (korselt:p-1∣n-1)
    (hit:n^3∣∑i∈Icc 1 (n-1),i^((n-1)/2)) :
    p%4=3 ∧ p^3∣∑i∈Icc 1 (p-1),i^((p-1)/2) := by
  have npos:0<n:=by omega
  have num:=(OMA.CubicBernoulliAll284759.half_all res).mp hit
  have np:=Nat.le_of_dvd npos pn
  by_cases bn:11≤n
  · let e:=(n-3)/2
    let t:=(p-3)/2
    have nf:n=2*e+3:=by dsimp [e];omega
    have en:Even e:=⟨(n-3)/4,by dsimp [e];omega⟩
    have on:Odd n:=⟨n/2,by omega⟩
    have op:=Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr on).of_dvd_right pn)
    have bp:=hp.two_le
    have p3:3≤p:=by obtain ⟨u,hu⟩:=op;omega
    have pf:p=2*t+3:=by obtain ⟨u,hu⟩:=op;dsimp [t];omega
    obtain ⟨k,hk⟩:=korselt
    have ko:Odd k:=by
      rcases Nat.even_or_odd k with ev|od
      · obtain ⟨a,ha⟩:=ev
        obtain ⟨b,hb⟩:=op
        have pe:p-1=2*b:=by omega
        rw [pe,ha,show 2*b*(a+a)=4*(b*a) by ring] at hk
        omega
      · exact od
    obtain ⟨j,hj⟩:=ko
    rw [show k=2*j+1 by omega,mul_add,mul_one,show (p-1)*(2*j)=2*((p-1)*j) by ring] at hk
    have eq:e=t+(p-1)*j:=by omega
    have pr:p%4=3:=by
      obtain ⟨a,ha⟩:=op
      have tw:p-1=2*a:=by omega
      rw [tw,show 2*a*j=2*(a*j) by ring] at eq
      obtain ⟨b,hb⟩:=en
      omega
    refine ⟨pr,(OMA.CubicBernoulliAll284759.half_all pr).mpr ?_⟩
    have cong:e≡t [MOD p-1]:=by rw [eq, mul_comm (p-1) j];exact Nat.modEq_add_mul_modulus_iff.mpr .rfl |>.symm
    let _ : Fact p.Prime:=⟨hp⟩
    have factor:p∣(bernoulli e).num.natAbs:=pn.trans num
    have reg:=OMA.QuarticIff284760.not_regular_den (by omega : 0<e) en factor
    have not3:p≠3:=by
      rintro rfl;apply reg;simpa using en.two_dvd
    have large:7≤p:=by omega
    have unit:¬p∣e:=by
      intro d
      have d2:p∣2*e:=dvd_mul_of_dvd_right d 2
      have d3:p∣3:=(Nat.dvd_add_right d2).mp (nf ▸ pn)
      have :=Nat.le_of_dvd (by decide : 0<3) d3;omega
    have unit1:¬p∣e+1:=by
      intro d
      have d2:p∣2*(e+1):=dvd_mul_of_dvd_right d 2
      have one:p∣1:=(Nat.dvd_add_right d2).mp (by rwa [show 2*(e+1)+1=n by omega])
      exact hp.not_dvd_one one
    have send {v:ℕ} (vl:2<v) (ve:Even v) (v1:¬p∣v+1) (ok:¬p-1∣v) (cv:e≡v [MOD p-1]) :
        p∣(bernoulli v).num.natAbs:=by
      have c:e≡v [MOD (p^1).totient]:=by simpa only [pow_one,Nat.totient_prime hp] using cv
      simpa only [pow_one] using OMA.PrimePowerMestrovic.transfer hp (by omega) (by decide : 0<1)
        (by omega) vl (by omega) (by omega) en ve unit unit1 v1 ok c (by simpa only [pow_one] using factor)
    by_cases seven:p=7
    · have tg:t=2:=by simp [t,seven]
      have r:=send (v:=8) (by decide) (by decide) (by rw [seven];decide) (by rw [seven];decide)
        (cong.trans (by rw [tg,seven];decide))
      rw [seven] at r
      have v:=OMA.BernoulliList284759.sound (N:=9) (j:=8) 210
        [210,-105,35,0,-7,0,5,0,-7] (by decide +kernel) (by decide)
      norm_num [OMA.BernoulliList284759.coeff] at v
      have val:bernoulli 8=(-1:ℚ)/30:=by linarith
      rw [val] at r
      norm_num at r
    · have vl:2<t:=by omega
      exact send vl ⟨t/2,by omega⟩
        (by intro d;have :=Nat.le_of_dvd (by omega : 0<t+1) d;omega)
        (by intro d;have :=Nat.le_of_dvd (by omega : 0<t) d;omega) cong
  · have ns:n=3∨n=7:=by omega
    exfalso;rcases ns with rfl|rfl <;> revert hit <;> decide +kernel

theorem prime_power {p a:ℕ} (hp:p.Prime) (ha:0<a) (res:p^a%4=3)
    (hit:(p^a)^3∣∑i∈Icc 1 (p^a-1),i^((p^a-1)/2)) :
    p%4=3 ∧ p^3∣∑i∈Icc 1 (p-1),i^((p-1)/2) :=
  prime_divisor res hp (dvd_pow_self _ ha.ne') (Nat.sub_one_dvd_pow_sub_one ..) hit

#print axioms prime_divisor
#print axioms prime_power
end OMA.HalfCubicKorselt284759

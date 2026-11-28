import PrimePowerMestrovic
import CubicSmallPrimeFilter284759
import CubicBernoulliAll284759

/-! The quartic test at a prime is equivalent to the cubic test at its
square. Any cubic success with a repeated Korselt prime descends to the
quartic test at that prime. -/
namespace OMA.CubicPrimeSquare284759
open Nat Finset
open private OMA.PrimePowerMestrovic.crt from PrimePowerMestrovic

private theorem local_iff {p n:ℕ} (hp:p.Prime) (large:7≤p) (on:Odd n)
    (pn:p∣n) (korselt:p-1∣n-1) :
    p^2∣(bernoulli (n-3)).num.natAbs ↔ p^2∣(bernoulli (p-3)).num.natAbs := by
  have np:=Nat.le_of_dvd on.pos pn
  have po:=hp.odd_of_ne_two (by omega)
  have evenIndex {m:ℕ} (om:Odd m) (lo:7 ≤ m) : Even (m-3):=by
    obtain ⟨j,h⟩:=om;exact ⟨j-1,by omega⟩
  have diff {m k:ℕ} (pm:p∣m) (mp:p ≤ m) (low:0<k) (high:k<p) : ¬p∣m-k:=by
    intro d
    have pk:p∣k:=(Nat.dvd_add_left d).mp (by rwa [Nat.add_sub_of_le (by omega : k ≤ m)])
    have :=Nat.le_of_dvd low pk;omega
  have np0:n≡p [MOD p]:=(Nat.modEq_zero_iff_dvd.mpr pn).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).symm
  have np1:n≡p [MOD p-1]:=by
    have s: n-1≡p-1 [MOD p-1]:=(Nat.modEq_zero_iff_dvd.mpr korselt).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (p-1))).symm
    simpa only [Nat.sub_add_cancel (by omega : 1≤n),Nat.sub_add_cancel hp.one_le] using s.add_right 1
  have cong:=Nat.ModEq.sub_right (show 3≤n by omega) (show 3≤p by omega) (OMA.PrimePowerMestrovic.crt hp np0 np1)
  have smaller:=Nat.ModEq.sub_right (show 3≤n by omega) (show 3≤p by omega) np1
  have reg:¬p-1∣p-3:=by intro d;have :=Nat.le_of_dvd (by omega : 0<p-3) d;omega
  have rn:¬p-1∣n-3:=fun d=>reg (Nat.modEq_zero_iff_dvd.mp (smaller.symm.trans (Nat.modEq_zero_iff_dvd.mpr d)))
  have n3:=diff pn np (by decide : 0<3) (by omega)
  have p3:=diff (dvd_refl p) (le_refl p) (by decide : 0<3) (by omega)
  have n2:¬p∣(n-3)+1:=by rw [show n-3+1=n-2 by omega];exact diff pn np (by decide) (by omega)
  have p2:¬p∣(p-3)+1:=by rw [show p-3+1=p-2 by omega];exact diff (dvd_refl p) (le_refl p) (by decide) (by omega)
  constructor
  · exact OMA.PrimePowerMestrovic.transfer hp (by omega) (by decide : 0<2) (by omega) (by omega)
      (by omega) (by omega) (evenIndex on (by omega)) (evenIndex po large) n3 n2 p2 reg cong
  · exact OMA.PrimePowerMestrovic.transfer hp (by omega) (by decide : 0<2) (by omega) (by omega)
      (by omega) (by omega) (evenIndex po large) (evenIndex on (by omega)) p3 p2 n2 rn cong.symm

theorem repeated_korselt {p n:ℕ} (hp:p.Prime) (pos:0<n) (sq:p^2∣n) (korselt:p-1∣n-1)
    (hit:n^3∣∑i∈Icc 1 (n-1),i^(n-2)) : p^4∣∑i∈Ico 1 p,i^(p-2) := by
  have pn: p∣n:=(dvd_pow_self p (by decide : 2≠0)).trans sq
  obtain ⟨on,num⟩:=(OMA.CubicBernoulliAll284759.original_all pos).mp hit
  by_cases large:7≤p
  · exact (OMA.QuarticAll284760.all_iff hp.pos).mpr ⟨hp.odd_of_ne_two (by omega),
      (local_iff hp large on pn korselt).mp (sq.trans num)⟩
  · have h:=OMA.CubicSmallPrimeFilter284759.options on hp (by omega) pn hit
    rcases h with h|h|h <;> obtain ⟨h,_⟩:=h <;> omega

theorem prime_square {p:ℕ} (hp:p.Prime) :
    (p^2)^3∣∑i∈Icc 1 (p^2-1),i^(p^2-2) ↔ p^4∣∑i∈Ico 1 p,i^(p-2) := by
  have kp:p-1∣p^2-1:=Nat.sub_one_dvd_pow_sub_one ..
  refine ⟨repeated_korselt hp (pow_pos hp.pos _) (dvd_refl _) kp,?_⟩
  intro hit
  by_cases large:7≤p
  · obtain ⟨op,num⟩:=(OMA.QuarticAll284760.all_iff hp.pos).mp hit
    exact (OMA.CubicBernoulliAll284759.original_all (pow_pos hp.pos _)).mpr ⟨op.pow,
      (local_iff hp large op.pow (dvd_pow_self _ (by decide : 2≠0)) kp).mpr num⟩
  · have lb:=hp.two_le
    interval_cases p <;> revert hit <;> decide +kernel

theorem prime_power {p a:ℕ} (hp:p.Prime) (ha:2≤a)
    (hit:(p^a)^3∣∑i∈Icc 1 (p^a-1),i^(p^a-2)) : p^4∣∑i∈Ico 1 p,i^(p-2) :=
  repeated_korselt hp (pow_pos hp.pos _) (pow_dvd_pow p ha) (Nat.sub_one_dvd_pow_sub_one ..) hit

#print axioms prime_square
#print axioms repeated_korselt
#print axioms prime_power
end OMA.CubicPrimeSquare284759

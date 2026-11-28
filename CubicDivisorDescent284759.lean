import CubicPrimeSquare284759

/-! When h divides n, the prime-power parts of the periods of B_(n-3)
are already built into n-h. Only congruences modulo p-1 remain to test.
In particular cubic hits on the powers of a prime form an initial segment. -/
namespace OMA.CubicDivisorDescent284759
open Nat Finset
open private OMA.QuarticIff284760.not_regular_den from QuarticIff284760

private theorem power_room {p:ℕ} (large:7≤p) (b:ℕ) : b+6≤p^(b+1) := by
  induction b with
  | zero => simpa using (by omega : 6≤p)
  | succ b ih =>
    rw [pow_succ]
    have :=Nat.mul_le_mul ih large
    omega

theorem divisor {n h:ℕ} (pos:0<n) (hp0:0<h) (hn:h∣n)
    (agree:∀p:ℕ,p.Prime → p∣h → n≡h [MOD p-1])
    (hit:n^3∣∑i∈Icc 1 (n-1),i^(n-2)) : h^3∣∑i∈Icc 1 (h-1),i^(h-2) := by
  obtain ⟨on,num⟩:=(OMA.CubicBernoulliAll284759.original_all pos).mp hit
  have oh:=Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr on).of_dvd_right hn)
  apply (OMA.CubicBernoulliAll284759.original_all hp0).mpr
  refine ⟨oh,(Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_⟩
  intro p k pp pk
  cases k with
  | zero => simp
  | succ b =>
    have ph: p∣h:=(dvd_pow_self p (Nat.succ_ne_zero _)).trans pk
    have pn:=ph.trans hn
    have large:7≤p:=by
      by_contra! tiny
      have hrow:=OMA.CubicSmallPrimeFilter284759.options on pp (by omega) pn hit
      rcases hrow with hrow|hrow|hrow <;> obtain ⟨x,_⟩:=hrow <;> omega
    have lo:=Nat.le_of_dvd hp0 pk
    have room:=power_room large b
    have nh:=Nat.le_of_dvd pos hn
    have ep:Even (n-3):=by obtain ⟨u,hu⟩:=on;exact ⟨u-1,by omega⟩
    have et:Even (h-3):=by obtain ⟨u,hu⟩:=oh;exact ⟨u-1,by omega⟩
    have bounds:=Nat.le_of_dvd hp0 ph
    have diff {m k:ℕ} (pm:p∣m) (big:p ≤ m) (lk:0<k) (uk:k<p) : ¬p∣m-k:=by
      intro d
      have pk':p∣k:=(Nat.dvd_add_left d).mp (by rwa [Nat.add_sub_of_le (by omega : k ≤ m)])
      have :=Nat.le_of_dvd lk pk';omega
    have u1:¬p∣n-3+1:=by rw [show n-3+1=n-2 by omega];exact diff pn (by omega) (by decide) (by omega)
    have u2:¬p∣h-3+1:=by rw [show h-3+1=h-2 by omega];exact diff ph bounds (by decide) (by omega)
    have ppow:p^b∣h:=(pow_dvd_pow p (Nat.le_succ _)).trans pk
    have same:n≡h [MOD p^b]:=(Nat.modEq_zero_iff_dvd.mpr (ppow.trans hn)).trans (Nat.modEq_zero_iff_dvd.mpr ppow).symm
    have smaller:=agree p pp ph
    have total:n≡h [MOD (p^(b+1)).totient]:=by
      rw [Nat.totient_prime_pow_succ pp]
      apply (Nat.modEq_and_modEq_iff_modEq_mul (((Nat.coprime_self_sub_right pp.one_le).mpr (by simp)).pow_left b)).mp
      exact ⟨same,smaller⟩
    let _ : Fact p.Prime:=⟨pp⟩
    have noN:=OMA.QuarticIff284760.not_regular_den (by omega : 0<n-3) ep (pn.trans num)
    have sub:=Nat.ModEq.sub_right (by omega : 3≤n) (by omega : 3≤h) smaller
    have noH:¬p-1∣h-3:=fun d=>noN (Nat.modEq_zero_iff_dvd.mp (sub.trans (Nat.modEq_zero_iff_dvd.mpr d)))
    exact OMA.PrimePowerMestrovic.transfer pp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ep et (diff pn (by omega) (by decide) (by omega)) u1 u2 noH
      (Nat.ModEq.sub_right (by omega) (by omega) total) (pk.trans (hn.trans num))

theorem tower {p a b:ℕ} (pp:p.Prime) (ba:b≤a)
    (hit:(p^a)^3∣∑i∈Icc 1 (p^a-1),i^(p^a-2)) :
    (p^b)^3∣∑i∈Icc 1 (p^b-1),i^(p^b-2) := by
  apply divisor (pow_pos pp.pos _) (pow_pos pp.pos _) (pow_dvd_pow p ba) _ hit
  intro q qp qd
  have eq:q=p:=(Nat.prime_dvd_prime_iff_eq qp pp).mp (qp.dvd_of_dvd_pow qd)
  subst q
  have base:p≡1 [MOD p-1]:=((Nat.modEq_iff_dvd' pp.one_le).mpr (dvd_refl (p-1))).symm
  have one (k:ℕ):p^k≡1 [MOD p-1]:=by simpa using base.pow k
  exact (one a).trans (one b).symm

#print axioms divisor
#print axioms tower
end OMA.CubicDivisorDescent284759

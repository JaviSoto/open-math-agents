import AltHarmonicSunSource
import AlternatingProgression262136

/-! A difference of reciprocal powers at coprime denominators can be a unit
fraction only for the usual telescoping dyad. -/
namespace OMA.AlternatingDyad262136
open Finset OMA.S_oeis_a262136

theorem unit_fraction {x y m z : ℕ} (xp : 0<x) (xy : x<y) (cop : x.Coprime y)
    (mp : 0 < m) (zp : 0 < z) (eq : 1/(x:ℚ)^m-1/(y:ℚ)^m=1/(z:ℚ)) :
    m=1 ∧ y=x+1 ∧ z=x*y := by
  have yp : 0<y := by omega
  have grow : x^m<y^m := Nat.pow_lt_pow_left xy mp.ne'
  let D := y^m-x^m
  have den : D*z=x^m*y^m := by
    have xc : (0:ℚ)<x := by exact_mod_cast xp
    have yc : (0:ℚ)<y := by exact_mod_cast yp
    have zc : (0:ℚ)<z := by exact_mod_cast zp
    field_simp at eq
    exact_mod_cast (show ((D:ℕ):ℚ)*z=(x:ℚ)^m*y^m by
      dsimp [D]; push_cast [Nat.cast_sub grow.le]; linarith only [eq])
  have cps := cop.pow m m
  have left : D.Coprime (x^m) := (Nat.coprime_sub_self_left grow.le).mpr cps.symm
  have right : D.Coprime (y^m) := (Nat.coprime_self_sub_left grow.le).mpr cps
  have one : D=1 := Nat.eq_one_of_dvd_coprimes (left.mul_right right) (dvd_refl _) ⟨z,den.symm⟩
  have diff : y^m=x^m+1 := by dsimp [D] at one;omega
  have me : m=1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero mp.ne'
    by_contra! bad
    have kp : 0<k := by omega
    have gt := Nat.pow_lt_pow_left xy kp.ne'
    have lt := Nat.mul_le_mul (show x^k+1≤y^k by omega) (show x+1≤y by omega)
    rw [pow_succ,pow_succ] at diff
    nlinarith only [lt,diff,Nat.zero_le (x^k),xp]
  rw [me,pow_one,pow_one] at diff den
  exact ⟨me,diff,by simpa [one] using den⟩

private theorem small_lock {w z : ℚ} (sw : |w|<1/2) (sz : |z|≤1/2)
    (fr : Int.fract w=Int.fract z) : w=z := by
  obtain ⟨t,ht⟩ := Int.fract_eq_fract.mp fr
  obtain ⟨wl,wu⟩ := abs_lt.mp sw
  obtain ⟨zl,zu⟩ := abs_le.mp sz
  have l : (-1:ℤ)<t := by exact_mod_cast (by linarith : (-1:ℚ)<t)
  have h : t<(1:ℤ) := by exact_mod_cast (by linarith : (t:ℚ)<1)
  have zt : t=0 := by omega
  simpa [zt] using sub_eq_zero.mp (by simpa [zt] using ht : w-z=0)

private theorem power_dyad (j m r : ℕ) (r1 : r ≤ 1) :
    T 1 0 m r j (j+1)=(-1:ℚ)^(j-r*j)*(1/(j:ℚ)^m-1/((j:ℚ)+1)^m) := by
  rw [T,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,show j+1+1-j=2 by omega]
  have rj := Nat.mul_le_mul_right j r1
  simp only [one_mul] at rj
  simp [sum_range_succ,show j+1-r*j=j-r*j+1 by omega,pow_succ,div_eq_mul_inv]
  ring

/-- Under Sun's exact admissibility and both sign conventions, no interval of
two terms can share its fractional part with any singleton. -/
theorem original {u v m r j s : ℕ} (vu : v<u) (mp : 0 < m) (cop : u.Coprime v)
    (nontrivial : 1 < max u m) (r1 : r ≤ 1) (ja : Adm2 u v j (j+1)) (sa : Adm2 u v s s) :
    Int.fract (T u v m r j (j+1)) ≠ Int.fract (T u v m r s s) := by
  obtain ⟨jp,jk,ad⟩ := ja
  obtain ⟨sp,ss,as'⟩ := sa
  by_cases u1 : 1 < u
  · exact AlternatingProgression262136.progression_mixed u1 vu cop mp r1 jp jk ad sp ss as'
      (by exact ⟨1,by omega⟩) (by exact ⟨0,by omega⟩)
  have un : u=1 := by omega
  have vn : v=0 := by omega
  subst u; subst v
  have j2 : 2 ≤ j := ad (by omega) (by decide)
  let D := 1/(j:ℚ)^m-1/((j:ℚ)+1)^m
  have jm : (0:ℚ)<(j:ℚ)^m := by positivity
  have sm : (0:ℚ)<(s:ℚ)^m := by positivity
  have grow : (j:ℚ)^m < ((j:ℚ)+1)^m := pow_lt_pow_left₀ (by linarith) (by positivity) mp.ne'
  have dp : 0<D := sub_pos.mpr (one_div_lt_one_div_of_lt jm grow)
  have cap {x : ℕ} (x2 : 2 ≤ x) : 1/(x:ℚ)^m ≤ 1/2 := by
    have h : 2 ≤ x^m := (Nat.le_self_pow mp.ne' x).trans' x2
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast h
  have ds : D < 1/2 := (sub_lt_self _ (by positivity)).trans_le (cap j2)
  have dabs : |T 1 0 m r j (j+1)|=D := by
    rw [power_dyad _ _ _ r1,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos dp]
  have sf : T 1 0 m r s s=(-1:ℚ)^(s-r*s)/(s:ℚ)^m := by simp [T]
  have sabs : |T 1 0 m r s s| = 1/(s:ℚ)^m := by
    rw [sf,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos sm]
  intro fr
  by_cases s1 : s=1
  · subst s
    have int : T 1 0 m r 1 1=(((-1:ℤ)^(1-r*1):ℤ):ℚ) := by simp [sf]
    rw [int,Int.fract_intCast] at fr
    obtain ⟨l,hl⟩ := Int.fract_eq_zero_iff.mp fr
    rw [← hl] at dabs
    have bounds := abs_lt.mp (dabs.trans_lt ds)
    have low : (-1:ℤ)<l := by exact_mod_cast (by linarith : (-1:ℚ)<l)
    have hi : l<(1:ℤ) := by exact_mod_cast (by linarith : (l:ℚ)<1)
    have zz : l=0 := by omega
    simp [zz] at dabs; linarith
  · have e := small_lock (dabs.trans_lt ds) (sabs.le.trans (cap (by omega))) fr
    rw [e,sabs] at dabs
    have d := unit_fraction (x:=j) (y:=j+1) (m:=m) (z:=s^m) (by omega) (by omega)
      (by simp) mp (by positivity) (by simpa [D] using dabs.symm)
    omega

#print axioms unit_fraction
#print axioms original
end OMA.AlternatingDyad262136

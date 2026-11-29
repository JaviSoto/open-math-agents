import FixedLeastPair245212

/-! In the seven-adic family the large prefix power cancels from a
last-prime roof: an affine denominator that is positive is at least
7^a / 72, under a polynomial size condition on the other parameters. -/
namespace OMA.SevenAffineGap245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.FixedLeastPair245212
open OMA.RankThreeFourSmallFar245212 (leading)
open OMA.RankThreeFourSmallAffine245212 (du dc)
open scoped ArithmeticFunction.sigma
open private OMA.Large245212.moments from LargeExact245212

theorem coefficients (a : ℕ) :
    let h := 2^6*7^a
    W h = wt 7 6 a ∧ σ 1 h = sg 7 6 a ∧ h*σ 0 h = ta 7 6 a := by
  dsimp only
  have seven : Nat.Prime 7 := by decide
  have cop := ((coprime_primes prime_two seven).mpr (by decide)).pow_left 6 |>.pow_right a
  refine ⟨?_,?_,?_⟩
  · rw [wt, w_mult.map_mul_of_coprime cop, ←(OMA.Large245212.moments prime_two 6).2,
      ←(OMA.Large245212.moments seven a).2]
  · rw [sg, isMultiplicative_sigma.map_mul_of_coprime cop, ←(OMA.Large245212.moments prime_two 6).1,
      ←(OMA.Large245212.moments seven a).1]
  · rw [isMultiplicative_sigma.map_mul_of_coprime cop, sigma_zero_apply_prime_pow prime_two,
      sigma_zero_apply_prime_pow seven, ta, OMA.Large245212.tax, OMA.Large245212.tax]
    ring

private theorem prefixResidues {a : ℕ} :
    (36*(wt 7 6 a:ℤ) ≡ 769 [ZMOD (7:ℤ)^a]) ∧
    (36*(sg 7 6 a:ℤ) ≡ -762 [ZMOD (7:ℤ)^a]) ∧
    (36*(2*(ta 7 6 a:ℤ)) ≡ 0 [ZMOD (7:ℤ)^a]) := by
  have seven : Nat.Prime 7 := by decide
  have loc := OMA.ComplementaryLocal245212.moments seven a
  norm_num at loc
  have wtwo : OMA.Large245212.wt 2 6=769 := by decide +kernel
  have stwo : OMA.Large245212.sig 2 6=127 := by decide +kernel
  have w : 36*(wt 7 6 a:ℤ) =
      769+769*(7*(((a:ℤ)+1)*6-1))*(7:ℤ)^a := by
    rw [wt,wtwo,Nat.cast_mul,Nat.cast_ofNat,(OMA.Large245212.moments seven a).2]
    linear_combination 769*loc.2
  have s : 36*(sg 7 6 a:ℤ) = -762+5334*(7:ℤ)^a := by
    rw [sg,stwo,Nat.cast_mul,Nat.cast_ofNat,(OMA.Large245212.moments seven a).1]
    linear_combination 762*loc.1
  have t : 36*(2*(ta 7 6 a:ℤ)) = 32256*((a:ℤ)+1)*(7:ℤ)^a := by
    unfold ta OMA.Large245212.tax
    push_cast
    ring
  constructor
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-769*(7*(((a:ℤ)+1)*6-1)),by rw [w];ring⟩
  constructor
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-5334,by rw [s];ring⟩
  · apply Int.modEq_zero_iff_dvd.mpr
    exact ⟨32256*((a:ℤ)+1),by rw [t];ring⟩

theorem bounds {a p b c : ℕ} (pp : 7 < p) (bp : 0 < b) (cp : 0 < c)
    (budget : 1538*p^2*(b+1)*(c+1) ≤ 7^a) :
    let L := leading (wt 7 6 a) (sg 7 6 a) (2*ta 7 6 a) p c b
    L≠0 ∧ (0<L → ((7^a/72:ℕ):ℤ) ≤ L) := by
  let P : ℤ := p
  let B : ℤ := (b:ℤ)+1
  let C : ℤ := (c:ℤ)+1
  let m : ℤ := 7^a
  let L := leading (wt 7 6 a) (sg 7 6 a) (2*ta 7 6 a) p c b
  let r := P*(769*C*(1-(P-1)*B)+762*(P-1))
  have form : 36*L ≡ r [ZMOD m] := by
    have eq : 36*L =
        (36*(2*(ta 7 6 a:ℤ)))*(C*(P-1)^2*B) +
        (36*(wt 7 6 a:ℤ))*(P*C*(1-(P-1)*B)) -
        (36*(sg 7 6 a:ℤ))*(P*(P-1)) := by
      dsimp [L,leading,du,dc,P,B,C]
      push_cast
      ring
    rw [eq]
    obtain ⟨w,s,h⟩ := prefixResidues (a:=a)
    have calcMod := ((h.mul_right (C*(P-1)^2*B)).add
      (w.mul_right (P*C*(1-(P-1)*B)))).sub (s.mul_right (P*(P-1)))
    convert calcMod using 1
    dsimp [r]
    ring
  have p1 : 1 ≤ P-1 := by dsimp [P];omega
  have p0 : 0 < P := by dsimp [P];omega
  have b2 : 2 ≤ B := by dsimp [B];omega
  have c2 : 2 ≤ C := by dsimp [C];omega
  have edge : P-1 ≤ (P-1)*B-1 := by
    nlinarith only [p1,mul_le_mul_of_nonneg_left b2 (show 0≤P-1 by omega)]
  have spread : 2*(P-1) ≤ C*((P-1)*B-1) :=
    mul_le_mul c2 edge (by omega) (by omega)
  have inside : 769*C*(1-(P-1)*B)+762*(P-1)<0 := by
    nlinarith only [p1,spread]
  have neg : r<0 := mul_neg_of_pos_of_neg p0 inside
  have openBound : 0 < 769*P^2*B*C+r := by
    have id : 769*P^2*B*C+r=769*P*C*(1+B)+762*P*(P-1) := by dsimp [r];ring
    rw [id]
    exact add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (by positivity) (by omega))
  have bound : 1538*P^2*B*C ≤ m := by
    dsimp [P,B,C,m]
    exact_mod_cast budget
  have near : -m < 2*r := by nlinarith only [openBound,bound]
  have mp : 0 < m := by dsimp [m]; positivity
  change L≠0 ∧ (0<L → ((7^a/72:ℕ):ℤ) ≤ L)
  constructor
  · intro zero
    rw [zero,mul_zero] at form
    exact neg.ne (Int.eq_zero_of_abs_lt_dvd (Int.modEq_zero_iff_dvd.mp form.symm)
      (by rw [abs_of_neg neg];omega))
  · intro positive
    obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp form.symm
    have tpos : 1 ≤ t := by
      by_contra! no
      have nonpos := mul_nonpos_of_nonneg_of_nonpos mp.le (show t≤0 by omega)
      linarith only [ht,nonpos,positive,neg]
    have floor := Nat.div_mul_le_self (7^a) 72
    have boundFloor : ((7^a/72:ℕ):ℤ)*72 ≤ m := by dsimp [m]; exact_mod_cast floor
    nlinarith only [ht,near,mul_le_mul_of_nonneg_left tpos mp.le,boundFloor]

#print axioms bounds
end OMA.SevenAffineGap245212

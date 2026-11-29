import RankThreePowerPrefix245212
import FixedLeastPair245212

/-! At three odd primes their two-unit separations sharpen the uniform
first-prime Euler bound to p < 3k for k ≥ 3. -/
namespace OMA.RankThreeDyadicPrimeCap245212
open Nat OMA.Smooth245212 OMA.OddFaces245212 OMA.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
open private OMA.Large245212.moments from LargeExact245212

private theorem dyadic_moments (k : ℕ) : W2 k=k*2^(k+1)+1 ∧ 2*T2 k=(k+1)*2^(k+1) := by
  have pos : 1 ≤ (2:ℕ)^(k+1) := Nat.succ_le_iff.mpr (pow_pos (by decide) _)
  have mass : k*2^(k+1)+1+(2^(k+1)-1)=2*((k+1)*2^k) := by
    calc
      _ = k*2^(k+1)+((2^(k+1)-1)+1) := by ac_rfl
      _ = 2*((k+1)*2^k) := by rw [Nat.sub_add_cancel pos,pow_succ]; ring
  constructor
  · simp only [W2, OMA.Large245212.wt, OMA.Large245212.sig, OMA.Large245212.tax,
      show 2-1=1 by decide,Nat.div_one]
    omega
  · unfold T2 OMA.Large245212.tax
    rw [pow_succ]
    ring

private theorem exp_large {k : ℕ} (hk : 3≤k) : 3*k+7≤2^(k+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases large : 3≤k
    · have prev := ih large
      rw [pow_succ]
      omega
    · have : k=2 := by omega
      subst k
      decide

private theorem limit_form {s : ℕ} (hs : 1<s) : limitX s=(s:ℚ)/((s:ℚ)-1) := by
  rw [limitX,X]
  simp only [Y]
  have h : (1:ℚ)<s := by exact_mod_cast hs
  field_simp [sub_ne_zero.mpr h.ne']
  ring

private theorem threshold {k : ℕ} (hk : 3≤k) :
    (W2 k:ℚ)*(limitX (3*k+1)*limitX (3*k+3)*limitX (3*k+5)) < 2*(T2 k:ℚ) := by
  let x : ℚ := 3*(k:ℚ)+2
  let E : ℚ := (2^(k+1):ℕ)
  have nx : 11≤x := by
    have h : (3:ℚ)≤k := by exact_mod_cast hk
    dsimp [x]
    linarith
  have ep : x+5≤E := by dsimp [x,E]; exact_mod_cast exp_large hk
  let num := (x-1)*(x+1)*(x+3)
  let den := (x-2)*x*(x+2)
  have form : ((k:ℚ)+1)*den-(k:ℚ)*num=(x-2)*(x+1) := by dsimp [x,num,den]; ring
  have low : num < (x+5)*((x-2)*(x+1)) := by
    have dif : 0<(x+1)*(x-7) := mul_pos (by linarith only [nx]) (by linarith only [nx])
    dsimp only [num]
    nlinarith only [dif]
  have big : num < E*((x-2)*(x+1)) := low.trans_le
    (mul_le_mul_of_nonneg_right ep (mul_nonneg (by linarith) (by linarith)))
  have strict : ((k:ℚ)*E+1)*num < ((k:ℚ)+1)*E*den := by
    rw [←form] at big
    nlinarith only [big]
  obtain ⟨w,t⟩ := dyadic_moments k
  have tq : 2*(T2 k:ℚ)=((k:ℚ)+1)*E := by dsimp [E]; exact_mod_cast t
  have wq : (W2 k:ℚ)=(k:ℚ)*E+1 := by dsimp [E]; exact_mod_cast w
  rw [wq,tq,limit_form (by omega),limit_form (by omega),limit_form (by omega)]
  push_cast
  have a : (0:ℚ)<x-2 := by linarith
  have b : (0:ℚ)<x := by linarith
  have c : (0:ℚ)<x+2 := by linarith
  rw [show 3*(k:ℚ)+1=x-1 by dsimp [x];ring, show 3*(k:ℚ)+3=x+1 by dsimp [x];ring,
    show 3*(k:ℚ)+5=x+3 by dsimp [x];ring,
    show x-1-1=x-2 by ring, show x+1-1=x by ring, show x+3-1=x+2 by ring]
  field_simp [a,b,c]
  dsimp only [num,den] at strict
  nlinarith only [strict]

theorem least_bound {k p q r a b c : ℕ} (hk : 3≤k) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (odd : 2<p) (pq : p<q) (qr : q<r) (ap : 0<a)
    (hit : OeisA245212.a (2^k*p^a*q^b*r^c)=(σ 1 (2^k*p^a*q^b*r^c):ℤ)) : p<3*k := by
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have qo := Nat.odd_iff.mp (qp.odd_of_ne_two (by omega))
  have ro := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
  have bound : p≤3*k := by
    by_contra! high
    have pcmp := cap_anti (show 1<3*k+1 by omega) (show 3*k+1≤p by omega)
    have qcmp := cap_anti (show 1<3*k+3 by omega) (show 3*k+3≤q by omega)
    have rcmp := cap_anti (show 1<3*k+5 by omega) (show 3*k+5≤r by omega)
    have cmp := mul_le_mul (mul_le_mul pcmp qcmp (x_nonneg qp.one_lt none) (x_nonneg (by omega) none))
      rcmp (x_nonneg rp.one_lt none) (mul_nonneg (x_nonneg (by omega) none) (x_nonneg (by omega) none))
    have necessary := (necessary pp qp rp odd pq qr ap hit).1
    exact (necessary.trans (mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg _))).not_gt (threshold hk)
  refine lt_of_le_of_ne bound (fun eq => ?_)
  have three : 3∣p := eq.symm ▸ dvd_mul_right 3 k
  have impossible := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp three
  omega

private theorem dyadic_lower (k : ℕ) : 2*(k:ℚ) ≤ ((k:ℚ)+1)*X 2 (some k) := by
  have x := x_factor Nat.prime_two k
  have w := (dyadic_moments k).1
  rw [←(OMA.Large245212.moments Nat.prime_two k).2] at x
  change _ = (W2 k:ℚ) at x
  rw [w] at x
  push_cast at x
  rw [pow_succ] at x
  have asMul : (((k:ℚ)+1)*X 2 (some k))*(2:ℚ)^k = 2*(k:ℚ)*(2:ℚ)^k+1 := by
    nlinarith only [x]
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0<(2:ℚ)^k)).mp
  linarith only [asMul]

private theorem weight_first {p : ℕ} (hp : p.Prime) : (2*(p:ℚ))*X p (some 1)=2*(p:ℚ)+1 := by
  have x := x_factor hp 1
  rw [w_pow hp,Finset.sum_range_succ _ 1,Finset.sum_range_one] at x
  push_cast at x
  norm_num at x
  linarith only [x]

private theorem weight_two {p : ℕ} (hp : p.Prime) (d : ℕ) :
    ((d:ℚ)+3)*(p:ℚ)^2*X p (some (d+2)) ≥
      ((d:ℚ)+3)*(p:ℚ)^2+((d:ℚ)+2)*p+(d:ℚ)+1 := by
  have x := x_factor hp (d+2)
  rw [w_pow hp,Finset.sum_range_succ _ (d+2),Finset.sum_range_succ _ (d+1),Finset.sum_range_succ _ d] at x
  push_cast at x
  have nonneg : (0:ℚ) ≤ ∑ i∈Finset.range d, (p:ℚ)^i*((i:ℚ)+1) := by positivity
  rw [pow_add (p:ℚ) d 2,pow_succ (p:ℚ) d] at x
  have base : (0:ℚ)<(p:ℚ)^d := by have := hp.pos; positivity
  apply (mul_le_mul_iff_of_pos_right base).mp
  nlinarith only [x,nonneg]

/-- Prefix constraints that also hold when there are more than three odd primes. -/
theorem prefix_caps {k p a t : ℕ} (pp : p.Prime) (odd : 2<p) (ap : 0<a) (tp : 0<t)
    (cop : (2^k*p^a).Coprime t)
    (hit : OeisA245212.a (2^k*p^a*t)=(σ 1 (2^k*p^a*t):ℤ)) : k<2*p ∧ (p≤k → a≤p) := by
  have forbid {i j : ℕ} (i1 : i≤k) (j1 : j≤a) := OMA.FixedLeastPair245212.veto pp odd tp cop hit i1 j1
  have ppq : 0<(p:ℚ) := by exact_mod_cast pp.pos
  have dy : k < 2*p := by
    by_contra! large
    have v := forbid large ap
    have left := dyadic_lower (2*p)
    push_cast at left
    have z := weight_first pp
    have nonneg := x_nonneg pp.one_lt (some 1)
    have both := mul_le_mul_of_nonneg_right left nonneg
    have strict := mul_lt_mul_of_pos_left v (show (0:ℚ)<2*(p:ℚ)+1 by positivity)
    nlinarith only [both,strict,z]
  refine ⟨dy,?_⟩
  intro big
  by_contra! large
  have v := forbid big (show p+1≤a by omega)
  have d : p-1+2=p+1 := by omega
  have dcast : ((p-1:ℕ):ℚ)=(p:ℚ)-1 := Nat.cast_sub pp.one_le
  have small := weight_two pp (p-1)
  rw [d,dcast] at small
  have product : (p:ℚ)+1 ≤ (p:ℚ)*X p (some (p+1)) := by
    apply (mul_le_mul_iff_of_pos_right (show (0:ℚ)<((p:ℚ)+2)*p by positivity)).mp
    nlinarith only [small]
  have add := mul_le_mul_of_nonneg_right (dyadic_lower p) (x_nonneg pp.one_lt (some (p+1)))
  have strict := mul_lt_mul_of_pos_left v (show (0:ℚ)<(p:ℚ)+1 by positivity)
  nlinarith only [add,strict,product]

#print axioms least_bound
#print axioms prefix_caps
end OMA.RankThreeDyadicPrimeCap245212

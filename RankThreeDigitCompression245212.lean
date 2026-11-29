import Mathlib

/-! Two exact powers can be omitted from a digit comparison when the
leading coefficient is a nonzero integer and absorbs all three tails. -/
namespace OMA.RankThreeDigitCompression245212

def value (z p head fixed moving const : ℤ) :=
  head*z*p + (fixed*p + moving*z + const)

theorem sign {z p r head fixed moving const : ℤ}
    (r1 : 1 ≤ r) (zz : 4*r ≤ z) (pp : 4*r ≤ p)
    (hf : |fixed| ≤ r) (hm : |moving| ≤ r) (hc : |const| ≤ r) (ne : head ≠ 0) :
    0 < value z p head fixed moving const ↔ 0 < head := by
  have zp : 0 < z*p := mul_pos (by omega) (by omega)
  have zm : 0 ≤ z := by omega
  have pm : 0 ≤ p := by omega
  let tail := fixed * p + moving * z + const
  have first : 4 * (|fixed| * p) ≤ z * p := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 4 * |fixed| ≤ z by omega) pm]
  have second : 4 * (|moving| * z) ≤ z * p := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 4 * |moving| ≤ p by omega) zm]
  have third : 4 * |const| ≤ z * p := (show 4 * |const| ≤ z by omega).trans
    (le_mul_of_one_le_right zm (by omega))
  have bound : |tail| ≤ |fixed| * p + |moving| * z + |const| := by
    have pair := abs_add_le (fixed*p) (moving*z)
    rw [abs_mul,abs_of_nonneg pm,abs_mul,abs_of_nonneg zm] at pair
    exact (abs_add_le (fixed*p+moving*z) const).trans (add_le_add pair le_rfl)
  have small : |tail| < z*p := by linarith only [first,second,third,bound,zp]
  rw [value, mul_assoc]
  change 0 < head*(z*p)+tail ↔ 0 < head
  constructor
  · intro pos
    by_contra! wrong
    have left := mul_le_mul_of_nonneg_right (show head ≤ -1 by omega) zp.le
    nlinarith only [left,pos,le_abs_self tail,small]
  · intro pos
    have right := mul_le_mul_of_nonneg_right (show 1 ≤ head by omega) zp.le
    nlinarith only [right,neg_abs_le tail,small]

/-- A strictly interior ceiling computed from the leading numerator and
denominator also gives the exact digit. The caller uses the full division
when one of the two leading comparisons is an equality. -/
theorem digit {z p r n d nf nm nt df dm dt q : ℤ}
    (r1 : 1 ≤ r) (zz : 4*r ≤ z) (pp : 4*r ≤ p)
    (lo : d*(q-1) < n) (hi : n < d*q)
    (lf : |nf-(q-1)*df| ≤ r) (lm : |nm-(q-1)*dm| ≤ r) (lt : |nt-(q-1)*dt| ≤ r)
    (rf : |q*df-nf| ≤ r) (rm : |q*dm-nm| ≤ r) (rt : |q*dt-nt| ≤ r) :
    value z p d df dm dt*(q-1) < value z p n nf nm nt ∧
      value z p n nf nm nt < value z p d df dm dt*q := by
  have left := (sign r1 zz pp lf lm lt (show n-(q-1)*d ≠ 0 by
    rw [mul_comm (q-1) d]
    exact sub_ne_zero.mpr lo.ne')).mpr (by rw [mul_comm (q-1) d]; exact sub_pos.mpr lo)
  have right := (sign r1 zz pp rf rm rt (show q*d-n ≠ 0 by
    rw [mul_comm q d]
    exact sub_ne_zero.mpr hi.ne')).mpr (by rw [mul_comm q d]; exact sub_pos.mpr hi)
  constructor
  · have eq : value z p (n-(q-1)*d) (nf-(q-1)*df) (nm-(q-1)*dm) (nt-(q-1)*dt) =
        value z p n nf nm nt-value z p d df dm dt*(q-1) := by unfold value; ring
    rwa [eq, sub_pos] at left
  · have eq : value z p (q*d-n) (q*df-nf) (q*dm-nm) (q*dt-nt) =
        value z p d df dm dt*q-value z p n nf nm nt := by unfold value; ring
    rwa [eq, sub_pos] at right

#print axioms digit

/-- Discard a common low-order part of the three coefficients. Outward-rounded
endpoint comparisons certify the ceiling without any assumptions on the primes. -/
theorem interval_digit {z w s g rw rs rg e q : ℤ}
    (zpos : 0 < z) (ep : 0 ≤ e) (qp : 1 ≤ q)
    (hw : 0 ≤ rw ∧ rw < z) (hs : 0 ≤ rs ∧ rs < z) (hg : 0 ≤ rg ∧ rg < z)
    (lo : (q-1)*(g*(e+1)-s+e+1) < w*e+s)
    (hi : w*e+s+e+1 < q*(g*(e+1)-s-1)) :
    let n := (w*z+rw)*e+(s*z+rs)
    let d := (g*z+rg)*(e+1)-(s*z+rs)
    (q-1)*d < n ∧ n < q*d := by
  let n := (w*z+rw)*e+(s*z+rs)
  let d := (g*z+rg)*(e+1)-(s*z+rs)
  let a := w*e+s
  let b := g*(e+1)-s
  have ez : 0 ≤ e+1 := by omega
  have qw : 0 ≤ q-1 := by omega
  have upperN : n ≤ (a+e+1)*z := by
    dsimp [n,a]
    nlinarith only [mul_le_mul_of_nonneg_right hw.2.le ep, hs.2.le]
  have lowerN : a*z ≤ n := by
    dsimp [a,n]
    nlinarith only [mul_nonneg hw.1 ep, hs.1]
  have upperD : d ≤ (b+e+1)*z := by
    dsimp [d,b]
    nlinarith only [mul_le_mul_of_nonneg_right hg.2.le ez, hs.1]
  have lowerD : (b-1)*z ≤ d := by
    dsimp [d,b]
    nlinarith only [mul_nonneg hg.1 ez, hs.2.le]
  change (q-1)*d < n ∧ n < q*d
  constructor
  · calc
      _ ≤ (q-1)*((b+e+1)*z) := mul_le_mul_of_nonneg_left upperD qw
      _ = ((q-1)*(b+e+1))*z := by ring
      _ < a*z := mul_lt_mul_of_pos_right lo zpos
      _ ≤ n := lowerN
  · calc
      _ ≤ (a+e+1)*z := upperN
      _ < (q*(b-1))*z := mul_lt_mul_of_pos_right hi zpos
      _ = q*((b-1)*z) := by ring
      _ ≤ q*d := mul_le_mul_of_nonneg_left lowerD (by omega)

#print axioms interval_digit

/-- An integral leading coefficient decides a comparison once the full
power exceeds the tail. At an exact leading boundary the tail decides. -/
theorem sign_from_single_power {head power tail : ℤ} (bound : |tail| < power) :
    0 < head*power+tail ↔ if head=0 then 0<tail else 0<head := by
  have wp : 0<power := (abs_nonneg tail).trans_lt bound
  by_cases zero : head=0
  · simp [zero]
  rw [if_neg zero]
  constructor
  · intro positive
    by_contra! neg
    have grows := mul_le_mul_of_nonneg_right (show head≤ -1 by omega) wp.le
    linarith only [grows, positive, le_abs_self tail, bound]
  · intro positive
    have grows := mul_le_mul_of_nonneg_right (show 1≤head by omega) wp.le
    linarith only [grows, neg_abs_le tail, bound]

#print axioms sign_from_single_power
end OMA.RankThreeDigitCompression245212

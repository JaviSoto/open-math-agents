import HeightLocal245212
import PositiveBilinearGap245212

/-! A positive gap below the last-prime limiting moment. The first two
prime powers remain exact throughout. -/
namespace OMA.LastPrimeMoment245212
open OMA.Smooth245212 OMA.Height245212
open scoped ArithmeticFunction.sigma

def lastGap (A S H p q a b c : ℕ) : ℚ :=
  H-(A:ℚ)*X p (some a)*X q (some b)-(S:ℚ)*Y p (some a)*Y q (some b)/((c:ℚ)+1)

theorem terminal {r c : ℕ} (hp : 1<r) (hc : 0<c) :
    0<X r (some c)-1 ∧ (X r (some c)-1)*((r:ℚ)-1)≤1 ∧
    0≤Y r (some c)-1/((c:ℚ)+1) ∧ (Y r (some c)-1/((c:ℚ)+1))*((r:ℚ)-1)≤1 := by
  have rr : (1:ℚ)<r := by exact_mod_cast hp
  have pp:=sub_pos.mpr rr
  have oo : Y r (some c)<1:=by simpa [y_avg hp] using OMA.Abundance245212.y_strict hp hc
  have lo : 1/((c:ℚ)+1)≤Y r (some c) := by
    rw [y_avg hp];apply div_le_div_of_nonneg_right _ (by positivity)
    simpa using (Finset.single_le_sum (f:=fun i : ℕ=>(r:ℚ)⁻¹^i) (fun i _=>by positivity)
      (show 0∈Finset.range (c+1) by simp))
  have hi : Y r (some c)≤yr r c := by rw [localY hp];linarith only [mul_nonneg pp.le (err_pos hp c).le]
  have xform : X r (some c)-1=(1-Y r (some c))/((r:ℚ)-1) := by unfold X;ring
  have yf : (yr r c-1/((c:ℚ)+1))*((r:ℚ)-1)=1/((c:ℚ)+1) := by
    unfold yr;field_simp [pp.ne'];ring
  rw [xform,div_mul_cancel₀ _ pp.ne']
  refine ⟨div_pos (sub_pos.mpr oo) pp,by linarith only [y_nonneg hp (some c)],sub_nonneg.mpr lo,?_⟩
  calc _ ≤ (yr r c-1/((c:ℚ)+1))*((r:ℚ)-1) := mul_le_mul_of_nonneg_right (sub_le_sub_right hi _) pp.le
       _ = _ := yf
       _ ≤ 1 := (div_le_one (by positivity)).mpr (by simp)

theorem interval {p q r a b c A S H : ℕ} (pp : 1<p) (qp : 1<q) (rp : 1<r)
    (ap : 0<a) (bp : 0<b) (cp : 0<c) (wp : 0<A)
    (hit : (A:ℚ)*(X p (some a)*X q (some b)*X r (some c))+
      (S:ℚ)*(Y p (some a)*Y q (some b)*Y r (some c))=H) :
    0<lastGap A S H p q a b c ∧ lastGap A S H p q a b c*((r:ℚ)-1)≤4*A+S := by
  obtain ⟨xp,xu,yl,yu⟩:=terminal rp cp
  have pX : 0<X p (some a) := by rw [localX pp];linarith only [(x_range pp ap).1,(err_pos pp a).le]
  have qX : 0<X q (some b) := by rw [localX qp];linarith only [(x_range qp bp).1,(err_pos qp b).le]
  have xx:=mul_pos pX qX
  have yy:=mul_nonneg (y_nonneg pp (some a)) (y_nonneg qp (some b))
  have xm : X p (some a)*X q (some b)≤4 := by
    calc _ ≤ (2:ℚ)*2 := mul_le_mul (x_range pp ap).2 (x_range qp bp).2 qX.le (by norm_num)
         _ = _ := by norm_num
  have ym : Y p (some a)*Y q (some b)≤1 := by
    simpa using mul_le_mul (y_one pp (some a)) (y_one qp (some b)) (y_nonneg qp _) (show (0:ℚ)≤1 by norm_num)
  have form : lastGap A S H p q a b c=(A:ℚ)*(X p (some a)*X q (some b))*(X r (some c)-1)+
      (S:ℚ)*(Y p (some a)*Y q (some b))*(Y r (some c)-1/((c:ℚ)+1)) := by unfold lastGap;rw [←hit];ring
  have Ap : (0:ℚ)<A:=by exact_mod_cast wp
  rw [form]
  constructor
  · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos Ap xx) xp) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) yy) yl)
  · nlinarith only [mul_le_mul_of_nonneg_left xu (mul_nonneg Ap.le xx.le),
      mul_le_mul_of_nonneg_left yu (mul_nonneg (Nat.cast_nonneg S : (0:ℚ)≤S) yy),
      mul_le_mul_of_nonneg_left xm Ap.le,mul_le_mul_of_nonneg_left ym (Nat.cast_nonneg S : (0:ℚ)≤S)]

end OMA.LastPrimeMoment245212

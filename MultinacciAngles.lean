import Mathlib

/-! Root-of-unity labels for the roots of the k-step Fibonacci polynomial. -/
noncomputable section
namespace OMA.Multinacci

open Complex Metric Set
open scoped Real NNReal

/-- The characteristic polynomial evaluated at a point. -/
def value {R : Type*} [CommRing R] (k : ℕ) (z : R) : R :=
  z ^ k - ∑ j ∈ Finset.range k, z ^ j

private def exponent (k : ℕ) (z : ℂ) : ℂ := -((k : ℂ)⁻¹) * log (2-z)
private def step (k : ℕ) (ω z : ℂ) : ℂ := ω * exp (exponent k z)

private lemma realPart {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 ≤ (2-z).re := by
  have := re_le_norm z
  norm_num
  linarith

private lemma baseNorm {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 ≤ ‖2-z‖ :=
  (realPart hz).trans (re_le_norm _)

private lemma re_exponent (k : ℕ) (z : ℂ) :
    (exponent k z).re = -(k : ℝ)⁻¹ * Real.log ‖2-z‖ := by
  rw [exponent, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul,Complex.log_re]

private lemma stepNorm {k : ℕ} {ω z : ℂ} (hω : ‖ω‖=1) (hz : ‖z‖≤1) :
    ‖step k ω z‖≤1 := by
  rw [step,norm_mul,hω,one_mul,norm_exp,re_exponent,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.log_nonneg (baseNorm hz))

private lemma disk_fix {k : ℕ} (hk : 2≤k) {ω : ℂ} (hω : ‖ω‖=1) :
    ∃ z : ℂ, ‖z‖≤1 ∧ step k ω z=z := by
  have hreal : (2:ℝ) ≤ k := by exact_mod_cast hk
  have dk : (0:ℝ) < k := by linarith
  have frac : (k:ℝ)⁻¹ ≤ 1/2 := by rw [inv_eq_one_div,div_le_div_iff₀ dk (by norm_num)]; linarith
  let D := closedBall (0:ℂ) 1
  have disk (z : ℂ) : z∈D ↔ ‖z‖≤1 := by simp [D,mem_closedBall,dist_eq_norm]
  have der (z : ℂ) (hz : z∈D) :
      HasDerivAt (step k ω) (step k ω z * (k:ℂ)⁻¹ * (2-z)⁻¹) z := by
    have hslit : 2-z ∈ slitPlane := Or.inl (lt_of_lt_of_le zero_lt_one (realPart ((disk z).1 hz)))
    have L := (hasDerivAt_log hslit).comp z ((hasDerivAt_id z).const_sub (2:ℂ))
    convert! ((L.const_mul (-(k:ℂ)⁻¹)).cexp.const_mul ω) using 1
    simp [step,exponent]
    ring
  have lip : LipschitzOnWith (1/2:ℝ≥0) (step k ω) D := by
    apply (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun z hz => (der z hz).hasDerivWithinAt)
    intro z hz
    have hn := (disk z).1 hz
    have invbase : ‖2-z‖⁻¹ ≤ 1 := (inv_le_one_of_one_le₀ (baseNorm hn))
    have h : ‖step k ω z * (k:ℂ)⁻¹ * (2-z)⁻¹‖ ≤ 1/2 := by
      simp only [norm_mul,norm_inv,Complex.norm_natCast]
      have hmul := mul_le_mul (mul_le_mul (stepNorm (k:=k) hω hn) frac (by positivity)
        (by norm_num)) invbase (inv_nonneg.mpr (norm_nonneg _)) (by norm_num : 0≤1*(1/2:ℝ))
      simpa using hmul
    exact_mod_cast h
  have maps : MapsTo (step k ω) D D := fun z hz => (disk _).2 (stepNorm hω ((disk z).1 hz))
  obtain ⟨z,hz,fix,_,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete maps
    (show ContractingWith (1/2 : ℝ≥0) _ from ⟨by norm_num,fun x y => lip x.2 y.2⟩)
    ((disk 0).2 (by simp)) (by simp)
  exact ⟨z,(disk z).1 hz,fix⟩

/-- The disk of radius one about two subtends a half-angle of π/6 at zero. -/
theorem disk_angle {z : ℂ} (hz : ‖z‖<1) : |(2-z).arg| < Real.pi/6 := by
  have hr := realPart hz.le
  have bn := baseNorm hz.le
  have zsq := Complex.sq_norm z
  have wsq := Complex.sq_norm (2-z)
  norm_num [normSq_apply] at zsq wsq
  have hsmall : z.re*z.re+z.im*z.im<1 := by nlinarith [norm_nonneg z]
  have hgeom : (2*|z.im|)^2 < ‖2-z‖^2 := by
    nlinarith [sq_nonneg (2*z.re-1),sq_abs z.im]
  have hs : |(2-z).im/‖2-z‖| < 1/2 := by
    rw [abs_div,abs_of_nonneg (norm_nonneg _),div_lt_iff₀ (by linarith : 0<‖2-z‖)]
    norm_num
    have hh := (sq_lt_sq₀ (by positivity : 0≤2*|z.im|) (norm_nonneg (2-z))).mp hgeom
    linarith
  rw [arg_of_re_nonneg (by linarith)]
  have asin : Real.arcsin (1/2)=Real.pi/6 := by
    rw [←Real.sin_pi_div_six,Real.arcsin_sin] <;> linarith [Real.pi_pos]
  have ⟨lo,hi⟩ := abs_lt.mp hs
  apply abs_lt.mpr
  constructor
  · rw [←asin,←Real.arcsin_neg]
    apply Real.arcsin_lt_arcsin <;> linarith
  · rw [←asin]
    apply Real.arcsin_lt_arcsin <;> linarith

private lemma outer {k : ℕ} (hk : 2≤k) :
    ∃ b : ℝ, 1<b ∧ b<2 ∧ value k (b:ℂ)=0 := by
  have cont : Continuous (value k : ℝ → ℝ) := by unfold value; fun_prop
  have v1 : value k (1:ℝ)<0 := by simp [value]; exact_mod_cast hk
  have v2 : value k (2:ℝ)=1 := by
    have := geom_sum_mul (2:ℝ) k
    simp only [show (2:ℝ)-1=1 by norm_num,mul_one] at this
    dsimp [value]; linarith
  obtain ⟨b,hb,zer⟩ := intermediate_value_Icc (show (1:ℝ)≤2 by norm_num)
    cont.continuousOn (show (0:ℝ)∈Icc (value k 1) (value k 2) from ⟨v1.le,by rw [v2]; norm_num⟩)
  refine ⟨b,lt_of_le_of_ne hb.1 ?_,lt_of_le_of_ne hb.2 ?_,?_⟩
  · rintro rfl; linarith
  · rintro rfl; linarith
  · simpa [value] using congrArg (fun x : ℝ => (x:ℂ)) zer

private lemma nontrivial_slot {k : ℕ} (hk : 2≤k) {ω : ℂ}
    (hω : ‖ω‖=1) (unit : ω^k=1) (ne : ω≠1) :
    ∃ z : ℂ, ∃ δ : ℝ, value k z=0 ∧ 0<‖z‖ ∧ ‖z‖<1 ∧
      z=(‖z‖:ℂ)*ω*exp ((δ:ℂ)*I) ∧ |δ|<Real.pi/(6*k) := by
  obtain ⟨z,hz,fix⟩ := disk_fix hk hω
  have kpos : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have kn : (k:ℂ)≠0 := by exact_mod_cast (show k≠0 by omega)
  have zn : z≠1 := by
    rintro rfl
    exact ne (by simpa [step,exponent,show (2:ℂ)-1=1 by norm_num] using fix)
  have bnon : (2:ℂ)-z≠0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (baseNorm hz))
  have smaller : ‖z‖<1 := by
    by_contra! h
    have nz1 := le_antisymm hz h
    have hnorm := congrArg norm fix
    rw [step,norm_mul,hω,one_mul,norm_exp,re_exponent,nz1,Real.exp_eq_one_iff] at hnorm
    have base1 : ‖2-z‖=1 := by
      have lg := (mul_eq_zero.mp hnorm).resolve_left (neg_ne_zero.mpr (inv_ne_zero kpos.ne'))
      rw [←Real.exp_log (lt_of_lt_of_le zero_lt_one (baseNorm hz)),lg,Real.exp_zero]
    have zsq := Complex.sq_norm z
    have wsq := Complex.sq_norm (2-z)
    rw [nz1] at zsq
    rw [base1] at wsq
    norm_num [normSq_apply] at zsq wsq
    apply zn
    apply Complex.ext <;> norm_num
    · nlinarith
    · nlinarith [sq_nonneg (z.re-1),sq_nonneg z.im]
  have equation : z^k*(2-z)=1 := by
    calc
      _ = (step k ω z)^k*(2-z) := by rw [fix]
      _ = exp ((k:ℂ)*exponent k z)*(2-z) := by rw [step,mul_pow,unit,one_mul,exp_nat_mul]
      _ = (2-z)⁻¹*(2-z) := by
        rw [show (k:ℂ)*exponent k z = -log (2-z) by unfold exponent; field_simp,
          exp_neg,exp_log bnon]
      _ = 1 := inv_mul_cancel₀ bnon
  have poly : value k z=0 := by
    apply (mul_eq_zero.mp (show value k z*(z-1)=0 by
      unfold value
      linear_combination -equation - geom_sum_mul z k)).resolve_right (sub_ne_zero.mpr zn)
  have δeq : (exponent k z).im = -(k:ℝ)⁻¹*(2-z).arg := by
    rw [exponent,← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_neg,
      Complex.im_ofReal_mul, Complex.log_im]
  refine ⟨z,(exponent k z).im,poly,?_,smaller,?_,?_⟩
  · rw [←fix,step,norm_mul,hω,one_mul,norm_exp]; positivity
  · have nz : ‖z‖ = Real.exp (exponent k z).re := by
      calc
        _ = ‖step k ω z‖ := by rw [fix]
        _ = _ := by rw [step,norm_mul,hω,one_mul,norm_exp]
    have polarExp : exp (exponent k z) = (Real.exp (exponent k z).re : ℂ) *
        exp (((exponent k z).im:ℂ)*I) := by
      rw [ofReal_exp,←exp_add,re_add_im]
    calc
      z = ω*exp (exponent k z) := fix.symm
      _ = _ := by rw [polarExp,nz]; ring
  · rw [δeq,abs_mul,abs_neg,abs_inv,abs_of_pos kpos]
    calc
      _ < (k:ℝ)⁻¹*(Real.pi/6) := mul_lt_mul_of_pos_left (disk_angle smaller) (inv_pos.mpr kpos)
      _ = _ := by ring

/-- Sharp angular sectors for all k slots, including the positive real root at slot zero. -/
theorem gomez {k h : ℕ} (hk : 2≤k) (hh : h<k) :
    ∃ z : ℂ, ∃ θ : ℝ, value k z=0 ∧ 0<‖z‖ ∧ θ∈Ico 0 (2*Real.pi) ∧
      z=(‖z‖:ℂ)*exp ((θ:ℂ)*I) ∧ |θ-2*Real.pi*h/k| < Real.pi/(6*k) := by
  let t : ℝ := 2*Real.pi*h/k
  let ω : ℂ := exp ((t:ℂ)*I)
  have kpos : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have kt : (k:ℝ)*t=2*Real.pi*h := by dsimp [t]; field_simp
  have ωunit : ω^k=1 := by
    rw [show ω^k=exp ((k:ℂ)*((t:ℂ)*I)) by rw [exp_nat_mul]]
    rw [show (k:ℂ)*((t:ℂ)*I)=(h:ℂ)*(2*Real.pi*I) by
      have e := congrArg (fun x : ℝ => (x:ℂ)) kt
      push_cast at e
      linear_combination I*e]
    exact exp_nat_mul_two_pi_mul_I h
  have ωnorm : ‖ω‖=1 := by simp [ω,norm_exp]
  have tlo : 0≤t := by dsimp [t]; positivity
  have thi : t<2*Real.pi := by
    dsimp [t]; rw [div_lt_iff₀ kpos]; gcongr
  by_cases e : ω=1
  · obtain ⟨b,hb,_,vb⟩ := outer hk
    refine ⟨b,t,vb,by simpa [abs_of_pos (by linarith : 0<b)] using (by linarith : 0<b),
      ⟨tlo,thi⟩,?_,?_⟩
    · change (b:ℂ)=_ * ω
      simp [e,abs_of_pos (by linarith : 0<b)]
    · change |t-t| < _
      rw [sub_self,abs_zero]; positivity
  · obtain ⟨z,δ,vz,zpos,_,polar,dδ⟩ := nontrivial_slot hk ωnorm ωunit e
    have hp : 0<h := by
      by_contra! h0
      exact e (by simp [ω,t,show h=0 by omega])
    have hr : (1:ℝ)≤h := by exact_mod_cast hp
    have hs : (h:ℝ)+1 ≤ k := by exact_mod_cast hh
    obtain ⟨δlo,δhi⟩ := abs_lt.mp dδ
    have arith : Real.pi/(6*(k:ℝ))=(Real.pi/6)/k := by ring
    rw [arith] at δlo δhi
    have L := (lt_div_iff₀ kpos).mp δhi
    have L' : -(Real.pi/6) < δ*k := by
      rw [←neg_div] at δlo
      exact (div_lt_iff₀ kpos).mp δlo
    refine ⟨z,t+δ,vz,zpos,⟨?_,?_⟩,?_,by simpa [t] using dδ⟩
    · apply (mul_le_mul_iff_left₀ kpos).mp
      nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr hr) Real.pi_pos.le]
    · apply (mul_lt_mul_iff_left₀ kpos).mp
      nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr hs) Real.pi_pos.le]
    · calc
        z = _ := polar
        _ = _ := by rw [Complex.ofReal_add,add_mul,exp_add]; dsimp [ω]; ring

end OMA.Multinacci

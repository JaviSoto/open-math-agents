import BernoulliDiskLocal284849

noncomputable section
namespace OMA.BernoulliDisk284849

open Complex Metric Set
open scoped Real

theorem scaled_zero (n : ℕ) (z : ℂ) : scaled n z=0 ↔ (poly n).eval z=0 := by
  have f : freq≠0 := norm_pos_iff.mp (by rw [freq_norm];positivity)
  simp [scaled,f,Nat.factorial_ne_zero]

private theorem real_eval (n : ℕ) (x : ℝ) : (poly n).eval (x:ℂ)=(bernoulliFun n x : ℝ) := by
  let p := (Polynomial.bernoulli n).map (algebraMap ℚ ℝ)
  have eqn : poly n=p.map Complex.ofRealHom := by
    rw [poly,Polynomial.map_map]
    congr 1
  rw [eqn]
  exact Polynomial.eval_map_apply (p:=p) Complex.ofRealHom x

private theorem real_scaled (n : ℕ) (x : ℝ) :
    scaled n (x:ℂ)=I^n * ((-((2*Real.pi)^n/(n.factorial:ℝ))*bernoulliFun n x : ℝ):ℂ) := by
  rw [scaled,real_eval,freq,mul_pow]
  push_cast
  ring

private theorem odd_values {n : ℕ} (odd : Odd n) (hn : 1<n) :
    scaled n 1=0 ∧ bernoulliFun n (-1)= -(n:ℝ) := by
  have b0 := bernoulli_eq_zero_of_odd odd hn
  have b1 := bernoulli'_eq_zero_of_odd odd hn
  have prev : Even (n-1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp odd; omega)
  have val := Polynomial.bernoulli_eval_one_add n (-1)
  simp [Polynomial.bernoulli_eval_zero,b0,prev.neg_one_pow] at val
  constructor
  · rw [scaled_zero,poly,Polynomial.eval_one_map,Polynomial.bernoulli_eval_one,b1,map_zero]
  · have v : (Polynomial.bernoulli n).eval (-1)= -(n:ℚ) := by linarith
    have mapped := Polynomial.eval_map_apply (p:=Polynomial.bernoulli n) (algebraMap ℚ ℝ) (-1)
    simpa [bernoulliFun,v] using mapped

private lemma wave_imag {n : ℕ} (odd : Odd n) (x : ℝ) :
    (wave n x).im=2*Real.sin (2*Real.pi*x) := by
  rw [wave,odd.neg_one_pow]
  simp [freq,Complex.exp_im,Complex.mul_re,Complex.mul_im]
  ring

private theorem endpoint_signs {n : ℕ} (large : 28≤n) (odd : Odd n) :
    (scaled n ((-17/16:ℝ):ℂ)).im < 0 ∧ 0 < (scaled n ((-15/16:ℝ):ℂ)).im := by
  have ctrl (x : ℝ) (hx : |x|≤11/10) :
      |(scaled n (x:ℂ)).im-2*Real.sin (2*Real.pi*x)|<1/4 := by
    rw [← wave_imag odd]
    exact (Complex.abs_im_le_norm _).trans_lt (disk_error large (by simpa))
  have left := ctrl (-17/16) (by norm_num)
  have right := ctrl (-15/16) (by norm_num)
  rw [show 2*Real.pi*(-17/16)= -(Real.pi/8) - 2*Real.pi by ring,Real.sin_sub_two_pi,Real.sin_neg] at left
  rw [show 2*Real.pi*(-15/16)=Real.pi/8 - 2*Real.pi by ring,Real.sin_sub_two_pi] at right
  have s := Real.mul_le_sin (show 0≤Real.pi/8 by positivity) (show Real.pi/8≤Real.pi/2 by linarith [Real.pi_pos])
  rw [show 2/Real.pi*(Real.pi/8)=1/4 by field_simp;norm_num] at s
  exact ⟨by linarith [(abs_lt.mp left).2],by linarith [(abs_lt.mp right).1]⟩

/-- The exact boundary zero at +1 and the side of -1 on which its neighbor lies. -/
theorem odd_boundary {n : ℕ} (large : 28≤n) (odd : Odd n) :
    scaled n 1=0 ∧ ∃ x : ℝ, (x:ℂ)∈closedBall (-1:ℂ) (1/16) ∧
      scaled n (x:ℂ)=0 ∧ (|x|<1 ↔ n%4=3) := by
  obtain ⟨one,mone⟩ := odd_values odd (by omega : 1<n)
  refine ⟨one,?_⟩
  let f (x : ℝ) := (scaled n (x:ℂ)).im
  have cont : Continuous f := by
    unfold f scaled
    fun_prop
  have residue : n%4=1 ∨ n%4=3 := by have := Nat.odd_iff.mp odd; omega
  have imag_zero (x : ℝ) (hx : f x=0) : scaled n (x:ℂ)=0 := by
    refine Complex.ext ?_ (by simpa [f] using hx)
    rw [real_scaled,I_pow_eq_pow_mod]
    generalize -((2*Real.pi)^n/(n.factorial:ℝ))*bernoulliFun n x=b
    rcases residue with h|h <;> rw [h] <;> norm_num [Complex.mul_re]
  have coeff : 0<((2*Real.pi)^n/(n.factorial:ℝ)) := by positivity
  have middle := real_scaled n (-1)
  rw [mone,I_pow_eq_pow_mod] at middle
  let b : ℝ := -((2*Real.pi)^n/(n.factorial:ℝ)) * -(n:ℝ)
  change scaled n ((-1:ℝ):ℂ) = I^(n%4)*(b:ℂ) at middle
  have bp : 0<b := by
    dsimp [b]
    rw [neg_mul_neg]
    exact mul_pos coeff (by exact_mod_cast (by omega : 0<n))
  obtain ⟨left,right⟩ := endpoint_signs large odd
  rcases residue with oneClass|threeClass
  · rw [oneClass] at middle
    have sign : 0<f (-1) := by
      dsimp only [f]; rw [middle]; simpa using bp
    obtain ⟨x,range,hx⟩ := intermediate_value_Icc (by norm_num : (-17/16:ℝ)≤ -1)
      cont.continuousOn (show 0∈Icc (f (-17/16)) (f (-1)) from ⟨left.le,sign.le⟩)
    have hxlt : x< -1 := lt_of_le_of_ne range.2 (fun h => by subst x;linarith)
    refine ⟨x,?_,imag_zero x hx,?_⟩
    · rw [mem_closedBall,show (-1:ℂ)=((-1:ℝ):ℂ) by norm_num,Complex.isometry_ofReal.dist_eq,Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [range.1],by linarith⟩
    · rw [oneClass,abs_of_neg (by linarith)]
      constructor <;> intro h <;> norm_num at *
      linarith
  · rw [threeClass] at middle
    have sign : f (-1)<0 := by
      dsimp only [f]; rw [middle]; simpa using bp
    obtain ⟨x,range,hx⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ)≤ -15/16)
      cont.continuousOn (show 0∈Icc (f (-1)) (f (-15/16)) from ⟨sign.le,right.le⟩)
    have hxgt : -1<x := lt_of_le_of_ne range.1 (fun h => by subst x; linarith)
    refine ⟨x,?_,imag_zero x hx,?_⟩
    · rw [mem_closedBall,show (-1:ℂ)=((-1:ℝ):ℂ) by norm_num,Complex.isometry_ofReal.dist_eq,Real.dist_eq]
      exact abs_le.mpr ⟨by linarith,by linarith [range.2]⟩
    · simp [threeClass,abs_lt.mpr (show -1<x ∧ x<1 from ⟨hxgt,by linarith [range.2]⟩)]

end OMA.BernoulliDisk284849

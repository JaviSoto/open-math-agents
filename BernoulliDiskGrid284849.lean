import BernoulliDiskLocal284849

noncomputable section
namespace OMA.BernoulliDisk284849

open Complex Metric Set
open scoped Real

def grid (n : ℕ) : Finset ℝ := if Even n then {-3/4,-1/4,1/4,3/4} else {-1,-1/2,0,1/2,1}

theorem center_quarter (n : ℕ) (j : ℤ) (phase : (-1:ℂ)^j = -(-1:ℂ)^n) :
    Centered n ((j:ℝ)/4) := by
  let z := freq*((j:ℂ)/4)
  have period : Complex.exp (z+z) = -(-1:ℂ)^n := by
    rw [show z+z=(j:ℂ)*((Real.pi:ℂ)*I) by dsimp [z,freq]; ring,
      Complex.exp_int_mul,Complex.exp_pi_mul_I,phase]
  rw [Complex.exp_add] at period
  unfold Centered
  push_cast
  rw [neg_mul,Complex.exp_neg]
  change (-1:ℂ)^n*(Complex.exp z)⁻¹= -(Complex.exp z)
  apply (mul_right_cancel₀ (Complex.exp_ne_zero z))
  rw [mul_assoc,inv_mul_cancel₀ (Complex.exp_ne_zero z),mul_one,neg_mul,period,neg_neg]

theorem grid_center {n : ℕ} {c : ℝ} (hc : c∈grid n) : Centered n c := by
  classical
  by_cases par : Even n
  · have phase := par.neg_one_pow (α:=ℂ)
    simp [grid,par] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · convert center_quarter n (-3) (by rw [phase];norm_num) using 1; norm_num
    · convert center_quarter n (-1) (by rw [phase];norm_num) using 1; norm_num
    · convert center_quarter n 1 (by rw [phase];norm_num) using 1; norm_num
    · convert center_quarter n 3 (by rw [phase];norm_num) using 1; norm_num
  · have phase := (Nat.not_even_iff_odd.mp par).neg_one_pow (α:=ℂ)
    simp [grid,par] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · convert center_quarter n (-4) (by rw [phase];norm_num) using 1; norm_num
    · convert center_quarter n (-2) (by rw [phase];norm_num) using 1; norm_num
    · convert center_quarter n 0 (by rw [phase];norm_num) using 1; norm_num
    · convert center_quarter n 2 (by rw [phase];norm_num) using 1; norm_num
    · convert center_quarter n 4 (by rw [phase];norm_num) using 1; norm_num

theorem grid_small {n : ℕ} {c : ℝ} (hc : c∈grid n) : |c|≤1 := by
  classical
  unfold grid at hc
  split at hc <;> simp at hc <;> rcases hc with h|h|h|h <;> rcases h with h|h <;> subst_vars <;> norm_num

private theorem nearest (n : ℕ) (x : ℝ) (hx : |x|≤1) :
    ∃ c∈grid n, |x-c|≤1/4 := by
  classical
  have limits := abs_le.mp hx
  by_cases par : Even n
  · by_cases a : x≤ -1/2
    · exact ⟨-3/4,by simp [grid,par],abs_le.mpr ⟨by linarith,by linarith⟩⟩
    by_cases b : x≤0
    · exact ⟨-1/4,by simp [grid,par],abs_le.mpr ⟨by linarith,by linarith⟩⟩
    by_cases d : x≤1/2
    · exact ⟨1/4,by simp [grid,par],abs_le.mpr ⟨by linarith,by linarith⟩⟩
    exact ⟨3/4,by simp [grid,par],abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · by_cases a : x≤ -3/4
    · exact ⟨-1,by simp [grid,par],abs_le.mpr ⟨by linarith,by linarith⟩⟩
    by_cases b : x≤ -1/4
    · exact ⟨-1/2,by simp [grid,par],abs_le.mpr ⟨by linarith,by linarith⟩⟩
    by_cases d : x≤1/4
    · exact ⟨0,by simp [grid,par],abs_le.mpr ⟨by linarith,by linarith⟩⟩
    by_cases e : x≤3/4
    · exact ⟨1/2,by simp [grid,par],abs_le.mpr ⟨by linarith,by linarith⟩⟩
    exact ⟨1,by simp [grid,par],abs_le.mpr ⟨by linarith,by linarith⟩⟩

private theorem coords (w : ℂ) (strip : |w.im|≤Real.pi/2)
    (small : ‖Complex.exp w-Complex.exp (-w)‖≤1/4) :
    |w.re|≤1/8 ∧ 2/Real.pi*|w.im|≤1/8 := by
  have hx := abs_norm_sub_norm_le (Complex.exp w) (Complex.exp (-w))
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re,
    show Real.exp w.re - Real.exp (-w.re)=2*Real.sinh w.re by rw [Real.sinh_eq];ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),Real.abs_sinh] at hx
  have hy := (Complex.abs_im_le_norm (Complex.exp w-Complex.exp (-w))).trans small
  rw [Complex.sub_im,Complex.exp_im,Complex.exp_im,Complex.neg_re,Complex.neg_im,Real.sin_neg,
    show Real.exp w.re * Real.sin w.im - Real.exp (-w.re)* -Real.sin w.im=
      (2*Real.cosh w.re)*Real.sin w.im by rw [Real.cosh_eq];ring,abs_mul,
    abs_of_pos (by positivity : 0<2*Real.cosh w.re)] at hy
  have f := Real.self_le_sinh_iff.mpr (abs_nonneg w.re)
  have sc := Real.one_le_cosh w.re
  have ht := mul_le_mul_of_nonneg_right sc (abs_nonneg (Real.sin w.im))
  exact ⟨by linarith,(Real.mul_abs_le_abs_sin strip).trans (by linarith)⟩

theorem confines {n : ℕ} (large : 28≤n) {z : ℂ} (hz : ‖z‖≤1) (zero : scaled n z=0) :
    ∃ c∈grid n, z∈closedBall (c:ℂ) (1/16) := by
  obtain ⟨c,hc,xnear⟩ := nearest n z.re ((Complex.abs_re_le_norm _).trans hz)
  let w := freq*(z-c)
  have phase := grid_center hc
  change (-1:ℂ)^n * Complex.exp (-freq*c) = -Complex.exp (freq*c) at phase
  have wave' : wave n z=Complex.exp (freq*c)*(Complex.exp w-Complex.exp (-w)) := by
    rw [wave,show freq*z=freq*c+w by dsimp [w];ring,show -freq*z= -freq*c+ -w by dsimp [w];ring,
      Complex.exp_add,Complex.exp_add,←mul_assoc,phase];ring
  have rn : ‖Complex.exp (freq*c)‖=1 := by rw [Complex.norm_exp]; simp [freq,mul_assoc]
  have ww : ‖Complex.exp w-Complex.exp (-w)‖≤1/4 := by
    have := (disk_error large (show ‖z‖≤11/10 by linarith)).le
    simpa [zero,wave',norm_mul,rn] using this
  have wr : w.re= -(2*Real.pi)*z.im := by simp [w,freq,Complex.mul_re,Complex.mul_im]
  have wi : w.im=2*Real.pi*(z.re-c) := by simp [w,freq,Complex.mul_re,Complex.mul_im]
  have absim : |w.im|=2*Real.pi*|z.re-c| := by rw [wi,abs_mul,abs_of_pos (by positivity)]
  have absre : |w.re|=2*Real.pi*|z.im| := by rw [wr,abs_mul,abs_neg,abs_of_pos (by positivity)]
  obtain ⟨re,im⟩ := coords w (by rw [absim];nlinarith [mul_le_mul_of_nonneg_left xnear Real.pi_pos.le]) ww
  rw [absre] at re
  rw [absim,show 2/Real.pi*(2*Real.pi*|z.re-c|)=4*|z.re-c| by field_simp;ring] at im
  have zi : |z.im|≤1/48 := by nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg z.im)]
  refine ⟨c,hc,?_⟩
  rw [mem_closedBall,dist_eq_norm]
  have := Complex.norm_le_abs_re_add_abs_im (z-(c:ℂ))
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at this
  linarith

end OMA.BernoulliDisk284849

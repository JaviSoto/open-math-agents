import Mathlib

noncomputable section
namespace OMA.BernoulliDisk284849

open Complex MeasureTheory Set
open scoped Real Nat

def freq : ℂ := 2 * (Real.pi : ℂ) * I
def poly (n : ℕ) := (Polynomial.bernoulli n).map (algebraMap ℚ ℂ)
def scaled (n : ℕ) (z : ℂ) := -freq^n / n.factorial * (poly n).eval z
def wave (n : ℕ) (z : ℂ) := Complex.exp (freq*z) + (-1:ℂ)^n * Complex.exp (-freq*z)
def residual (n : ℕ) (z : ℂ) := scaled n z - wave n z

theorem freq_norm : ‖freq‖=2*Real.pi := by simp [freq,Real.pi_pos.le]

private lemma fourier_zero_value (n : ℕ) (hn : 2≤n) :
    HasSum (fun j : ℕ => (1:ℂ)/(j:ℂ)^n*(1+(-1:ℂ)^n)) (scaled n 0) := by
  have h := hasSum_one_div_nat_pow_mul_fourier hn (x:=0) (by simp)
  rw [scaled,poly,Polynomial.eval_zero_map,Polynomial.bernoulli_eval_zero]
  simpa [freq,bernoulliFun_eval_zero] using h

private lemma tail_majorant (n : ℕ) (hn : 2≤n) :
    (∑' j : ℕ, 1/((j:ℝ)+2)^n) ≤ 4 / (2:ℝ)^n := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  have tail : Summable (fun j : ℕ => 1/((j:ℝ)+2)^(2+s)) := by
    simpa using (summable_nat_add_iff 2).2
      (Real.summable_one_div_nat_pow.mpr (show 1<2+s by omega))
  have tail2 : Summable (fun j : ℕ => 1/((j:ℝ)+2)^2) := by
    simpa using (summable_nat_add_iff 2).2 hasSum_zeta_two.summable
  have point (j : ℕ) : 1/((j:ℝ)+2)^(2+s) ≤ (1/((j:ℝ)+2)^2) / 2^s := by
    rw [pow_add,div_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) j] : (2:ℝ)≤j+2) _) (by positivity)
  have mass := hasSum_zeta_two.summable.sum_add_tsum_nat_add 2
  rw [hasSum_zeta_two.tsum_eq] at mass
  have mass' : 1+(∑' j:ℕ,1/((j:ℝ)+2)^2)=Real.pi^2/6 := by
    simpa [Finset.sum_range_succ] using mass
  have bound : (∑' j:ℕ,1/((j:ℝ)+2)^2) ≤ 1 := by
    nlinarith [Real.pi_lt_d4, Real.pi_pos]
  calc
    _ ≤ ∑' j:ℕ, (1/((j:ℝ)+2)^2)/2^s := tail.tsum_le_tsum point (tail2.div_const _)
    _ = (∑' j:ℕ, 1/((j:ℝ)+2)^2)/2^s := by rw [tsum_div_const]
    _ ≤ 1/2^s := by gcongr
    _ = 4/(2:ℝ)^(2+s) := by rw [pow_add]; ring

theorem zero_bound (n : ℕ) : ‖residual n 0‖ ≤ 8/(2:ℝ)^n := by
  rcases n with _|n
  · norm_num [residual,scaled,wave,poly]
  rcases n with _|n
  · rw [show residual 1 0=freq/2 by
          simp [residual,scaled,wave,poly]
          ring]
    rw [norm_div,freq_norm]; norm_num; linarith [Real.pi_lt_d4]
  let n' := n+2
  have hn : 2≤n' := by dsimp [n']; omega
  let f := fun j : ℕ => (1:ℂ)/(j:ℂ)^n'*(1+(-1:ℂ)^n')
  have hz : HasSum f (scaled n' 0) := fourier_zero_value n' hn
  have eqn := hz.summable.sum_add_tsum_nat_add 2
  rw [hz.tsum_eq] at eqn
  have res : residual n' 0=∑' j:ℕ,f (j+2) := by
    dsimp [residual,wave]
    simpa [f,Finset.sum_range_succ,show n' ≠ 0 by omega] using
      (eq_sub_of_add_eq' eqn).symm
  change ‖residual n' 0‖ ≤ _
  rw [res]
  have norm_c : ‖1+(-1:ℂ)^n'‖ ≤ 2 := by
    calc _ ≤ ‖(1:ℂ)‖ + ‖(-1:ℂ)^n'‖ := norm_add_le _ _
         _ = 2 := by simp; norm_num
  have majorant : Summable (fun j:ℕ => 1/((j:ℝ)+2)^n' * 2) := by
    apply Summable.mul_right
    simpa using (summable_nat_add_iff 2).2 (Real.summable_one_div_nat_pow.mpr (by omega : 1<n'))
  have pt (j : ℕ) : ‖f (j+2)‖ ≤ 1/((j:ℝ)+2)^n' * 2 := by
    simp only [f,norm_mul,norm_div,norm_one,norm_pow,Complex.norm_natCast]
    push_cast
    gcongr
  calc
    _ ≤ ∑' j:ℕ, 1/((j:ℝ)+2)^n' * 2 := tsum_of_norm_bounded majorant.hasSum pt
    _ = (∑' j:ℕ, 1/((j:ℝ)+2)^n')*2 := by rw [tsum_mul_right]
    _ ≤ (4/(2:ℝ)^n')*2 := by gcongr; exact tail_majorant _ hn
    _ = _ := by change _=8/(2:ℝ)^n'; ring

theorem deriv_residual (n : ℕ) (z : ℂ) :
    HasDerivAt (residual (n+1)) (freq*residual n z) z := by
  have pol := ((poly (n+1)).hasDerivAt z).const_mul (-freq^(n+1)/(n+1).factorial)
  have ep := (hasDerivAt_id z).const_mul freq
  have em := (hasDerivAt_id z).const_mul (-freq)
  convert! pol.sub (ep.cexp.add (em.cexp.const_mul ((-1:ℂ)^(n+1)))) using 1
  simp [residual,wave,scaled,poly,Polynomial.derivative_map,Polynomial.derivative_bernoulli_add_one,
    Nat.factorial_succ,pow_succ]
  field_simp

/-- A globally effective two-pole approximation; the bound is uniform on compact disks. -/
theorem approximation (n : ℕ) (z : ℂ) :
    ‖residual n z‖ ≤ 8/2^n*Real.exp (2*‖freq‖*‖z‖) := by
  induction n generalizing z with
  | zero =>
    have pos : 0≤‖freq‖*‖z‖ := by positivity
    have major (a : ℂ) (h : ‖a‖≤‖freq‖*‖z‖) : ‖Complex.exp a‖≤Real.exp (2*‖freq‖*‖z‖) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have := Complex.re_le_norm a
      linarith
    have one := Real.one_le_exp (show 0≤2*‖freq‖*‖z‖ by positivity)
    have hp := major (freq*z) (norm_mul _ _).le
    have hm := major (-freq*z) (by simp)
    have tri := norm_sub_le (-1:ℂ) (Complex.exp (freq*z)+Complex.exp (-freq*z))
    have tri' := norm_add_le (Complex.exp (freq*z)) (Complex.exp (-freq*z))
    simp [residual,wave,scaled,poly]
    simp only [norm_neg,norm_one] at tri
    simp only [neg_mul] at tri tri' hm
    linarith
  | succ n ih =>
    let f (x : ℝ) := residual (n+1) ((x:ℂ)*z)
    let f' (x : ℝ) := (freq*residual n ((x:ℂ)*z))*z
    let K := 2*‖freq‖*‖z‖
    let W := 8/(2:ℝ)^(n+1)
    have hf (x : ℝ) : HasDerivAt f (f' x) x := by
      have hd := (deriv_residual n ((x:ℂ)*z)).comp ((x:ℂ))
        ((hasDerivAt_id (x:ℂ)).mul_const z)
      simpa [f,f'] using hd.comp_ofReal
    have hb (x : ℝ) : HasDerivAt (fun t : ℝ => W*Real.exp (K*t))
        (W*Real.exp (K*x)*K) x := by
      convert! (((hasDerivAt_id x).const_mul K).exp.const_mul W) using 1
      simp
      ring
    have start : ‖f 0‖≤W*Real.exp (K*0) := by simpa [f,W] using zero_bound (n+1)
    have small (x : ℝ) (hx : x∈Ico (0:ℝ) 1) : ‖f' x‖≤W*Real.exp (K*x)*K := by
      have ih' := ih ((x:ℂ)*z)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] at ih'
      calc
        ‖f' x‖ = ‖freq‖*‖residual n ((x:ℂ)*z)‖*‖z‖ := by simp [f']
        _ ≤ ‖freq‖*(8/2^n*Real.exp (2*‖freq‖*(x*‖z‖)))*‖z‖ := by gcongr
        _ = _ := by
          rw [show 2*‖freq‖*(x*‖z‖)=K*x by dsimp [K]; ring]
          dsimp [W,K]
          rw [pow_succ]
          ring
    have major := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).hasDerivWithinAt) start hb small
      (show (1:ℝ)∈Icc (0:ℝ) 1 by simp)
    simpa [f,W,K] using major

theorem disk_error {n : ℕ} (large : 28≤n) {z : ℂ} (inside : ‖z‖≤11/10) :
    ‖scaled n z-wave n z‖<1/4 := by
  apply (approximation n z).trans_lt
  have radius : 2*‖freq‖*‖z‖≤14 := by
    rw [freq_norm]
    nlinarith [Real.pi_lt_d4, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr inside)]
  have exp_bound : Real.exp 14≤(3:ℝ)^14 := by
    calc
      Real.exp 14 = Real.exp 1 ^ 14 := by norm_num [← Real.exp_nat_mul]
      _ ≤ _ := by gcongr; exact Real.exp_one_lt_three.le
  calc
    _ ≤ (8/(2:ℝ)^28)*3^14 := by
      apply mul_le_mul _ ((Real.exp_le_exp.mpr radius).trans exp_bound) (Real.exp_pos _).le (by positivity)
      gcongr
      norm_num
    _ < _ := by norm_num

end OMA.BernoulliDisk284849

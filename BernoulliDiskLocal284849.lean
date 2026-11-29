import BernoulliDiskApprox284849

noncomputable section
namespace OMA.BernoulliDisk284849

open Complex Metric Set
open scoped Real NNReal

/-- A one-dimensional complex Newton step with a constant, nonzero slope. -/
theorem local_zero {f f' : ℂ → ℂ} {c A : ℂ} {r : ℝ} (rpos : 0<r) (hA : A≠0)
    (hf : ∀ z, HasDerivAt f (f' z) z) (hc : ‖f c‖ ≤ r*‖A‖/2)
    (near : ∀ z∈closedBall c r, ‖f' z-A‖ ≤ ‖A‖/2) :
    ∃! z : ℂ, z∈closedBall c r ∧ f z=0 := by
  let g (z : ℂ) := z-f z/A
  have gder (z : ℂ) : HasDerivAt g (1-f' z/A) z :=
    (hasDerivAt_id z).sub ((hf z).div_const A)
  have bound (z) (hz:z∈closedBall c r) : ‖1-f' z/A‖≤(1/2:ℝ) := by
    rw [show 1-f' z/A= -(f' z-A)/A by field_simp; ring,norm_div,norm_neg]
    apply (div_le_iff₀ (norm_pos_iff.mpr hA)).2
    linarith [near z hz]
  have lip : LipschitzOnWith (1/2 : ℝ≥0) g (closedBall c r) :=
    (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun z _ => (gder z).hasDerivWithinAt) (fun z hz => by exact_mod_cast bound z hz)
  have cin := mem_closedBall_self rpos.le (x:=c)
  have nearc : dist (g c) c≤r/2 := by
    rw [dist_eq_norm,show g c-c= -(f c/A) by dsimp [g]; ring,norm_neg,norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hA)).2
    linarith
  have maps : MapsTo g (closedBall c r) (closedBall c r) := by
    intro z hz
    apply (dist_triangle (g z) (g c) c).trans
    have hd := lip.dist_le_mul z hz c cin
    norm_num at hd
    have := mem_closedBall.mp hz
    linarith
  obtain ⟨z,hz,fix,_,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete maps
    (show ContractingWith (1/2 : ℝ≥0) _ from ⟨by norm_num,fun x y => lip x.2 y.2⟩)
    cin (by simp)
  have zero : f z=0 := by simpa [Function.IsFixedPt,g,hA] using fix
  refine ⟨z,⟨hz,zero⟩,?_⟩
  rintro y ⟨hy,zy⟩
  have hd := lip.dist_le_mul y hy z hz
  have gy : g y=y := by simp [g,zy]
  have gz : g z=z := by simp [g,zero]
  rw [gy,gz] at hd
  apply dist_le_zero.mp
  norm_num at hd
  linarith

def Centered (n : ℕ) (c : ℝ) : Prop :=
  (-1:ℂ)^n * Complex.exp (-freq*(c:ℂ)) = -Complex.exp (freq*(c:ℂ))

private lemma phase_norm (c : ℝ) : ‖Complex.exp (freq*(c:ℂ))‖=1 := by
  rw [Complex.norm_exp]
  simp [freq,mul_assoc]

theorem wave_at_center {n : ℕ} {c : ℝ} (center : Centered n c) :
    wave n (c:ℂ)=0 := by simpa [wave,center,Centered] using
      (add_eq_zero_iff_eq_neg'.mpr center : Complex.exp (freq*(c:ℂ)) + (-1:ℂ)^n * Complex.exp (-freq*(c:ℂ))=0)

private theorem sum_exp_bound (x : ℂ) (small : ‖x‖≤1) :
    ‖Complex.exp x+Complex.exp (-x)-2‖≤2*‖x‖^2 := by
  have id : Complex.exp x+Complex.exp (-x)-2=
      (Complex.exp x-1-x)+(Complex.exp (-x)-1-(-x)) := by ring
  rw [id]
  apply (norm_add_le _ _).trans
  have pos := Complex.norm_exp_sub_one_sub_id_le small
  have neg := Complex.norm_exp_sub_one_sub_id_le (x:=-x) (by simpa)
  rw [norm_neg] at neg
  linarith

private theorem wave_shift {n : ℕ} {c : ℝ} (center : Centered (n+1) c) (z : ℂ) :
    wave n z = Complex.exp (freq*c) *
      (Complex.exp (freq*(z-c))+Complex.exp (-(freq*(z-c)))) := by
  have same : (-1:ℂ)^n * Complex.exp (-freq*c)=Complex.exp (freq*c) := by
    unfold Centered at center
    rw [pow_succ] at center
    linear_combination -center
  have hp : freq*z=freq*c+freq*(z-c) := by ring
  have hm : -freq*z= -freq*c+ -(freq*(z-c)) := by ring
  rw [wave,hp,hm,Complex.exp_add,Complex.exp_add,←mul_assoc,same]
  ring

theorem scaled_deriv (n : ℕ) (z : ℂ) :
    HasDerivAt (scaled (n+1)) (freq*scaled n z) z := by
  convert! ((poly (n+1)).hasDerivAt z).const_mul (-freq^(n+1)/(n+1).factorial) using 1
  simp [scaled,poly,Polynomial.derivative_map,Polynomial.derivative_bernoulli_add_one,
    pow_succ,Nat.factorial_succ]
  field_simp

/-- One simple zero in each disk of radius 1/16 about a comparison-wave zero. -/
theorem local_root {n : ℕ} (large : 28≤n) {c : ℝ} (hc : |c|≤1)
    (center : Centered (n+1) c) :
    (∃! z : ℂ, z ∈ closedBall (c:ℂ) (1/16) ∧ scaled (n+1) z=0) ∧
    ∀ z∈closedBall (c:ℂ) (1/16), freq*scaled n z≠0 := by
  let A := 2*freq*Complex.exp (freq*c)
  have slope : ‖A‖=2*‖freq‖ := by simp [A,phase_norm]
  have fp : 6<‖freq‖ := by rw [freq_norm]; linarith [Real.pi_gt_three]
  have A0 : A≠0 := norm_pos_iff.mp (by rw [slope]; linarith)
  have csmall : ‖(c:ℂ)‖≤1 := by simpa using hc
  have near (z : ℂ) (hz : z∈closedBall (c:ℂ) (1/16)) : ‖freq*scaled n z - A‖ ≤ ‖A‖/2 := by
    have hdist : ‖z-(c:ℂ)‖ ≤ 1/16 := by simpa [dist_eq_norm] using mem_closedBall.mp hz
    have inside : ‖z‖≤11/10 := by
      have := norm_sub_norm_le z (c:ℂ)
      linarith
    have harg : ‖freq*(z-c)‖≤2/5 := by
      rw [norm_mul,freq_norm]
      have := mul_le_mul_of_nonneg_left hdist (show 0≤2*Real.pi by positivity)
      linarith [Real.pi_lt_d4]
    have wclose : ‖wave n z - 2*Complex.exp (freq*c)‖ ≤ 2*(2/5:ℝ)^2 := by
      rw [wave_shift center,show Complex.exp (freq*c) * (Complex.exp (freq*(z-c))+
          Complex.exp (-(freq*(z-c))))-2*Complex.exp (freq*c)=
          Complex.exp (freq*c)*(Complex.exp (freq*(z-c))+Complex.exp (-(freq*(z-c)))-2) by ring,
          norm_mul,phase_norm,one_mul]
      exact (sum_exp_bound _ (by linarith)).trans (by gcongr)
    have tri := dist_triangle (scaled n z) (wave n z) (2*Complex.exp (freq*c))
    simp only [dist_eq_norm] at tri
    have err := disk_error large inside
    rw [show freq*scaled n z-A=freq*(scaled n z-2*Complex.exp (freq*c)) by dsimp [A]; ring,
      norm_mul,slope]
    nlinarith [mul_le_mul_of_nonneg_left (show ‖scaled n z-2*Complex.exp (freq*c)‖≤1 by linarith) (norm_nonneg freq)]
  constructor
  · apply local_zero (A:=A) (by norm_num) A0 (scaled_deriv n) _ near
    have atc := disk_error (n:=n+1) (by omega) (z:=(c:ℂ)) (by linarith)
    rw [wave_at_center center,sub_zero] at atc
    rw [slope]
    linarith
  · intro z hz h
    have := near z hz
    rw [h,zero_sub,norm_neg,slope] at this
    linarith

end OMA.BernoulliDisk284849

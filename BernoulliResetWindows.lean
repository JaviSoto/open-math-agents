import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Instances.Int
import Mathlib.Tactic

/-! The integer-window argument for the sawtooth in the lowest Bernoulli root.
The hypotheses concern an arbitrary physical coordinate v and real phase f.
No equidistribution or irrationality assumption is used. -/
namespace OMA.BernoulliResetWindows

open Filter Finset Topology

structure Phase (v f : ℕ → ℝ) (Q : ℕ → ℤ) (a : ℝ) : Prop where
  bounded : ∀ ε>0, ∀ᶠ n in atTop, -ε≤v n ∧ v n≤1+ε
  lifted : Tendsto (fun n => f n-(Q n:ℝ)-v n) atTop (𝓝 0)
  drift : ∀ k : ℕ, Tendsto (fun n => f (n+k)-f n) atTop (𝓝 (k*a))

theorem increment {v f Q a} (H : Phase v f Q a) (k : ℕ) :
    Tendsto (fun n => ((Q (n+k)-Q n:ℤ):ℝ)+v (n+k)-v n) atTop (𝓝 (k*a)) := by
  have h := ((H.drift k).sub (H.lifted.comp (tendsto_add_atTop_nat k))).add H.lifted
  convert h using 1
  · ext n; simp only [Function.comp_apply,Int.cast_sub]; ring
  · ring_nf

/-- Every sufficiently late block has one of the two neighboring integer increments. -/
theorem window {v f Q a} (H : Phase v f Q a) (k : ℕ) (j : ℤ)
    (lo : (j:ℝ)<k*a) (hi : k*a<(j:ℝ)+1) :
    ∀ᶠ n in atTop, j≤Q (n+k)-Q n ∧ Q (n+k)-Q n≤j+1 := by
  let ε := min (k*a-j) (j+1-k*a)/4
  have pos : 0<ε := by dsimp [ε]; positivity
  have e1 : 3*ε<k*a-j := by dsimp [ε];linarith [min_le_left (k*a-j) (j+1-k*a)]
  have e2 : 3*ε<(j:ℝ)+1-k*a := by dsimp [ε];linarith [min_le_right (k*a-j) (j+1-k*a)]
  have below := (tendsto_order.mp (increment H k)).1 (k*a-ε) (by linarith)
  have above := (tendsto_order.mp (increment H k)).2 (k*a+ε) (by linarith)
  filter_upwards [below,above,H.bounded ε pos,(tendsto_add_atTop_nat k).eventually (H.bounded ε pos)]
    with n hlo hhi hb ht
  constructor
  · by_contra! bad
    have bad' : ((Q (n+k)-Q n:ℤ):ℝ)≤(j:ℝ)-1 := by exact_mod_cast (show Q (n+k)-Q n≤j-1 by omega)
    linarith [ht.2,hb.1]
  · by_contra! bad
    have bad' : (j:ℝ)+2≤((Q (n+k)-Q n:ℤ):ℝ) := by exact_mod_cast (show j+2≤Q (n+k)-Q n by omega)
    linarith [ht.1,hb.2]

theorem drop_step {v f Q a} (H : Phase v f Q a) (apos : 0<a) (small : a<1) :
    ∀ᶠ n in atTop, (if v (n+1)<v n then (1:ℤ) else 0) = Q (n+1)-Q n := by
  have limits := increment H 1
  have A := (tendsto_order.mp limits).1 0 (by simpa)
  have B := (tendsto_order.mp limits).2 1 (by simpa)
  filter_upwards [A,B,window H 1 0 (by simpa) (by simpa)] with n low high q
  rcases (by omega : Q (n+1)-Q n=0 ∨ Q (n+1)-Q n=1) with eq|eq
  · rw [eq] at low ⊢
    rw [if_neg (by push_cast at low;linarith)]
  · rw [eq] at high ⊢
    rw [if_pos (by push_cast at high;linarith)]

noncomputable def drops (v : ℕ → ℝ) (n k : ℕ) : ℤ :=
  ∑ i∈range k, if v (n+i+1)<v (n+i) then 1 else 0

theorem telescope {v f Q a} (H : Phase v f Q a) (apos : 0<a) (small : a<1) :
    ∀ᶠ n in atTop, ∀ k, drops v n k=Q (n+k)-Q n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (drop_step H apos small)
  filter_upwards [eventually_ge_atTop N] with n hn k
  induction k with
  | zero => simp [drops]
  | succ k ih =>
      unfold drops at ih ⊢
      rw [sum_range_succ,ih,hN (n+k) (by omega)]
      simp only [Nat.add_assoc]
      abel

noncomputable def alpha : ℝ := 1/4-1/(2*Real.pi*Real.exp 1)

theorem numerical : 0.19144 < alpha ∧ alpha < 0.19146 := by
  have p := Real.pi_gt_d4
  have q := Real.pi_lt_d4
  have lo := Real.exp_one_gt_d9
  have hi := Real.exp_one_lt_d9
  have dpos : 0<2*Real.pi*Real.exp 1 := by positivity
  unfold alpha
  constructor
  · rw [lt_sub_iff_add_lt,←lt_sub_iff_add_lt',div_lt_iff₀ dpos]
    nlinarith [mul_lt_mul_of_pos_right p (Real.exp_pos 1),lo]
  · rw [sub_lt_comm,lt_div_iff₀ dpos]
    nlinarith [mul_lt_mul_of_pos_right q (Real.exp_pos 1),hi]

theorem five_six {v f Q} (H : Phase v f Q alpha) :
    ∀ᶠ n in atTop, drops v n 5≤1 ∧ 1≤drops v n 6 := by
  obtain ⟨lo,hi⟩ := numerical
  filter_upwards [telescope H (by linarith) (by linarith),
    window H 5 0 (by norm_num;linarith) (by norm_num;linarith),
    window H 6 1 (by norm_num;linarith) (by norm_num;linarith)] with n counts five six
  rw [counts,counts]
  omega

/-- Viewing the same heights in steps of five reverses their usual drift. -/
theorem five_stride {v f Q a} (H : Phase v f Q a) (r : ℕ) :
    Phase (fun n => 1-v (5*n+r)) (fun n => (1+n:ℝ)-f (5*n+r))
      (fun n => (n:ℤ)-Q (5*n+r)) (1-5*a) := by
  have step : Tendsto (fun n : ℕ => 5*n+r) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
  constructor
  · intro ε he
    filter_upwards [step.eventually (H.bounded ε he)] with n hh
    constructor <;> linarith [hh.1,hh.2]
  · convert (H.lifted.comp step).neg using 1
    · ext n
      simp only [Function.comp_apply,Int.cast_sub,Int.cast_natCast]
      ring_nf
    · simp
  · intro k
    have h := (H.drift (5*k)).comp step
    have const : Tendsto (fun _ : ℕ => (k:ℝ)) atTop (𝓝 k) := tendsto_const_nhds
    convert const.sub h using 1
    · ext n
      simp only [Function.comp_apply,Nat.cast_add]
      rw [show 5*(n+k)+r=5*n+r+5*k by omega]
      ring_nf
    · push_cast;ring_nf

theorem twenty_three_four {v f Q} (H : Phase v f Q alpha) (r : ℕ) :
    ∀ᶠ n in atTop, drops (fun j => 1-v (5*j+r)) n 23≤1 ∧
      1≤drops (fun j => 1-v (5*j+r)) n 24 := by
  obtain ⟨lo,hi⟩ := numerical
  have h := five_stride H r
  filter_upwards [telescope h (by linarith) (by linarith),
    window h 23 0 (by norm_num;linarith) (by norm_num;linarith),
    window h 24 1 (by norm_num;linarith) (by norm_num;linarith)] with n counts low high
  rw [counts,counts]
  omega

end OMA.BernoulliResetWindows

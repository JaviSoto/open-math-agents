import PrimeCompleteFactorBudget

namespace OMA.PrimeCompleteWindows.PowerBudget

open Real Finset

/-- Prime-factor consequence of Bilu--Gun--Hong, §9, (9.1), used below.
Apply it at a to the minus neighbor, or at 2a to the plus neighbor. -/
def CyclotomicEstimate : Prop :=
  ∀ b a y : ℕ, 2 ≤ b → 3^16 ≤ log a → (y+1=b^a ∨ y=b^a+1) →
    ∃ p : ℕ, p.Prime ∧ p ∣ y ∧
      (a:ℝ)*exp (log a/(2000*log (log a))) ≤ p

def window (m k : ℕ) := ∏ j ∈ range k, (m+j)

/-- A natural exponent cap, independent of the primes in the base. -/
def exponentCap (k R : ℕ) := 4^(3^16+8*k*R+1)

private theorem theta_half {P : ℕ} (hP : 100^4 ≤ P) :
    (P:ℝ)/2 ≤ Chebyshev.theta P := by
  let y := √(√(P:ℝ))
  have py : y^2=√(P:ℝ) := sq_sqrt (sqrt_nonneg _)
  have py4 : y^4=(P:ℝ) := by rw [show y^4=(y^2)^2 by ring, py, sq_sqrt (by positivity)]
  have y100 : 100 ≤ y := by
    have b : (100:ℝ)^4 ≤ y^4 := by rw [py4]; exact_mod_cast hP
    exact le_of_not_gt fun h => (pow_lt_pow_left₀ h (by dsimp [y]; positivity) (by decide : 4≠0)).not_ge b
  have ypos : 0<y := by linarith
  have lp : log P ≤ 4*y := by rw [←py4,log_pow]; norm_num; linarith [log_le_sub_one_of_pos ypos]
  have PP : (1:ℝ) ≤ P := by exact_mod_cast (show 1≤P by omega)
  have lpp : log ((P:ℝ)+1) ≤ 1+4*y := by
    calc
      _ ≤ log (2*(P:ℝ)) := log_le_log (by positivity) (by linarith)
      _ = _ := log_mul (by norm_num) (by positivity)
      _ ≤ _ := by linarith [log_two_lt_d9]
  have err := Chebyshev.theta_ge P
  have lm := mul_le_mul_of_nonneg_left lp (show 0≤2*√(P:ℝ) by positivity)
  have base := mul_le_mul_of_nonneg_left (show (69:ℝ)/100≤log 2 by linarith [log_two_gt_d9])
    (Nat.cast_nonneg P)
  have hh := mul_nonneg (sub_nonneg.mpr y100) (pow_nonneg ypos.le 3)
  have h₃ := mul_nonneg (show 0≤y^2-1 by nlinarith) ypos.le
  have combine : (P:ℝ)/2 ≤ (P:ℝ)*(69/100)-(1+4*y)-2*√(P:ℝ)*(4*y) := by
    rw [←py,←py4]
    nlinarith
  linarith

private theorem log_power_bound {a : ℝ} (h : (3:ℝ)^16 ≤ log a) :
    (log a)^2 ≤ exp (log a/(2000*log (log a))) := by
  let t := log (log a)
  have Lpos : 0<log a := by linarith
  have t16 : 16≤t := by
    have h16 : exp 16 ≤ (3:ℝ)^16 := by
      simpa using (calc exp ((16:ℕ)*(1:ℝ)) = exp 1^16 := exp_nat_mul 1 16
                        _ ≤ (3:ℝ)^16 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _)
    exact (le_log_iff_exp_le Lpos).2 (h16.trans h)
  have base : (1024:ℝ) ≤ exp 8 := by
    have z : (5:ℝ)/2 ≤ exp 1 := by linarith [exp_one_gt_d9]
    have z' := pow_le_pow_left₀ (by norm_num : 0≤(5:ℝ)/2) z 8
    rw [←exp_nat_mul] at z'
    norm_num at z' ⊢
    exact le_trans (by norm_num) z'
  have advance := add_one_le_exp (t/2-8)
  have z := mul_le_mul base advance (by linarith) (exp_pos _).le
  rw [←exp_add, show (8:ℝ)+(t/2-8)=t/2 by ring] at z
  have step : 64*t ≤ exp (t/2) := by linarith
  have squared := pow_le_pow_left₀ (by linarith : 0≤64*t) step 2
  rw [←exp_nat_mul] at squared
  norm_num at squared
  rw [show (2:ℝ)*(t/2)=t by ring] at squared
  change (64*t)^2 ≤ exp (log (log a)) at squared
  rw [exp_log Lpos] at squared
  have f : 2*t ≤ log a/(2000*t) := (le_div_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg t])
  have z' := exp_le_exp.mpr f
  rw [show 2*t=t+t by ring, exp_add, exp_log Lpos] at z'
  simpa [t,pow_two] using z'

private theorem scalar {a p k R : ℝ} (ha : 0<a) (hk : 0<k) (hr : 0<R)
    (large : (3:ℝ)^16 ≤ log a) (low : a*(log a)^2≤p)
    (high : p≤4*k*a*R*log p) : log a≤8*k*R := by
  let L := log a
  have L2 : 2≤L := by dsimp [L]; linarith
  let x := p/(a*L^2)
  have ax : 0<a*L^2 := by positivity
  have hx : 1≤x := (one_le_div₀ ax).2 low
  have xp : p=x*(a*L^2) := (div_mul_cancel₀ p ax.ne').symm
  have LL : 2*log L ≤ L := by
    have hh := log_le_sub_one_of_pos (show 0<L/2 by linarith)
    rw [log_div (by linarith) (by norm_num)] at hh
    linarith [log_two_lt_d9]
  have upper : log p ≤ x*(2*L) := by
    rw [xp,log_mul (by linarith) ax.ne', log_mul ha.ne' (by positivity),log_pow]
    have z := log_le_sub_one_of_pos (show 0<x by linarith)
    change log x+(L+2*log L)≤x*(2*L)
    nlinarith [mul_nonneg (show 0≤x-1 by linarith) (show 0≤2*L-1 by linarith)]
  have z := high.trans (mul_le_mul_of_nonneg_left upper (by positivity))
  rw [xp] at z
  have rearr : (x*a*L)*L ≤ (x*a*L)*(8*k*R) := by linarith only [z]
  exact le_of_mul_le_mul_left rearr (by positivity : 0<x*a*L)

private theorem member_dvd {m k j : ℕ} (hj : j<k) : m+j ∣ window m k :=
  Finset.dvd_prod_of_mem _ (mem_range.mpr hj)

private theorem prod_le {P : ℕ} (L : List ℕ) (h : ∀ p ∈ L, p≤P) : L.prod≤P^L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (h _ (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- Uniform in the base: assuming the stated published cyclotomic estimate,
an entry b^a with bounded Ω(b) has bounded exponent, in every position. -/
theorem exponent_le (bg : CyclotomicEstimate) {m k i b a R : ℕ}
    (hm : 0 < m) (hk : 2≤k) (hi : i<k) (hb : 2≤b) (hr : 0<R)
    (budget : b.primeFactorsList.length≤R) (pc : PC (window m k))
    (entry : m+i=b^a) : a ≤ exponentCap k R := by
  by_contra! outside
  let M := 3^16+8*k*R+1
  change 4^M<a at outside
  have hM : (M:ℝ)<log a := by
    have l4 : (1:ℝ) ≤ log 4 := (le_log_iff_exp_le (by norm_num)).2 (by linarith [exp_one_lt_three])
    have zz := log_lt_log (show 0 < (4:ℝ)^M by positivity) (show (4:ℝ)^M<a by exact_mod_cast outside)
    rw [log_pow] at zz
    linarith [mul_le_mul_of_nonneg_left l4 (Nat.cast_nonneg M)]
  have l_big : (3:ℝ)^16 ≤ log a := by
    dsimp [M] at hM
    push_cast at hM
    linarith [show 0≤(k:ℝ)*R by positivity]
  have a_pos : 0<a := lt_trans (pow_pos (by decide : 0<4) M) outside
  have a_large : 100^4≤a := by
    have mm : 14≤M := by dsimp [M]; omega
    have low := Nat.pow_le_pow_right (by decide : 0<4) mm
    omega
  have ksmall : k ≤ b^a := by
    have before : k ≤ M := by dsimp [M]; nlinarith
    calc
      k ≤ M := before
      _ ≤ 4^M := M.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
      _ ≤ a := outside.le
      _ ≤ b^a := a.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _)
  obtain ⟨y,hy,ydiv⟩ : ∃ y, (y+1=b^a ∨ y=b^a+1) ∧ y∣window m k := by
    cases i with
    | zero =>
      rw [Nat.add_zero] at entry
      exact ⟨m+1,Or.inr (by omega),member_dvd (by omega : 1<k)⟩
    | succ i =>
      exact ⟨m+i,Or.inl (by omega),member_dvd (by omega : i<k)⟩
  obtain ⟨p,hp,pdiv,pbig⟩ := bg b a y hb l_big hy
  let N := window m k
  have hn : 0<N := Finset.prod_pos fun j _ => by omega
  have ppN := dvd_trans pdiv ydiv
  have pmem : p∈N.primeFactors := (Nat.mem_primeFactors_of_ne_zero hn.ne').mpr ⟨hp,ppN⟩
  let P := N.primeFactors.max' ⟨p,pmem⟩
  have maxP := (Nat.mem_primeFactors_of_ne_zero hn.ne').mp (Finset.max'_mem _ ⟨p,pmem⟩)
  have pl : p≤P := Finset.le_max' _ p pmem
  have low : (a:ℝ)*(log a)^2≤P := (mul_le_mul_of_nonneg_left (log_power_bound l_big) (Nat.cast_nonneg a)).trans
    (pbig.trans (by exact_mod_cast pl))
  have aP : a ≤ P := by
    suffices (a:ℝ)≤P by exact_mod_cast this
    have one : 1≤(log a)^2 := by nlinarith [show 2≤log a by linarith only [l_big],sq_nonneg (log a-1)]
    exact (show (a:ℝ)≤a*(log a)^2 by nlinarith [mul_le_mul_of_nonneg_left one (Nat.cast_nonneg a)]).trans low
  have bdiv : b∣N := (dvd_pow_self b a_pos.ne').trans (entry ▸ member_dvd hi)
  have basebound : b≤P^R := by
    calc
      b = b.primeFactorsList.prod := (Nat.prod_primeFactorsList (by omega : b≠0)).symm
      _ ≤ P^b.primeFactorsList.length := prod_le _ fun q hq => Finset.le_max' _ q
        ((Nat.mem_primeFactors_of_ne_zero hn.ne').mpr ⟨Nat.prime_of_mem_primeFactorsList hq,
          (Nat.dvd_of_mem_primeFactorsList hq).trans bdiv⟩)
      _ ≤ P^R := Nat.pow_le_pow_right maxP.1.pos budget
  have Nsize : N≤(b^a*b^a)^k := by
    calc
      N ≤ ∏ _j ∈ range k, (b^a*b^a) := Finset.prod_le_prod' fun j hj => by
        have jj := mem_range.mp hj
        have z2 : 2≤b^a := hk.trans ksmall
        nlinarith [entry,ksmall]
      _ = _ := by simp
  have prim := Nat.le_of_dvd hn (primorial_dvd_of_prime hn pc maxP.1 maxP.2)
  have theta : Chebyshev.theta P ≤ 2*k*a*log b := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
    have ll := log_le_log (show (0:ℝ)<primorial P by exact_mod_cast primorial_pos P)
      (show (primorial P:ℝ)≤((b:ℝ)^a*(b:ℝ)^a)^k by exact_mod_cast (prim.trans Nsize))
    rw [log_pow,log_mul (by positivity) (by positivity),log_pow] at ll
    linarith only [ll]
  have lb := log_le_log (show (0:ℝ)<b by positivity) (show (b:ℝ)≤(P:ℝ)^R by exact_mod_cast basebound)
  rw [log_pow] at lb
  have largeP := theta_half (a_large.trans aP)
  have high : (P:ℝ)≤4*k*a*R*log P := by
    nlinarith [mul_le_mul_of_nonneg_left lb (show (0:ℝ)≤2*k*a by positivity)]
  have finish := scalar (Nat.cast_pos.mpr a_pos) (Nat.cast_pos.mpr (by omega : 0<k))
    (Nat.cast_pos.mpr hr) l_big low high
  dsimp [M] at hM
  push_cast at hM
  linarith

/-- Explicit search ceiling for Clements' original triple and quadruple statements. -/
def startCap (k R : ℕ) :=
  let e := exponentCap k R * R
  (height (e*4) 1)^e

private theorem factors {n a b R A : ℕ} (hn : n=b^a) (h : a≤A)
    (hb : b.primeFactorsList.length≤R) : n.primeFactorsList.length≤A*R := by
  have z := ArithmeticFunction.cardFactors_pow (m:=b) (k:=a)
  change (b^a).primeFactorsList.length = a * b.primeFactorsList.length at z
  rw [hn,z]
  exact Nat.mul_le_mul h hb

theorem triple (bg : CyclotomicEstimate) {m i b a R : ℕ}
    (hm : 0 < m) (hi : i<3) (hb : 2≤b) (hr : 0<R)
    (budget : b.primeFactorsList.length≤R) (pc : PC (m*(m+1)*(m+2)))
    (entry : m+i=b^a) : m ≤ startCap 3 R := by
  have pc' : PC (window m 3) := by simpa [window,prod_range_succ] using pc
  have h := exponent_le bg hm (by decide) hi hb hr budget pc' entry
  exact three_budget hm (Nat.mul_pos (by unfold exponentCap; positivity) hr) hi pc
    (factors entry h budget)

theorem quadruple (bg : CyclotomicEstimate) {m i b a R : ℕ}
    (hm : 0 < m) (hi : i<4) (hb : 2≤b) (hr : 0<R)
    (budget : b.primeFactorsList.length≤R) (pc : PC (m*(m+1)*(m+2)*(m+3)))
    (entry : m+i=b^a) : m ≤ startCap 4 R := by
  have pc' : PC (window m 4) := by simpa [window,prod_range_succ] using pc
  have h := exponent_le bg hm (by decide) hi hb hr budget pc' entry
  exact four_budget hm (Nat.mul_pos (by unfold exponentCap; positivity) hr) hi pc
    (factors entry h budget)

end OMA.PrimeCompleteWindows.PowerBudget

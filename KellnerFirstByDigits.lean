import KellnerDerivativeCoefficients

/-! At any prescribed minimum digit length, determine the first degree
in which a denominator prime of that length can occur. -/
namespace OMA.KellnerFirstByDigits
open Nat OMA.KellnerOrderThreshold
open private OMA.KellnerFirstObstruction.digit_step from KellnerFirstObstruction

private theorem single_top_digit {p : ℕ} (hp : 1<p) (m r : ℕ) (room : r+1<p) :
    (p.digits (p^m+r)).sum=1+r := by
  induction m generalizing r with
  | zero =>
    rw [pow_zero,Nat.digits_of_lt p (1+r) (by omega) (by omega)]
    simp
  | succ m ih =>
    rw [pow_succ,add_comm (p^m*p) r,OMA.KellnerFirstObstruction.digit_step hp]
    have rp : r<p := by omega
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt rp,Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt rp,zero_add]
    have top := ih 0 (by omega)
    simp only [add_zero] at top
    rw [top,add_comm]

private theorem earliest {t k p m : ℕ} (pp : p.Prime) (hk : 0<k) (large : p^(m+1)≤t)
    (digits : p≤(p.digits t).sum) (no : ∀ i<k, ¬p∣t+i) :
    k<p ∧ p^(m+1)+k*p≤t+k := by
  have no_gap : ¬gap t p<k := fun h=>by
    obtain ⟨i,ik,id⟩ := (next_multiple pp.pos).2 h
    exact no i ik id
  have rem : t%p<p := Nat.mod_lt t pp.pos
  have r0 : t%p≠0 := fun h=> no 0 hk (by simpa only [add_zero] using Nat.dvd_of_mod_eq_zero h)
  have gapk : k≤p-t%p := by simpa only [gap,if_neg r0,not_lt] using no_gap
  have kp : k<p := by omega
  let q := t/p
  have start : p^m≤q := (Nat.le_div_iff_mul_le pp.pos).2 (by simpa only [pow_succ] using large)
  rw [OMA.KellnerFirstObstruction.digit_step pp.one_lt] at digits
  change p≤t%p+(p.digits q).sum at digits
  have ds : k≤(p.digits q).sum := by omega
  have divide : t%p+p*q=t := Nat.mod_add_div t p
  refine ⟨kp,?_⟩
  by_cases high : p^m+k≤q
  · have wide := Nat.mul_le_mul_right p high
    rw [pow_succ]
    nlinarith only [wide,divide,Nat.zero_le (t%p)]
  · have representation : q=p^m+(q-p^m) := by omega
    have small : q-p^m+1<p := by omega
    have height := single_top_digit pp.one_lt m (q-p^m) small
    have sum : (p.digits q).sum=1+(q-p^m) := by
      nth_rw 1 [representation]
      exact height
    have qk : q+1=p^m+k := by omega
    have rk : t%p+k=p := by omega
    rw [pow_succ]
    nlinarith only [congrArg (p*·) qk,rk,divide]

private theorem attains {k p : ℕ} (m : ℕ) (pp : p.Prime) (hk : 0<k) (kp : k<p) :
    let t := (p-k)+p*(p^m+(k-1))
    p^(m+1)≤t ∧ p≤(p.digits t).sum ∧ ∀ i<k, ¬p∣t+i := by
  let q := p^m+(k-1)
  let t := (p-k)+p*q
  change p^(m+1)≤t ∧ p≤(p.digits t).sum ∧ ∀ i<k, ¬p∣t+i
  have rk : 0<p-k := by omega
  have rlt : p-k<p := by omega
  have md : t%p=p-k := by simp [t,Nat.mod_eq_of_lt rlt]
  have qt : t/p=q := by simp [t,Nat.add_mul_div_left,pp.pos,Nat.div_eq_of_lt rlt]
  have sq : (p.digits q).sum=k := by
    dsimp only [q]
    rw [single_top_digit pp.one_lt m (k-1) (by omega)]
    omega
  have lower : p^(m+1)≤t := by
    rw [pow_succ]
    dsimp [t,q]
    nlinarith only [Nat.zero_le (p-k),Nat.zero_le (p*(k-1))]
  refine ⟨lower,?_,?_⟩
  · rw [OMA.KellnerFirstObstruction.digit_step pp.one_lt,md,qt,sq]; omega
  · intro i ik dv
    have found := (next_multiple pp.pos).1 ⟨i,ik,dv⟩
    simp only [gap,md,if_neg rk.ne'] at found
    omega

/-- `m+2` is the minimum number of base-p digits of the translated degree.
The definition refers directly to the coefficients of Mathlib's polynomial. -/
def contributes (n k m p : ℕ) : Prop :=
  p.Prime ∧ p^(m+1)≤n-k+1 ∧
    ∃ j, p∣((Polynomial.derivative^[k] (Polynomial.bernoulli n)).coeff j).den

theorem original {k P : ℕ} (m : ℕ) (hk : 0<k) (pp : P.Prime) (kp : k<P)
    (least : ∀ p : ℕ, p.Prime → k<p → P≤p) :
    (∀ n < P^(m+1)+k*P-1, ¬∃ p, contributes n k m p) ∧
    (∀ p, contributes (P^(m+1)+k*P-1) k m p ↔ p=P) := by
  let D := P^(m+1)+k*P-1
  have classify {n p : ℕ} (hit : contributes n k m p) :
      P≤p ∧ p^(m+1)+k*p≤n+1 := by
    obtain ⟨pr,len,coeff⟩ := hit
    have pow_pos : p≤p^(m+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right pr.pos (show 1 ≤ m + 1 by omega)
    have kn : k≤n := by have := pr.two_le; omega
    obtain ⟨s,h⟩ := (KellnerDerivativeCoefficients.original n k p pr hk kn).1 coeff
    obtain ⟨gt,lower⟩ := earliest pr hk len s h
    exact ⟨least p pr gt,by omega⟩
  have powerP : P≤P^(m+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right pp.pos (show 1 ≤ m + 1 by omega)
  have mass : k≤k*P := by
    simpa only [mul_one] using Nat.mul_le_mul_left k pp.one_le
  have kd : k≤D := by dsimp [D];omega
  refine ⟨?_,?_⟩
  · rintro n early ⟨p,hit⟩
    obtain ⟨le,lower⟩ := classify hit
    have scale := Nat.mul_le_mul_left k le
    have pow := Nat.pow_le_pow_left le (m+1)
    omega
  · intro p
    constructor
    · intro hit
      obtain ⟨le,lower⟩ := classify hit
      by_contra ne
      have strict := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne le (Ne.symm ne)) hk
      have pow := Nat.pow_le_pow_left le (m+1)
      omega
    · intro eq
      subst p
      have aid : D-k+1=(P-k)+P*(P^m+(k-1)) := by
        dsimp only [D]
        have rep : P^(m+1)+k*P=( (P-k)+P*(P^m+(k-1)))+k := by
          rw [pow_succ]
          nlinarith only [congrArg (P*·) (Nat.sub_add_cancel (by omega : 1≤k)),
            Nat.sub_add_cancel kp.le]
        omega
      have ⟨len,digits,clear⟩ := attains m pp hk kp
      refine ⟨pp,by rw [aid]; exact len,?_⟩
      exact (KellnerDerivativeCoefficients.original D k P pp hk kd).2 (by rw [aid]; exact ⟨digits,clear⟩)

#print axioms original
end OMA.KellnerFirstByDigits

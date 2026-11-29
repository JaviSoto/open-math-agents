import Mathlib

/-! Lucas's theorem, stated as the range of available base-p digit masses. -/

namespace OMA.KellnerProductDigits

theorem step {p : ℕ} (hp : 1<p) (n : ℕ) :
    (p.digits n).sum = n%p+(p.digits (n/p)).sum := by
  by_cases zero : n=0
  · simp [zero]
  · rw [Nat.digits_def' hp (by omega),List.sum_cons]

private theorem split_choose {p n h : ℕ} [Fact p.Prime] :
    p∣n.choose h ↔ p∣(n%p).choose (h%p) ∨ p∣(n/p).choose (h/p) := by
  have eqn := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=n) (k:=h) (p:=p)
  rw [←(Fact.out : p.Prime).dvd_mul, ←Nat.modEq_zero_iff_dvd, ←Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => eqn.symm.trans h, fun h => eqn.trans h⟩

theorem monotone {p : ℕ} [Fact p.Prime] (n h : ℕ) (unit : ¬p∣n.choose h) :
    (p.digits h).sum ≤ (p.digits n).sum := by
  have pr : p.Prime := Fact.out
  induction n using Nat.strong_induction_on generalizing h with
  | h n ih =>
    have le : h≤n := by
      by_contra! lt
      exact unit (by rw [Nat.choose_eq_zero_of_lt lt]; exact dvd_zero _)
    by_cases zero : n=0
    · have : h=0 := by omega
      simp [this,zero]
    rw [step pr.one_lt h, step pr.one_lt n]
    have no := fun s => unit (split_choose.mpr s)
    have units : h%p ≤ n%p := by
      by_contra! lt
      apply no (Or.inl ?_)
      simp [Nat.choose_eq_zero_of_lt lt]
    exact Nat.add_le_add units (ih (n/p) (Nat.div_lt_self (by omega) pr.one_lt) (h/p)
      (fun dvd => no (Or.inr dvd)))

private theorem small_unit {p r u : ℕ} (pr : p.Prime) (lt : r<p) (le : u≤r) :
    ¬p∣r.choose u := by
  intro dv
  have f : p∣r.factorial := by
    rw [←Nat.choose_mul_factorial_mul_factorial le]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _
  exact not_le.mpr lt (pr.dvd_factorial.mp f)

/-- Every requested mass below the digit sum can be chosen without a p-carry. -/
theorem select_mass {p : ℕ} [Fact p.Prime] (n s : ℕ) (le : s≤(p.digits n).sum) :
    ∃ h≤n, (p.digits h).sum=s ∧ ¬p∣n.choose h := by
  have pr : p.Prime := Fact.out
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases zero : n=0
    · subst n
      simp only [Nat.digits_zero,List.sum_nil, Nat.le_zero] at le
      subst s
      exact ⟨0,le_rfl,by simp,by simp [pr.not_dvd_one]⟩
    let u := min s (n%p)
    have ur : u≤n%p := min_le_right _ _
    have us : u ≤ s := min_le_left _ _
    have ul : u<p := ur.trans_lt (Nat.mod_lt _ pr.pos)
    have sum := step pr.one_lt n
    have rest : s-u ≤ (p.digits (n/p)).sum := by dsimp [u]; omega
    obtain ⟨h,hl,mass,unit⟩ := ih (n/p) (Nat.div_lt_self (by omega) pr.one_lt) (s-u) rest
    let w := u+p*h
    have modw : w%p=u := by simp [w,Nat.mod_eq_of_lt ul]
    have divw : w/p=h := by simp [w,Nat.add_mul_div_left,pr.pos,Nat.div_eq_of_lt ul]
    refine ⟨w,?_,?_,?_⟩
    · have eqn := Nat.mod_add_div n p
      dsimp [w]
      exact (Nat.add_le_add ur (Nat.mul_le_mul_left p hl)).trans_eq eqn
    · rw [step pr.one_lt w,modw,divw,mass]; omega
    · rw [split_choose,modw,divw]
      exact fun alt => alt.elim (small_unit pr (Nat.mod_lt _ pr.pos) ur) unit

theorem pos_sum {p h : ℕ} (hp : 1<p) (hh : 0<h) : 0<(p.digits h).sum := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    rw [step hp]
    by_cases z : h/p=0
    · have eqn := Nat.mod_add_div h p; simp [z] at eqn ⊢; omega
    · have := ih (h/p) (Nat.div_lt_self hh hp) (Nat.pos_of_ne_zero z); omega

theorem mod_mass {p h : ℕ} (hp : 1<p) :
    h ≡ (p.digits h).sum [MOD p-1] := by
  by_cases eq : p=2
  · subst p; change h % 1 = _ % 1; omega
  exact Nat.modEq_digits_sum (p-1) p (by
    have := Nat.mod_eq_sub_mod (show p-1≤p by omega)
    rw [this]; simp [Nat.mod_eq_of_lt (show 1<p-1 by omega),show p-(p-1)=1 by omega]) h

end OMA.KellnerProductDigits

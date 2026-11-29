import Mathlib

/-! A digit-sum witness near the square root, for higher Bernoulli derivatives. -/

namespace OMA.KellnerSquareWindow

open Finset

private theorem digit_sum {t p : ℕ} (hp : 1 < p) (ht : t < p^2) :
    (p.digits t).sum = t % p + t / p := by
  have step (x : ℕ) : (p.digits x).sum = x % p + (p.digits (x / p)).sum := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [Nat.digits_def' hp (Nat.pos_of_ne_zero hx), List.sum_cons]
  have hlt : t / p < p := (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [sq] using ht)
  rw [step t]
  by_cases h : t / p = 0
  · simp [h]
  · rw [Nat.digits_of_lt p (t / p) h hlt]
    simp

private theorem bounds {m L t p : ℕ} (hm : 0 < m) (hlo : m^2 ≤ t)
    (hhi : t < (m+1)^2) (left : m < p) (right : p ≤ m+L) :
    t / p + p ∈ Icc (2*m) (2*m + L^2/m + 2) := by
  have eqn := Nat.mod_add_div t p
  have rem := Nat.mod_lt t (show 0 < p by omega)
  have h₁ : 2*m ≤ t/p + p := by
    by_contra! h
    have hh := Nat.mul_le_mul_left p (show t/p + p + 1 ≤ 2*m by omega)
    nlinarith [sq_nonneg ((p:ℤ)-m)]
  have hprod : m*(t/p+p-2*m) ≤ L^2+2*m := by
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le left.le
    have hsq : w^2 ≤ L^2 := Nat.pow_le_pow_left (by omega) _
    have hy : t/p+p-2*m+2*m = t/p+p := by omega
    have hmul := Nat.mul_le_mul_right (t/p+p-2*m) left.le
    subst p
    have eqs : (m+w)*(t/(m+w)+(m+w)-2*m) + m^2 + t%(m+w) = t+w^2 := by
      nlinarith [congrArg (fun x : ℕ => (m+w)*x) hy]
    have top : t ≤ m^2+2*m := Nat.le_of_lt_succ (by nlinarith)
    nlinarith [Nat.zero_le (t%(m+w))]
  have bound : t/p+p-2*m ≤ (L^2+2*m)/m :=
    (Nat.le_div_iff_mul_le hm).2 (by simpa [Nat.mul_comm] using hprod)
  rw [Nat.add_mul_div_right _ _ hm] at bound
  exact mem_Icc.mpr ⟨h₁,by omega⟩

private theorem phase_ne {t p v : ℕ} (lt : p < v) (small : t / p < p)
    (nonzero : 0 < t % p) (bad : t % v + t / v < v) :
    t/p+p ≠ t/v+v := by
  intro same
  set Q := t / v
  set R := t % v
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show p+1 ≤ v by omega)
  have qeq : t/p = Q + 1 + d := by omega
  have e₁ := Nat.mod_add_div t p
  have e₂ := Nat.mod_add_div t v
  change R + v*Q = t at e₂
  rw [qeq] at e₁ small
  rw [hd] at e₂ bad
  nlinarith [Nat.mul_le_mul_left d (show Q + 1 + d ≤ p by omega)]

/-- At most L²/m + 3 of the nondivisor bases above √t can have digit sum below the base. -/
theorem bad_count (t m L : ℕ) (hm : 0 < m) (hlo : m^2 ≤ t) (hhi : t < (m+1)^2)
    (S : Finset ℕ) (within : ∀ p ∈ S, m < p ∧ p ≤ m+L)
    (bad : ∀ p ∈ S, ¬p ∣ t ∧ (p.digits t).sum < p) :
    S.card ≤ L^2/m + 3 := by
  let f := fun p : ℕ => t/p+p
  have cmp {p v : ℕ} (hp : p∈S) (hv : v∈S) (h : p < v) : f p ≠ f v := by
    have top (w : ℕ) (hw : w∈S) : t < w^2 :=
      hhi.trans_le (Nat.pow_le_pow_left (by have := (within w hw).1; omega) 2)
    have pos : 1 < v := by have := (within v hv).1; omega
    apply phase_ne h ((Nat.div_lt_iff_lt_mul (by have := (within p hp).1; omega)).2
      (by simpa [sq] using top p hp))
    · exact Nat.pos_of_ne_zero (fun he => (bad p hp).1 (Nat.dvd_of_mod_eq_zero he))
    · rw [←digit_sum pos (top _ hv)]; exact (bad v hv).2
  have inj : Set.InjOn f S := by
    intro p hp v hv eqn
    rcases lt_trichotomy p v with h|h|h
    · exact False.elim (cmp hp hv h eqn)
    · exact h
    · exact False.elim (cmp hv hp h eqn.symm)
  have incl : S.image f ⊆ Icc (2*m) (2*m+L^2/m+2) := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    exact bounds hm hlo hhi (within p hp).1 (within p hp).2
  have := card_le_card incl
  rw [card_image_of_injOn inj, Nat.card_Icc] at this
  generalize L^2/m = B at *
  omega

/-- If enough primes lie in the window, one supplies a denominator factor avoiding
all k consecutive integers t,...,t+k-1. The constants allow k=3 with p>m+2. -/
theorem window (t m L k : ℕ) (hm : 0 < m) (hk : 1 ≤ k) (hlo : m^2 ≤ t)
    (hhi : t < (m+1)^2) (S : Finset ℕ)
    (within : ∀ p ∈ S, p.Prime ∧ m < p ∧ m+k ≤ p ∧ p ≤ m+L)
    (size : L^2/m + 3 + k < S.card) :
    ∃ p ∈ S, p ≤ (p.digits t).sum ∧ ∀ i < k, ¬p ∣ t+i := by
  classical
  let divs := fun i : ℕ => S.filter (fun p => p ∣ t+i)
  let D := (range k).biUnion divs
  let B := S.filter (fun p => ¬p ∣ t ∧ (p.digits t).sum < p)
  have one {i : ℕ} (hi : i < k) : (divs i).card ≤ 1 := by
    rw [card_le_one]
    intro p hp q hq
    obtain ⟨hp,hpd⟩ := mem_filter.mp hp
    obtain ⟨hq,hqd⟩ := mem_filter.mp hq
    by_contra npq
    have cop := (Nat.coprime_primes (within p hp).1 (within q hq).1).2 npq
    have dv := cop.mul_dvd_of_dvd_of_dvd hpd hqd
    have low := Nat.mul_le_mul (within p hp).2.2.1 (within q hq).2.2.1
    have pos : 0 < t+i := by nlinarith
    have le := Nat.le_of_dvd pos dv
    by_cases h : k = 1
    · subst k
      have : i=0 := by omega
      subst i
      exact not_lt_of_ge (low.trans le) (by simpa [sq] using hhi)
    · nlinarith [Nat.mul_self_le_mul_self (show 2 ≤ k by omega),
        Nat.mul_le_mul_left m (show 2 ≤ k by omega),
        Nat.mul_le_mul_left k (show 1 ≤ k by omega)]
  have dc : D.card ≤ k := calc
    D.card ≤ ∑ i ∈ range k, (divs i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range k, 1 := sum_le_sum (fun i hi => one (mem_range.mp hi))
    _ = k := by simp
  have bc := bad_count t m L hm hlo hhi B
    (fun p hp => ⟨(within p (mem_filter.mp hp).1).2.1, (within p (mem_filter.mp hp).1).2.2.2⟩)
    (fun _ hp => (mem_filter.mp hp).2)
  by_contra! no
  have inc : S ⊆ D ∪ B := by
    intro p hp
    by_cases h : ∃ i < k, p ∣ t+i
    · obtain ⟨i,hi,hd⟩ := h
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hp,hd⟩⟩)
    · push Not at h
      have ds : (p.digits t).sum < p := by
        by_contra! ge
        obtain ⟨i,hi,dv⟩ := no p hp ge
        exact h i hi dv
      exact mem_union_right _ (mem_filter.mpr ⟨hp, by simpa using h 0 hk,ds⟩)
  have := (card_le_card inc).trans (card_union_le D B)
  omega

end OMA.KellnerSquareWindow

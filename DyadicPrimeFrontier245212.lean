import FixedLeastPair245212

/-! A symbolic bound on each odd prime-power slot, valid at every
dyadic order and independent of the other prime factors. -/
namespace OMA.DyadicPrimeFrontier245212
open Nat Finset OMA.Smooth245212
open scoped ArithmeticFunction.sigma

private theorem binary (k : ℕ) : 2*(k:ℚ) < X 2 (some k)*((k:ℚ)+1) := by
  have y := OMA.CapOrder245212.y_short Nat.prime_two k
  have eq : X 2 (some k)=2-Y 2 (some k) := by norm_num [X]; ring
  rw [eq]
  nlinarith only [y]

private theorem geometric {p : ℕ} (pp : p.Prime) (a : ℕ) :
    Y p (some a)*((a:ℚ)+1) < (p:ℚ)/((p:ℚ)-1) := by
  let r : ℚ := (p:ℚ)⁻¹
  have p1 : (1:ℚ)<p := by exact_mod_cast pp.one_lt
  have r1 : r<1 := inv_lt_one_of_one_lt₀ p1
  have rp : 0<r := inv_pos.mpr (by positivity)
  have ap : (0:ℚ)<(a:ℚ)+1 := by positivity
  have first : Y p (some a)*((a:ℚ)+1)=(1-r^(a+1))/(1-r) := by
    change (((r^(a+1)-1)/(r-1))/((a:ℚ)+1))*((a:ℚ)+1)=_
    rw [div_mul_cancel₀ _ ap.ne']
    field_simp [ne_of_lt (sub_neg.mpr r1),ne_of_gt (sub_pos.mpr r1)]
    ring
  have last : 1/(1-r)=(p:ℚ)/((p:ℚ)-1) := by
    dsimp [r]
    field_simp [ne_of_gt (show (0:ℚ)<p by positivity),ne_of_gt (sub_pos.mpr p1)]
  rw [first,←last]
  exact (div_lt_div_iff_of_pos_right (sub_pos.mpr r1)).mpr (sub_lt_self 1 (pow_pos rp _))

private theorem oddLower {p : ℕ} (pp : p.Prime) (a : ℕ) :
    (p:ℚ)*(((a:ℚ)+1)*((p:ℚ)-1)-1) <
      X p (some a)*((a:ℚ)+1)*((p:ℚ)-1)^2 := by
  have p1 : (1:ℚ)<p := by exact_mod_cast pp.one_lt
  have pos := sub_pos.mpr p1
  have y := mul_lt_mul_of_pos_right (geometric pp a) pos
  rw [div_mul_cancel₀ _ pos.ne'] at y
  have identity : X p (some a)*((a:ℚ)+1)*((p:ℚ)-1)^2 =
      p*((a:ℚ)+1)*((p:ℚ)-1)-Y p (some a)*((a:ℚ)+1)*((p:ℚ)-1) := by
    unfold X
    field_simp [pos.ne']
    ring
  rw [identity]
  nlinarith only [y]

theorem exponent_product {p k a : ℕ} (pp : p.Prime)
    (balance : X 2 (some k)*X p (some a)<2) :
    ((a:ℚ)+1)*((p:ℚ)-1)*((k:ℚ)+1-p) < k*p := by
  have p1 : (1:ℚ)<p := by exact_mod_cast pp.one_lt
  have p2 : (2:ℚ)≤p := by exact_mod_cast pp.two_le
  have a0 : (0:ℚ)≤a := by positivity
  have a1 : (1:ℚ)≤(a:ℚ)+1 := by linarith
  have low : 0≤(p:ℚ)*(((a:ℚ)+1)*((p:ℚ)-1)-1) := by
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le a1 (by linarith))
  have prod := mul_le_mul (binary k).le (oddLower pp a).le low
    (mul_nonneg (x_nonneg (by decide : 1<2) _) (by positivity))
  let scale := ((k:ℚ)+1)*(((a:ℚ)+1)*((p:ℚ)-1)^2)
  have positive : 0<scale := by dsimp [scale]; positivity
  have exactUpper : (X 2 (some k)*((k:ℚ)+1))*(X p (some a)*((a:ℚ)+1)*((p:ℚ)-1)^2)<2*scale := by
    calc _ = (X 2 (some k)*X p (some a))*scale := by dsimp [scale]; ring
      _ < _ := mul_lt_mul_of_pos_right balance positive
  have bound := prod.trans_lt exactUpper
  dsimp only [scale] at bound
  nlinarith only [bound]

private theorem onePower {p : ℕ} (pp : p.Prime) :
    X p (some 1)*(2*(p:ℚ))=2*(p:ℚ)+1 := by
  have p1 : (1:ℚ)<p := by exact_mod_cast pp.one_lt
  unfold X
  rw [y_avg pp.one_lt]
  norm_num [sum_range_succ]
  field_simp [ne_of_gt (sub_pos.mpr p1),ne_of_gt (show (0:ℚ)<p by positivity)]
  ring

theorem order {p k a : ℕ} (pp : p.Prime) (ap : 0<a)
    (balance : X 2 (some k)*X p (some a)<2) : k<2*p := by
  have p1 : (1:ℚ)<p := by exact_mod_cast pp.one_lt
  have yy := y_anti pp.one_lt ap
  have lower : X p (some 1)≤X p (some a) := by
    unfold X
    exact add_le_add_right
      (div_le_div_of_nonneg_right (sub_le_sub_left yy 1) (sub_nonneg.mpr p1.le)) 1
  have bound := (mul_le_mul_of_nonneg_left lower (x_nonneg (by decide : 1<2) _)).trans_lt balance
  let C := ((k:ℚ)+1)*(2*(p:ℚ))
  have product : (X 2 (some k)*((k:ℚ)+1))*(X p (some 1)*(2*(p:ℚ)))<2*C := by
    calc _ = (X 2 (some k)*X p (some 1))*C := by dsimp [C]; ring
      _ < _ := mul_lt_mul_of_pos_right bound (by dsimp [C]; positivity)
  rw [onePower pp] at product
  have a := mul_lt_mul_of_pos_right (binary k) (show 0<2*(p:ℚ)+1 by positivity)
  have h := a.trans product
  dsimp only [C] at h
  exact_mod_cast (show (k:ℚ)<2*p by nlinarith only [h])

/-- The exact integer upper endpoint implied by the symbolic prefix veto. -/
def cap (p k : ℕ) : ℕ := (k*p-1)/((p-1)*(k+1-p))-1

theorem exponent_cap {p k a : ℕ} (pp : p.Prime) (front : p ≤ k)
    (balance : X 2 (some k)*X p (some a)<2) : a ≤ cap p k := by
  have strict := exponent_product pp balance
  have den : 0 < (p-1)*(k+1-p) :=
    Nat.mul_pos (Nat.sub_pos_of_lt pp.one_lt) (Nat.sub_pos_of_lt (Nat.lt_succ_of_le front))
  have normal : ((a+1)*((p-1)*(k+1-p)) : ℕ) < k*p := by
    apply (Nat.cast_lt (α:=ℚ)).mp
    push_cast [Nat.cast_sub pp.one_le, Nat.cast_sub (front.trans (Nat.le_succ k))]
    simpa only [mul_assoc] using strict
  have upto := (Nat.le_div_iff_mul_le den).mpr (show (a+1)*((p-1)*(k+1-p)) ≤ k*p-1 by omega)
  unfold cap
  omega

/-- At or above the least odd prime, only a finite symbolic prefix rectangle
remains. The predicate `Rows` can be checked independently at each prime. -/
def Rows (least : ℕ) : Prop :=
  ∀ {k a p q b c : ℕ}, least ≤ k → k < 2*least → 0 < a → a ≤ cap least k →
    p.Prime → q.Prime → least < p → p < q → 0 < b → 0 < c →
    OeisA245212.a (2^k*least^a*p^b*q^c) ≠ (σ 1 (2^k*least^a*p^b*q^c) : ℤ)

theorem original {least k a p q b c : ℕ} (lp : least.Prime) (lo : least ≠ 2)
    (rows : Rows least) (order₀ : least ≤ k) (ap : 0 < a) (pp : p.Prime) (qp : q.Prime)
    (gt : least < p) (pq : p < q) (bp : 0 < b) (cp : 0 < c) :
    OeisA245212.a (2^k*least^a*p^b*q^c) ≠ (σ 1 (2^k*least^a*p^b*q^c) : ℤ) := by
  intro hit
  have cop (r : ℕ) (rp : r.Prime) (above : least < r) : (2^k*least^a).Coprime r :=
    (((coprime_primes prime_two rp).mpr (by have := lp.two_le; omega)).pow_left k).mul_left
      (((coprime_primes lp rp).mpr above.ne).pow_left a)
  have veto : X 2 (some k)*X least (some a)<2 :=
    OMA.FixedLeastPair245212.veto lp (by have := lp.two_le; omega)
      (Nat.mul_pos (pow_pos pp.pos b) (pow_pos qp.pos c))
      (((cop p pp gt).pow_right b).mul_right ((cop q qp (gt.trans pq)).pow_right c))
      (by simpa only [mul_assoc] using hit) le_rfl le_rfl
  exact rows order₀ (order lp ap veto) ap (exponent_cap lp order₀ veto) pp qp gt pq bp cp hit

#print axioms exponent_product
#print axioms order
#print axioms original
end OMA.DyadicPrimeFrontier245212

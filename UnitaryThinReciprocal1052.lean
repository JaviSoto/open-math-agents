import Mathlib

/-! A thin-product constraint and a common prime floor jointly control the
reciprocal sum without a separate bound on the number of primes. -/
namespace OMA.UnitaryThinReciprocal1052
open Finset

theorem one_add_sum_le_prod (s : Finset ℕ) (f : ℕ → ℚ) (nn : ∀ x∈s, 0≤f x) :
    1+∑x∈s,f x ≤ ∏x∈s,(1+f x) := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [sum_insert hx,prod_insert hx]
    have nz := nn x (mem_insert_self _ _)
    have sn := sum_nonneg (fun i hi => nn i (mem_insert_of_mem hi))
    have h := ih (fun i hi => nn i (mem_insert_of_mem hi))
    nlinarith [mul_nonneg nz sn,mul_nonneg nz (sub_nonneg.mpr h)]

theorem sum_bound {S : Finset ℕ} (floor : ∀ z∈S, 6500000≤z)
    (denom : ∀ z∈S, S.card+3≤z)
    (thin : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))≤2101/2097) :
    ∑z∈S, 1/(z:ℚ) ≤ 1/58500 := by
  by_cases short : S.card≤111
  · calc
      _ ≤ ∑z∈S, (1:ℚ)/6500000 := sum_le_sum fun z hz =>
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast floor z hz)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        have c : (S.card:ℚ)≤111 := by exact_mod_cast short
        linarith
  let k:ℚ:=S.card
  let f (z:ℕ):ℚ:=(k+3)/((z:ℚ)-2-k)
  have get (z) (hz:z∈S): (0:ℚ)<(z:ℚ)-2-k := by
    have lim : (k+3)≤(z:ℚ) := by dsimp [k]; exact_mod_cast denom z hz
    linarith
  have kne : 0≤k := by dsimp [k]; positivity
  have feq : ∏ z∈S, (1+f z)=∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) := by
    apply prod_congr rfl
    intro z hz
    change 1+(k+3)/((z:ℚ)-2-k)=((z:ℚ)+1)/((z:ℚ)-2-k)
    field_simp [(get z hz).ne']; ring
  have lin := (one_add_sum_le_prod S f (fun z hz=>div_nonneg (by linarith) (get z hz).le)).trans (feq ▸ thin)
  have each : (k+3)*(∑z∈S,1/(z:ℚ))≤∑z∈S,f z := by
    rw [mul_sum]
    apply sum_le_sum
    intro z hz
    unfold f
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by linarith) (get z hz)
    linarith
  have kl : 112≤k := by dsimp [k]; exact_mod_cast (show 112≤S.card by omega)
  by_contra! big
  have scale := mul_lt_mul_of_pos_left big (show 0<k+3 by linarith)
  have fbig: (4:ℚ)/2097 < (k+3)*(1/58500) := by linarith
  linarith

#print axioms sum_bound
end OMA.UnitaryThinReciprocal1052

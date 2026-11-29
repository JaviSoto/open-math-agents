import BalanceOrders245212

/-! A necessary two-adic test for exponent pairs in the seven-adic family.
It can reject a pair before recovering the still-unknown last prime. -/
namespace OMA.SevenCountParity245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.ExactSigma245212
open scoped ArithmeticFunction.sigma

def compatible (weight surplus : ℕ) : Prop :=
  if weight < 10 then weight = surplus + 3
  else if weight = 10 then 7 < surplus
  else surplus = 7

instance (weight surplus : ℕ) : Decidable (compatible weight surplus) := by
  unfold compatible
  infer_instance

def weight (a b c : ℕ) := v₂ (a+2)+v₂ (b+2)+v₂ (c+2)
def fixedSurplus (a p b : ℕ) := surplus 7 a+surplus p b

def possible (a p b c : ℕ) : Prop :=
  let e := weight a b c
  let s := fixedSurplus a p b
  if Odd c then
    if e < 10 then s+3 ≤ e else if e = 10 then True else s ≤ 7
  else compatible e s

instance (a p b c : ℕ) : Decidable (possible a p b c) := by
  unfold possible
  infer_instance

theorem exact_order {a b c p q : ℕ} (pp : p.Prime) (qp : q.Prime) (gt : 7 < p) (pq : p < q)
    (hit : OeisA245212.a (2^6*7^a*p^b*q^c)=(σ 1 (2^6*7^a*p^b*q^c):ℤ)) :
    compatible (weight a b c) (fixedSurplus a p b+surplus q c) := by
  let P : Fin 3 → ℕ := ![7,p,q]
  let E : Fin 3 → ℕ := ![a,b,c]
  have prime (i) : (P i).Prime := by fin_cases i <;> simp [P,pp,qp] <;> decide
  have op := pp.odd_of_ne_two (by omega)
  have oq := qp.odd_of_ne_two (by omega)
  have odd (i) : Odd (P i) := by fin_cases i <;> simp [P,op,oq] <;> decide
  have inj : P.Injective := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [P] <;> omega
  have repr : 2^6*total P E=2^6*7^a*p^b*q^c := by simp [total,Fin.prod_univ_three,P,E,mul_assoc]
  have rule := OMA.BalanceOrders245212.trichotomy P E prime odd inj 6 (by rwa [repr])
  have v7 : v₂ 7 = 0 := by decide +kernel
  simp [Fin.sum_univ_three,P,E,v7] at rule
  unfold compatible weight fixedSurplus
  split
  · omega
  · split <;> omega

theorem sound {a b c p q : ℕ} (pp : p.Prime) (qp : q.Prime) (gt : 7 < p) (pq : p < q)
    (hit : OeisA245212.a (2^6*7^a*p^b*q^c)=(σ 1 (2^6*7^a*p^b*q^c):ℤ)) :
    possible a p b c := by
  have fit := exact_order pp qp gt pq hit
  unfold possible
  dsimp only
  by_cases odd : Odd c
  · rw [if_pos odd]
    unfold compatible at fit
    split at fit
    next low =>
      rw [if_pos low]
      omega
    next low =>
      rw [if_neg low]
      split
      · trivial
      · split at fit <;> omega
  · simpa [odd,surplus] using fit

#print axioms sound
end OMA.SevenCountParity245212

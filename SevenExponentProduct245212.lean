import BalanceOrders245212

/-! When seven has odd multiplicity, two-adic balance restricts the other two
exponents at every size, independently of their prime bases. -/
namespace OMA.SevenExponentProduct245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.ExactSigma245212
open scoped ArithmeticFunction.sigma

theorem original {a b c p q : ℕ} (ap : Odd a) (pp : p.Prime) (qp : q.Prime)
    (gt : 7<p) (pq : p<q)
    (hit : OeisA245212.a (2^6*7^a*p^b*q^c)=(σ 1 (2^6*7^a*p^b*q^c):ℤ)) :
    32 ∣ (b+2)*(c+2) ∧ (Even b → Even c → ¬64 ∣ (b+2)*(c+2)) := by
  let P : Fin 3 → ℕ := ![7,p,q]
  let E : Fin 3 → ℕ := ![a,b,c]
  have prime (i) : (P i).Prime := by fin_cases i <;> simp [P,pp,qp] <;> decide
  have op := pp.odd_of_ne_two (by omega)
  have oq := qp.odd_of_ne_two (by omega)
  have odd (i) : Odd (P i) := by fin_cases i <;> simp [P,op,oq] <;> decide
  have inj : P.Injective := by intro i j h;fin_cases i <;> fin_cases j <;> simp_all [P] <;> omega
  have repr : 2^6*total P E=2^6*7^a*p^b*q^c := by simp [total,Fin.prod_univ_three,P,E,mul_assoc]
  have rule:=OMA.BalanceOrders245212.trichotomy P E prime odd inj 6 (by rwa [repr])
  have av : v₂ (a+2)=0 := OMA.WeightVal245212.val_odd (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ap;omega))
  have sv : surplus 7 a=2 := by rw [surplus,if_pos ap]; decide +kernel
  have hv : v₂ 7=0 := by decide +kernel
  simp [Fin.sum_univ_three,P,E,av,sv,hv] at rule
  have product := mul_val (by omega : b+2≠0) (by omega : c+2≠0)
  have nz : (b+2)*(c+2)≠0 := by positivity
  constructor
  · apply (Nat.prime_two.pow_dvd_iff_le_factorization nz (k:=5)).mpr
    change 5≤v₂ ((b+2)*(c+2))
    omega
  · intro eb ec bad
    have bs : surplus p b=0 := by simp [surplus,Nat.not_odd_iff_even.mpr eb]
    have cs : surplus q c=0 := by simp [surplus,Nat.not_odd_iff_even.mpr ec]
    have six := (Nat.prime_two.pow_dvd_iff_le_factorization nz (k:=6)).mp bad
    change 6≤v₂ ((b+2)*(c+2)) at six
    omega

#print axioms original

theorem residue_classes {a b c p q : ℕ} (ap : Odd a) (pp : p.Prime) (qp : q.Prime)
    (gt : 7<p) (pq : p<q)
    (hit : OeisA245212.a (2^6*7^a*p^b*q^c)=(σ 1 (2^6*7^a*p^b*q^c):ℤ)) :
    (b%8=6 ∨ c%8=6) ∧ (Odd b → c%32=30) ∧ (Odd c → b%32=30) := by
  have div := (original ap pp qp gt pq hit).1
  have orders := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : (b+2)*(c+2)≠0) (k:=5)).mp div
  change 5≤v₂ ((b+2)*(c+2)) at orders
  rw [mul_val (by omega) (by omega)] at orders
  have mod8 (e : ℕ) (h : 3≤v₂ (e+2)) : e%8=6 := by
    have d : 8∣e+2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega) (k:=3)).mpr h
    omega
  have mod32 (e : ℕ) (h : 5≤v₂ (e+2)) : e%32=30 := by
    have d : 32∣e+2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega) (k:=5)).mpr h
    omega
  have oddZero (e : ℕ) (od : Odd e) : v₂ (e+2)=0 :=
    OMA.WeightVal245212.val_odd (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp od;omega))
  constructor
  · by_cases h : 3≤v₂ (b+2)
    · exact Or.inl (mod8 _ h)
    · exact Or.inr (mod8 _ (by omega))
  exact ⟨fun h => mod32 _ (by have := oddZero _ h;omega),fun h => mod32 _ (by have := oddZero _ h;omega)⟩

#print axioms residue_classes
end OMA.SevenExponentProduct245212

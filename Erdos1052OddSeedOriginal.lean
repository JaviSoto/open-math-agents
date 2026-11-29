import OMAReductions.R_Erdos1052_erdos_1052_R1
import Erdos1052ThreeAdicLayers

/-! Translate the checked odd-exponent obstructions back to the original
unitary-perfect condition. -/
namespace OMA.Erdos1052OddSeedOriginal
open Nat Finset OMA.Erdos1052OddSeedObstructions
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul sum_udiv_of_isUnitaryPerfect)

private theorem balance {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd_two : Odd (padicValNat 2 n)) :
    Balance (padicValNat 2 n) ((n.primeFactors.erase 2).erase 3) := by
  let P := (n.primeFactors.erase 2).erase 3
  let a := padicValNat 2 n
  have hn := (sum_udiv_of_isUnitaryPerfect perfect).1.ne'
  have h2val : n.factorization 2=a := Nat.factorization_def n prime_two
  have a1 : 1≤a := by obtain ⟨k,h⟩ := odd_two; change a=2*k+1 at h; omega
  have h2 : 2∈n.primeFactors :=
    mem_primeFactors.mpr ⟨prime_two,(prime_two.dvd_iff_one_le_factorization hn).mpr (by rw [h2val]; exact a1),hn⟩
  have h3 : 3∈n.primeFactors := mem_primeFactors.mpr ⟨prime_three,
    (prime_three.dvd_iff_one_le_factorization hn).mpr (by rw [c3];decide),hn⟩
  have h3' : 3∈n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,h3⟩
  have props (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p∣n := by
    have t := mem_erase.mp hp
    have u := mem_erase.mp t.2
    obtain ⟨hp,hd,_⟩ := mem_primeFactors.mp u.2
    exact ⟨hp,u.1,t.1,hd⟩
  have un (p : ℕ) (hp : p∈P) : n.factorization p=1 := by
    obtain ⟨pr,p2,p3,dp⟩ := props p hp
    have positive := pr.factorization_pos_of_dvd hn dp
    by_contra! different
    have pd := (pr.pow_dvd_iff_le_factorization hn).mpr (show 2≤n.factorization p by omega)
    exact p3 ((single p).mp ⟨pr,p2,pd⟩)
  have split (f : ℕ→ℕ) : ∏ p∈n.primeFactors,f p = (∏ p∈P,f p)*f 3*f 2 := by
    dsimp only [P]
    rw [prod_erase_mul _ f h3',prod_erase_mul _ f h2]
  constructor
  · intro p hp
    obtain ⟨pr,p2,p3,_⟩ := props p hp
    refine ⟨pr,?_⟩
    have low := pr.two_le
    by_contra! lt
    have eq : p=4 := by omega
    exact (by decide : ¬Nat.Prime 4) (eq ▸ pr)
  · have plus : (∏ p∈P,(1+p^n.factorization p)) = ∏ p∈P,(p+1) := by
      apply prod_congr rfl
      intro p hp
      rw [un p hp,pow_one,add_comm]
    have simple : (∏ p∈P,p^n.factorization p) = ∏ p∈P,p := by
      apply prod_congr rfl
      intro p hp
      rw [un p hp,pow_one]
    have numer := split (fun p => 1+p^n.factorization p)
    rw [h2val,c3,plus] at numer
    have size : n=2^a*243*(∏ p∈P,p) := calc
      n = ∏ p∈n.primeFactors,p^n.factorization p := prod_primeFactors_pow_factorization hn
      _ = _ := by
        have s := split (fun p => p^n.factorization p)
        rw [c3,h2val,simple] at s
        rw [s]
        ring
    have eq := prod_eq_two_mul perfect
    rw [numer] at eq
    nth_rw 1 [size] at eq
    change (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p)
    rw [pow_succ]
    linear_combination eq

theorem checked_divisors {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd_two : Odd (padicValNat 2 n)) :
    ∀ d∈({263,283,293,337,367,397,443,449}:Finset ℕ), ¬d∣padicValNat 2 n := by
  have ok := balance perfect single c3 odd_two
  intro d hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excludes_263 ok odd_two
  · exact excludes_283 ok odd_two
  · exact excludes_293 ok odd_two
  · exact excludes_337 ok odd_two
  · exact excludes_367 ok odd_two
  · exact excludes_397 ok odd_two
  · exact excludes_443 ok odd_two
  · exact excludes_449 ok odd_two

theorem odd_order_layer_budget {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd_two : Odd (padicValNat 2 n)) :
    let a := padicValNat 2 n
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)+a.factorization 3≤4 :=
  OMA.Erdos1052ThreeAdicLayers.layer_budget (balance perfect single c3 odd_two) odd_two

theorem odd_order_layer_budget_sharp {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd_two : Odd (padicValNat 2 n)) :
    let a := padicValNat 2 n
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)+a.factorization 3+
      (if 9∣a then 1 else 0)≤4 := by
  dsimp only
  by_cases yes : 9∣padicValNat 2 n
  · rw [if_pos yes]
    have sharp := OMA.Erdos1052ThreeAdicLayers.layer_budget_at_nine
      (balance perfect single c3 odd_two) odd_two yes
    omega
  · simpa only [if_neg yes,add_zero] using odd_order_layer_budget perfect single c3 odd_two

#print axioms checked_divisors
#print axioms odd_order_layer_budget
#print axioms odd_order_layer_budget_sharp
end OMA.Erdos1052OddSeedOriginal

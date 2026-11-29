import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1
import Erdos1052OddSeedOriginal

/-! The odd-exponent 3^5 branch splits into three cases by the exponent of
three in the exponent of two. Prime-power seed layers consume the same
three-adic budget as the factor of 2^a+1, so counting layers (rather than
base primes) gives progressively tighter assumptions in each case. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
open Nat Finset
open OMA.Erdos1052OddSeedOriginal

def Narrow (three : ℕ) : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 3=5 →
    let a := padicValNat 2 n
    262≤a → 61∣n → 31∣n → Odd a →
    (∀ d, 10≤d → d≤257 → d∉({11,13}:Finset ℕ) → a%(2*d)≠d) →
    (∀ p∈a.primeFactors, p∈({3,5,7,11,13}:Finset ℕ) ∨ 258≤p) →
    a.factorization 3=three →
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)≤4-three →
    (∀ d∈({263,283,293,337,367,397,443,449}:Finset ℕ), ¬d∣a) →
    (n.primeFactors.filter (fun p=>p%12=1)).card≤A

def H1 : Prop := Narrow 0
def H2 : Prop := Narrow 1
def H3 : Prop := Narrow 2

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨C0,h0⟩ ⟨C1,h1⟩ ⟨C2,h2⟩
  refine ⟨max C0 (max C1 C2),?_⟩
  intro n perfect single c3 start n61 n31 odd _ skip large
  let a := padicValNat 2 n
  have layers := odd_order_layer_budget perfect single c3 odd
  have forbidden := checked_divisors perfect single c3 odd
  have a0 : a≠0 := by obtain ⟨j,hj⟩ := odd; change a=2*j+1 at hj;omega
  have no27 : ¬(27:ℕ)∣a := by
    rintro ⟨k,hk⟩
    change Odd a at odd
    have ok : Odd k := (Nat.odd_mul.mp (hk ▸ odd)).2
    obtain ⟨j,hj⟩ := ok
    have bad := skip 27 (by decide) (by decide) (by decide)
    apply bad
    change a%54=27
    rw [hk,hj]
    omega
  have exp_cap : a.factorization 3≤2 := by
    by_contra! high
    exact no27 ((Nat.prime_three.pow_dvd_iff_le_factorization a0).mpr high)
  change (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)+a.factorization 3≤4 at layers
  have fit {t : ℕ} (he : a.factorization 3=t) :
      (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)≤4-t := by omega
  by_cases is0 : a.factorization 3=0
  · exact (h0 n perfect single c3 start n61 n31 odd skip large is0 (fit is0) forbidden).trans
      (le_max_left ..)
  by_cases is1 : a.factorization 3=1
  · exact (h1 n perfect single c3 start n61 n31 odd skip large is1 (fit is1) forbidden).trans
      ((le_max_left ..).trans (le_max_right ..))
  have is2 : a.factorization 3=2 := by omega
  exact (h2 n perfect single c3 start n61 n31 odd skip large is2 (fit is2) forbidden).trans
    ((le_max_right ..).trans (le_max_right ..))

#print axioms main
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1

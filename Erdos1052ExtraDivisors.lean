import Erdos1052OddSeedOriginal

/-! Additional unconditional restrictions from the 100-million seed sieve. -/
namespace OMA.Erdos1052ExtraDivisors
open Nat Finset OMA.Erdos1052OddSeedObstructions
open private OMA.Erdos1052OddSeedOriginal.balance from Erdos1052OddSeedOriginal

private theorem no_467 {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a) : ¬467∣a := by
  intro div
  have first := seed ok odd div (by norm_num : Nat.Prime 33702457) (by decide) (by decide +kernel)
  have next := child ok first (by norm_num : Nat.Prime 16851229) (by decide) (by decide)
  have last := child ok next (by norm_num : Nat.Prime 307) (by decide) (by decide)
  exact duplicate ok next last (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide) (by decide)

private theorem no_523 {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a) : ¬523∣a := by
  intro div
  have first := seed ok odd div (by norm_num : Nat.Prime 83207209) (by decide) (by decide +kernel)
  have last := child ok first (by norm_num : Nat.Prime 2729) (by decide) (by decide)
  exact duplicate ok first last (by decide) (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide)

private theorem no_631 {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a) : ¬631∣a := by
  intro div
  have first := seed ok odd div (by norm_num : Nat.Prime 8309009) (by decide) (by decide +kernel)
  have last := child ok first (by norm_num : Nat.Prime 2689) (by decide) (by decide)
  exact duplicate ok first last (by decide) (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide)

private theorem no_919 {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a) : ¬919∣a := by
  intro div
  have first := seed ok odd div (by norm_num : Nat.Prime 14968673) (by decide) (by decide +kernel)
  have last := child ok first (by norm_num : Nat.Prime 118799) (by decide) (by decide)
  exact term_square ok last (by norm_num : Nat.Prime 5) (by decide) (by decide)

private theorem no_1531 {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a) : ¬1531∣a := by
  intro div
  have first := seed ok odd div (by norm_num : Nat.Prime 24260227) (by decide) (by decide +kernel)
  exact duplicate ok (core ok) first (by decide) (by norm_num : Nat.Prime 31) (by decide) (by decide) (by decide)

theorem original {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (c3 : n.factorization 3=5)
    (odd : Odd (padicValNat 2 n)) :
    ∀ d∈({467,523,631,919,1531}:Finset ℕ), ¬d∣padicValNat 2 n := by
  have ok := OMA.Erdos1052OddSeedOriginal.balance perfect single c3 odd
  intro d hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl
  · exact no_467 ok odd
  · exact no_523 ok odd
  · exact no_631 ok odd
  · exact no_919 ok odd
  · exact no_1531 ok odd

#print axioms original
end OMA.Erdos1052ExtraDivisors

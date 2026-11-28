import RankThreeLocation1024_245212
import RankThreeSevenRange84_245212

namespace OMA.RankThreeLocationAfter84_245212
open Nat
open scoped ArithmeticFunction.sigma

theorem original {n : ℕ} (pos : 0<n) (rank : (n.primeFactors.erase 2).card=3)
    (hit : OeisA245212.a n=(σ 1 n:ℤ)) :
    64∣n ∧ ¬3∣n ∧ ¬5∣n ∧ (7∣n ↔ n.factorization 2=6) ∧
      (7∣n → 85≤n.factorization 7 ∧ n.factorization 7≤127) ∧
      (¬7∣n → 512∣n) ∧ (¬7∣n → ¬11∣n → 1024∣n) := by
  obtain ⟨dy,no3,no5,seven,_,high,higher⟩:=OMA.RankThreeLocation1024_245212.original pos rank hit
  have bound:=(OMA.RankThreeSevenRange84_245212.original pos rank hit).2.2.2
  exact ⟨dy,no3,no5,seven,fun dvd7=>(bound dvd7).2,high,higher⟩

#print axioms original
end OMA.RankThreeLocationAfter84_245212

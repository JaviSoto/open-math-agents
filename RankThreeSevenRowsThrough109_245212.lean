import RankThreeSevenRange102_245212
import CountHybridA107
import CountHybridA108
import CountHybridA109

/-! Exclude the next three fixed exponents directly at an original input. -/
namespace OMA.RankThreeSevenRowsThrough109_245212
open Nat
open scoped ArithmeticFunction.sigma

theorem original {n : ℕ} (pos : 0<n) (rank : (n.primeFactors.erase 2).card=3)
    (k : n.factorization 2=6)
    (lo : 107≤n.factorization 7) (hi : n.factorization 7≤109) :
    OeisA245212.a n≠(σ 1 n:ℤ) := by
  generalize h : n.factorization 7 = a at lo hi
  interval_cases a
  · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<107) CountHybridA107.original pos rank k h
  · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<108) CountHybridA108.original pos rank k h
  · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<109) CountHybridA109.original pos rank k h

#print axioms original
end OMA.RankThreeSevenRowsThrough109_245212

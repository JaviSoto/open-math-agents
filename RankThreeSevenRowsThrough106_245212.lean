import RankThreeSevenRange102_245212
import CountHybridA103
import CountHybridA104
import CountHybridA105
import CountHybridA106

/-! Check the new exclusions directly at the original input, independently
of the earlier global theorem locating the remaining range. -/
namespace OMA.RankThreeSevenRowsThrough106_245212
open Nat
open scoped ArithmeticFunction.sigma

theorem original {n : ℕ} (pos : 0<n) (rank : (n.primeFactors.erase 2).card=3)
    (k : n.factorization 2=6)
    (lo : 103≤n.factorization 7) (hi : n.factorization 7≤106) :
    OeisA245212.a n≠(σ 1 n:ℤ) := by
  generalize h : n.factorization 7 = a at lo hi
  interval_cases a
  · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<103) CountHybridA103.original pos rank k h
  · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<104) CountHybridA104.original pos rank k h
  · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<105) CountHybridA105.original pos rank k h
  · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<106) CountHybridA106.original pos rank k h

#print axioms original
end OMA.RankThreeSevenRowsThrough106_245212

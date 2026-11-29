import RankThreeSevenRange102_245212
import CountHybridA111
import CountHybridA115

/-! Two further fixed exponents of seven checked from the original equation. -/
namespace OMA.RankThreeSevenRows111115_245212
open scoped ArithmeticFunction.sigma

theorem original {n : ℕ} (pos : 0<n) (rank : (n.primeFactors.erase 2).card=3)
    (k : n.factorization 2=6) (seven : n.factorization 7=111 ∨ n.factorization 7=115) :
    OeisA245212.a n≠(σ 1 n:ℤ) := by
  rcases seven with h | h
  · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<111)
      CountHybridA111.original pos rank k h
  · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<115)
      CountHybridA115.original pos rank k h

#print axioms original
end OMA.RankThreeSevenRows111115_245212

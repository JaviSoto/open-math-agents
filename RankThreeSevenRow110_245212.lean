import RankThreeSevenRange102_245212
import CountHybridA110

/-! The exact exponent 110 of seven is impossible at dyadic order six
with three distinct odd prime divisors. -/
namespace OMA.RankThreeSevenRow110_245212
open scoped ArithmeticFunction.sigma

theorem original {n : ℕ} (pos : 0<n) (rank : (n.primeFactors.erase 2).card=3)
    (k : n.factorization 2=6) (seven : n.factorization 7=110) :
    OeisA245212.a n≠(σ 1 n:ℤ) :=
  RankThreeSevenRange102_245212.fixed_row (by decide : 0<110) CountHybridA110.original
    pos rank k seven

#print axioms original
end OMA.RankThreeSevenRow110_245212

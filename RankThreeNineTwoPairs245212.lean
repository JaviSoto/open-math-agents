import RankThreeNineMiddleGlue245212
import NineElevenResult

/-! At dyadic order nine, a three-odd-prime exception must begin with
11 and one of 97 or 101. The third odd prime and all exponents are free. -/
namespace OMA.RankThreeNineTwoPairs245212
open scoped ArithmeticFunction.sigma

theorem original {n : ℕ} (pos : 0<n) (rank : (n.primeFactors.erase 2).card=3)
    (v2 : n.factorization 2=9) (hit : OeisA245212.a n=(σ 1 n:ℤ)) :
    ∃ q r a b c : ℕ, q.Prime ∧ r.Prime ∧ 11<q ∧ q<r ∧ 0<a ∧ 0<b ∧ 0<c ∧
      (q=97 ∨ q=101) ∧ n=512*11^a*q^b*r^c ∧ 11∣n ∧ q∣n :=
  OMA.RankThreeNineMiddle245212.of_set OMA.NineNative245212.RankThreeNineEleven245212.middle pos rank v2 hit

#print axioms original
end OMA.RankThreeNineTwoPairs245212

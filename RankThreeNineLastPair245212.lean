import RankThreeNineMiddleGlue245212
import NineLast101Result

/-! The last possible pair of initial odd primes at dyadic order nine. -/
namespace OMA.RankThreeNineLastPair245212
open scoped ArithmeticFunction.sigma

theorem original {n : ℕ} (pos : 0<n) (rank : (n.primeFactors.erase 2).card=3)
    (v2 : n.factorization 2=9) (hit : OeisA245212.a n=(σ 1 n:ℤ)) :
    ∃ r a b c : ℕ, r.Prime ∧ 101<r ∧ 0<a ∧ 0<b ∧ 0<c ∧ n=512*11^a*101^b*r^c := by
  obtain ⟨q,r,a,b,c,_,pr,_,qr,ap,bp,cp,rfl,eqn,_,_⟩:=
    OMA.RankThreeNineMiddle245212.of_set OMA.NineNative245212.RankThreeNineLast101_245212.middle pos rank v2 hit
  exact ⟨r,a,b,c,pr,qr,ap,bp,cp,eqn⟩

#print axioms original
end OMA.RankThreeNineLastPair245212

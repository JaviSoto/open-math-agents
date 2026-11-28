import RankThreeSevenCounts245212
import CountWindowA85Through2275
import CountDirectA85From2276

/-! The original input cannot have exact exponent 85 at the prime seven. -/
namespace OMA.RankThreeSevenRange85_245212
open Nat
open scoped ArithmeticFunction.sigma

theorem original {n:ℕ} (pos:0<n) (rank:(n.primeFactors.erase 2).card=3)
    (hit:OeisA245212.a n=(σ 1 n:ℤ)) (seven:7∣n) :
    n.factorization 2=6 ∧ 86≤n.factorization 7 ∧ n.factorization 7≤127 := by
  obtain ⟨dy,lo,hi⟩:=(OMA.RankThreeSevenRange84_245212.original pos rank hit).2.2.2 seven
  refine ⟨dy,?_,hi⟩
  by_contra! small
  obtain ⟨p,q,b,c,pp,qp,gt,pq,bp,cp,rep⟩:=OMA.RankThreeSevenWitness245212.witness pos rank hit seven
  have a : n.factorization 7=85 := by omega
  rw [a] at rep
  have eqn:=(congrArg (fun v:ℕ=>OeisA245212.a v=(σ 1 v:ℤ)) rep).mp hit
  have lower:=OMA.CountWindowA85Through2275.original pp qp gt pq bp cp eqn
  exact OMA.CountDirectA85From2276.original pp qp gt pq bp cp lower eqn

#print axioms original
end OMA.RankThreeSevenRange85_245212

import RankThreeSevenRange85_245212
import CountWindowA86Through1836
import CountDirectA86From1837

/-! The original input cannot have exact exponent 86 at the prime seven. -/
namespace OMA.RankThreeSevenRange86_245212
open Nat
open scoped ArithmeticFunction.sigma

theorem original {n:ℕ} (pos:0<n) (rank:(n.primeFactors.erase 2).card=3)
    (hit:OeisA245212.a n=(σ 1 n:ℤ)) (seven:7∣n) :
    n.factorization 2=6 ∧ 87≤n.factorization 7 ∧ n.factorization 7≤127 := by
  obtain ⟨dy,lo,hi⟩:=OMA.RankThreeSevenRange85_245212.original pos rank hit seven
  refine ⟨dy,?_,hi⟩
  by_contra! small
  obtain ⟨p,q,b,c,pp,qp,gt,pq,bp,cp,rep⟩:=OMA.RankThreeSevenWitness245212.witness pos rank hit seven
  have a : n.factorization 7=86 := by omega
  rw [a] at rep
  have eqn:=(congrArg (fun v:ℕ=>OeisA245212.a v=(σ 1 v:ℤ)) rep).mp hit
  have lower:=OMA.CountWindowA86Through1836.original pp qp gt pq bp cp eqn
  exact OMA.CountDirectA86From1837.original pp qp gt pq bp cp lower eqn

#print axioms original
end OMA.RankThreeSevenRange86_245212

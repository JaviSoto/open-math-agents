import RankThreeSevenRange84_245212
import CountResidueTable245212
import SevenExponentProduct245212

/-! Recover the actual middle prime of an original input and bound it by
its row of the checked count table. -/
namespace OMA.RankThreeSevenCounts245212
open Nat OMA.CountResidueTable245212
open scoped ArithmeticFunction.sigma

private theorem max_prime {a:ℕ} (lo:85≤a) (hi:a≤127) : (limits a).2≤450625536 := by
  interval_cases a <;> decide +kernel

theorem original {n:ℕ} (pos:0<n) (rank:(n.primeFactors.erase 2).card=3)
    (hit:OeisA245212.a n=(σ 1 n:ℤ)) (seven:7∣n) :
    let a:=n.factorization 7
    ∃p q b c:ℕ, p.Prime ∧ q.Prime ∧ 7<p ∧ p<q ∧ 0<b ∧ 0<c ∧
      n=2^6*7^a*p^b*q^c ∧ (limits a).1≤(b+1)*(c+1) ∧ p≤(limits a).2 ∧
      p≤450625536 ∧ (Odd a → b%8=6 ∨ c%8=6) := by
  dsimp only
  obtain ⟨p,q,b,c,pp,qp,gt,pq,bp,cp,rep⟩:=OMA.RankThreeSevenWitness245212.witness pos rank hit seven
  obtain ⟨_,lo,hi⟩:=(OMA.RankThreeSevenRange84_245212.original pos rank hit).2.2.2 seven
  have eqn:=(congrArg (fun v:ℕ=>OeisA245212.a v=(σ 1 v:ℤ)) rep).mp hit
  obtain ⟨low,up⟩:=OMA.CountResidueTable245212.original lo hi pp qp gt pq bp cp eqn
  exact ⟨p,q,b,c,pp,qp,gt,pq,bp,cp,rep,low,up,up.trans (max_prime lo hi),
    fun od=>(OMA.SevenExponentProduct245212.residue_classes od pp qp gt pq eqn).1⟩

#print axioms original
end OMA.RankThreeSevenCounts245212

import RankThreeLocation1024_245212

/-! Convert an exclusion on the ordered middle prime into a restriction
on the original integer. This version keeps its three-prime support. -/
namespace OMA.RankThreeNineMiddle245212
open Nat Finset
open scoped ArithmeticFunction.sigma

theorem sorted_support {n k : ℕ} (pos : 0<n) (v2 : n.factorization 2=k)
    (rank : (n.primeFactors.erase 2).card=3) :
    ∃ p q r a b c : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p<q ∧ q<r ∧
      0<a ∧ 0<b ∧ 0<c ∧ n.primeFactors.erase 2={p,q,r} ∧ n=2^k*p^a*q^b*r^c := by
  let m:=ordCompl[2] n
  have om : Odd m:=Nat.coprime_two_left.mp (Nat.coprime_ordCompl prime_two pos.ne')
  have same : m.primeFactors=n.primeFactors.erase 2 := by
    dsimp [m];rw [←Nat.support_factorization,Nat.factorization_ordCompl,Finsupp.support_erase,Nat.support_factorization]
  have card : m.primeFactors.card=3 := same ▸ rank
  let P : Fin 3 ↪o ℕ := m.primeFactors.orderEmbOfFin card
  let e (i : Fin 3):=m.factorization (P i)
  have mem (i : Fin 3) : P i∈m.primeFactors := m.primeFactors.orderEmbOfFin_mem card i
  have pr (i) := prime_of_mem_primeFactors (mem i)
  have ep (i) : 0<e i := (pr i).factorization_pos_of_dvd om.pos.ne' (dvd_of_mem_primeFactors (mem i))
  have lift : Finset.univ.map P.toEmbedding=m.primeFactors := m.primeFactors.map_orderEmbOfFin_univ card
  have prod:=Nat.prod_primeFactors_pow_factorization om.pos.ne'
  rw [←lift,prod_map,Fin.prod_univ_three] at prod
  change m=(P 0)^(e 0)*(P 1)^(e 1)*(P 2)^(e 2) at prod
  refine ⟨P 0,P 1,P 2,e 0,e 1,e 2,pr 0,pr 1,pr 2,P.strictMono (by decide),P.strictMono (by decide),
    ep 0,ep 1,ep 2,?_,?_⟩
  · rw [←same,←lift]
    ext x
    simp only [mem_map,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩;fin_cases i <;> simp
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  · have id : 2^k*m=n := by simpa only [v2,m] using Nat.ordProj_mul_ordCompl_eq_self n 2
    rw [←id,prod];simp only [mul_assoc]

theorem of_set {Q : ℕ → Prop}
    (middle : ∀{q r a b c : ℕ}, q.Prime → r.Prime → 11<q → q<r → 0<a → 0<b → 0<c →
       OeisA245212.a (512*11^a*q^b*r^c)=(σ 1 (512*11^a*q^b*r^c):ℤ) → Q q)
    {n : ℕ} (pos : 0<n) (rank : (n.primeFactors.erase 2).card=3) (v2 : n.factorization 2=9)
    (hit : OeisA245212.a n=(σ 1 n:ℤ)) :
    ∃ q r a b c : ℕ, q.Prime ∧ r.Prime ∧ 11<q ∧ q<r ∧ 0<a ∧ 0<b ∧ 0<c ∧
      Q q ∧ n=512*11^a*q^b*r^c ∧ 11∣n ∧ q∣n := by
  obtain ⟨_,no3,no5,seven,_,_,both⟩:=OMA.RankThreeLocation1024_245212.original pos rank hit
  have no7 : ¬7∣n := fun h=>by have := seven.mp h;omega
  have el : 11∣n := by
    by_contra no11
    have bad : 10≤n.factorization 2 := (prime_two.pow_dvd_iff_le_factorization pos.ne').mp (both no7 no11)
    omega
  obtain ⟨p,q,r,a,b,c,pp,qp,rp,pq,qr,ap,bp,cp,supp,repr⟩:=sorted_support pos v2 rank
  have low:=OMA.RankThreeLocation256_245212.least_eleven no3 no5 no7 p (supp ▸ (by simp))
  have mem : 11∈n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide,el,pos.ne'⟩⟩
  rw [supp] at mem
  simp only [mem_insert,mem_singleton] at mem
  have hp : p=11 := by omega
  subst p
  have belongs : q∈n.primeFactors.erase 2 := supp ▸ (by simp)
  have qdvd:=dvd_of_mem_primeFactors (mem_erase.mp belongs).2
  rw [repr] at hit
  exact ⟨q,r,a,b,c,qp,rp,pq,qr,ap,bp,cp,middle qp rp pq qr ap bp cp hit,repr,el,qdvd⟩

theorem of_middle
    (middle : ∀{q r a b c : ℕ}, q.Prime → r.Prime → 11<q → q<r → 0<a → 0<b → 0<c →
       OeisA245212.a (512*11^a*q^b*r^c)=(σ 1 (512*11^a*q^b*r^c):ℤ) → q=97 ∨ q=101)
    {n : ℕ} (pos : 0<n) (rank : (n.primeFactors.erase 2).card=3) (v2 : n.factorization 2=9)
    (hit : OeisA245212.a n=(σ 1 n:ℤ)) : 11∣n ∧ (97∣n ∨ 101∣n) := by
  obtain ⟨q,_,_,_,_,_,_,_,_,_,_,_,alt,_,el,qdvd⟩:=of_set middle pos rank v2 hit
  obtain eq|eq:=alt
  · exact ⟨el,Or.inl (eq ▸ qdvd)⟩
  · exact ⟨el,Or.inr (eq ▸ qdvd)⟩

end OMA.RankThreeNineMiddle245212

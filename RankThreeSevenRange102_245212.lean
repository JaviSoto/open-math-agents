import RankThreeLeastPrimeValues245212
import WeightedDivisorObstacle245212
import CountHybridA102

/-! A compact bridge to the original integer at any positive exponent of
seven, using only its weighted divisors and ordered prime factors. -/
namespace OMA.RankThreeSevenRange102_245212
open Nat Finset
open scoped ArithmeticFunction.sigma

theorem fixed_row {n a : ℕ} (apos : 0<a)
    (test : ∀ {p q b c : ℕ}, p.Prime → q.Prime → 7<p → p<q → 0<b → 0<c →
      OeisA245212.a (2^6*7^a*p^b*q^c)=(σ 1 (2^6*7^a*p^b*q^c):ℤ) → False)
    (pos : 0<n) (rank : (n.primeFactors.erase 2).card=3)
    (k : n.factorization 2=6) (seven : n.factorization 7=a) : OeisA245212.a n≠(σ 1 n:ℤ) := by
  intro hit
  have dyadic : 2^6∣n := (prime_two.pow_dvd_iff_le_factorization (k:=6) pos.ne').mpr k.ge
  have sd : 7∣n := Nat.dvd_of_factorization_pos (by omega)
  have s7 : 7∈n.primeFactors.erase 2 :=
    mem_erase.mpr ⟨by decide,mem_primeFactors.mpr ⟨by decide,sd,pos.ne'⟩⟩
  have no3 : ¬3∣n := by
    intro d3
    have dv := (by decide : Nat.Coprime (2^6) 3).mul_dvd_of_dvd_of_dvd dyadic d3
    exact (OMA.WeightedDivisorObstacle245212.original (by decide) pos dv hit).not_ge (by decide +kernel)
  have no5 : ¬5∣n := by
    intro d5
    have first := (by decide : Nat.Coprime (2^6) 7).mul_dvd_of_dvd_of_dvd dyadic sd
    have dv := (by decide : Nat.Coprime (2^6*7) 5).mul_dvd_of_dvd_of_dvd first d5
    exact (OMA.WeightedDivisorObstacle245212.original (by decide) pos dv hit).not_ge (by decide +kernel)
  have least (p : ℕ) (member : p∈n.primeFactors.erase 2) : 7≤p := by
    obtain ⟨p2,pm⟩ := mem_erase.mp member
    have pp := prime_of_mem_primeFactors pm
    have dp := dvd_of_mem_primeFactors pm
    have p3 : p≠3 := fun h=>no3 (h ▸ dp)
    have p5 : p≠5 := fun h=>no5 (h ▸ dp)
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
    have le := pp.two_le
    omega
  obtain ⟨p,q,pp,qp,gt,pq,_,bp,cp,rep⟩ :=
    OMA.RankThreeLeastPrimeShape245212.factorizations pos rank s7 least
  rw [k,seven] at rep
  exact test pp qp gt pq bp cp ((congrArg (fun v : ℕ=>OeisA245212.a v=(σ 1 v:ℤ)) rep).mp hit)

theorem original {n : ℕ} (pos : 0<n) (rank : (n.primeFactors.erase 2).card=3)
    (k : n.factorization 2=6) (seven : n.factorization 7=102) : OeisA245212.a n≠(σ 1 n:ℤ) :=
  fixed_row (by decide : 0<102) OMA.CountHybridA102.original pos rank k seven

#print axioms original
end OMA.RankThreeSevenRange102_245212

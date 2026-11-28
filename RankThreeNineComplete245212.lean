import RankThreeNineLastPair245212
import NineFinalBothRows

/-! There is no equality at dyadic order nine for an integer with exactly
three distinct odd prime divisors. Outside the multiples of seven, every
such equality would therefore be divisible by 1024. -/
namespace OMA.RankThreeNineComplete245212
open Nat
open scoped ArithmeticFunction.sigma

theorem exclude {n : ℕ} (pos : 0<n) (rank : (n.primeFactors.erase 2).card=3)
    (v2 : n.factorization 2=9) : OeisA245212.a n≠(σ 1 n:ℤ) := by
  intro hit
  obtain ⟨r,a,b,c,rp,qr,ap,bp,cp,shape⟩:=
    OMA.RankThreeNineLastPair245212.original pos rank v2 hit
  rw [shape] at hit
  exact OMA.NineFinal245212.exclude rp qr ap bp cp hit

theorem original {n : ℕ} (pos : 0<n) (rank : (n.primeFactors.erase 2).card=3)
    (hit : OeisA245212.a n=(σ 1 n:ℤ)) :
    (7∣n ∧ n.factorization 2=6) ∨ (¬7∣n ∧ 1024∣n) := by
  obtain ⟨_,_,_,sev,_,prev,_⟩:=OMA.RankThreeLocation1024_245212.original pos rank hit
  by_cases h : 7∣n
  · exact Or.inl ⟨h,sev.mp h⟩
  · right;refine ⟨h,?_⟩
    have lower : 9≤n.factorization 2 := (prime_two.pow_dvd_iff_le_factorization pos.ne').mp (prev h)
    have nz : n.factorization 2≠9 := fun eqn=>exclude pos rank eqn hit
    exact (prime_two.pow_dvd_iff_le_factorization pos.ne').mpr (show 10≤n.factorization 2 by omega)

#print axioms original
end OMA.RankThreeNineComplete245212

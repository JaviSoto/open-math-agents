import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Factorial

/-! Append one prime to an exact support while preserving every local first-order
Bernoulli class. The supplied local test may be any predicate periodic modulo
twice the predecessor of each prime. -/
namespace OMA.SupportGrowthMestrovic
open Nat Finset

theorem extend (H : ℕ → ℕ → Prop)
    (period : ∀ {q a b}, q.Prime → a ≡ b [MOD 2*(q-1)] → H q a → H q b)
    {n p : ℕ} (hn : 0<n) (pp : p.Prime) (hp : 5≤p)
    (largest : ∀ q∈n.primeFactors, q≤p)
    (old : ∀ q∈n.primeFactors, H q n) (fresh : H p n) :
    ∃ h : ℕ, 0<h ∧ ∀ t : ℕ, 0<t →
      let N := n*p^(h*t)
      N % 4 = n % 4 ∧ N.primeFactors = insert p n.primeFactors ∧
        ∀ q∈N.primeFactors, H q N := by
  let m := 4*(p-1).factorial
  have np : ¬p∣4 := fun h => (by omega : ¬p≤4) (Nat.le_of_dvd (by decide) h)
  have cp : p.Coprime m := pp.coprime_iff_not_dvd.mpr (by
    intro dvd
    rcases pp.dvd_mul.mp dvd with dv|dv
    · exact np dv
    · have := (pp.dvd_factorial.mp dv); omega)
  have mp : 0<m := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  refine ⟨m.totient,Nat.totient_pos.mpr mp,?_⟩
  intro t ht
  dsimp only
  have pe : p^(m.totient*t) ≡ 1 [MOD m] := by
    simpa only [pow_mul, one_pow] using (Nat.ModEq.pow_totient cp).pow t
  have ne : n*p^(m.totient*t) ≡ n [MOD m] := by simpa only [mul_one] using pe.mul_left n
  have fs : (n*p^(m.totient*t)).primeFactors = insert p n.primeFactors := by
    rw [Nat.primeFactors_mul hn.ne' (pow_ne_zero _ pp.ne_zero),
      Nat.primeFactors_prime_pow (Nat.mul_pos (Nat.totient_pos.mpr mp) ht).ne' pp]
    ext q; simp
  refine ⟨ne.of_dvd (dvd_mul_right 4 _),fs,?_⟩
  intro q hq
  rw [fs,mem_insert] at hq
  obtain ⟨prime,le,hit⟩ : q.Prime ∧ q≤p ∧ H q n := by
    rcases hq with rfl|h
    · exact ⟨pp,le_rfl,fresh⟩
    · exact ⟨(Nat.mem_primeFactors.mp h).1,largest _ h,old _ h⟩
  have dq : q-1 ∣ (p-1).factorial :=
    Nat.dvd_factorial (by have := prime.two_le; omega) (by omega)
  have dm : 2*(q-1) ∣ m := Nat.mul_dvd_mul (by decide) dq
  exact period prime (ne.of_dvd dm).symm hit

#print axioms extend
end OMA.SupportGrowthMestrovic

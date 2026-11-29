import Mathlib

/-! A powerful number is one in which each prime divisor occurs at least
twice. This gives a structural corollary of the finite square-pair census. -/
namespace OMA.PowerfulSupportMestrovic

def Powerful (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p∣n → p^2∣n

/-- Below L⁵, a powerful number with no prime factor below L either has
prime-power support or is exactly the square of a product of distinct primes. -/
theorem shape {n L : ℕ} (big : 2≤n) (bound : n<L^5) (full : Powerful n)
    (large : ∀ p : ℕ, p.Prime → p∣n → L≤p) :
    IsPrimePow n ∨ ∃ p q : ℕ, L≤p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ n=(p*q)^2 := by
  by_cases h : IsPrimePow n
  · exact Or.inl h
  right
  obtain ⟨p,hp,q,hq,ne⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le big).mp h
  obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨qp,qn,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨c,hc⟩ := (Nat.coprime_pow_primes 2 2 pp qp ne).mul_dvd_of_dvd_of_dvd
    (full p pp pn) (full q qp qn)
  have pl := large p pp pn
  have ql := large q qp qn
  have one : c=1 := by
    by_contra different
    obtain ⟨r,rp,rc⟩ := Nat.exists_prime_and_dvd different
    have rn : r∣n := hc ▸ dvd_mul_of_dvd_right rc _
    have rl := (large r rp rn).trans (Nat.le_of_dvd (by by_contra! z;simp [show c=0 by omega] at hc;omega) rc)
    have inequality := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left pl 2) (Nat.pow_le_pow_left ql 2)) rl
    rw [←hc,show L^2*L^2*L=L^5 by ring] at inequality
    omega
  rw [one,mul_one,←mul_pow] at hc
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨p,q,pl,lt,pp,qp,hc⟩
  · exact ⟨q,p,ql,gt,qp,pp,by rwa [mul_comm]⟩

/-- If the complete finite square-pair test through H finds no candidate,
only prime powers remain below (L H)² amongst *all* powerful inputs. -/
theorem only_prime_powers {n L H : ℕ} (big : 2≤n) (bound : n<(L*H)^2)
    (cut : (L*H)^2≤L^5) (full : Powerful n)
    (large : ∀ p : ℕ, p.Prime → p∣n → L≤p)
    (pairs : ∀ p q : ℕ, L≤p → p<q → q<H → p.Prime → q.Prime → n≠(p*q)^2) :
    IsPrimePow n := by
  rcases shape big (bound.trans_le cut) full large with one|⟨p,q,pl,lt,pp,qp,eq⟩
  · exact one
  have qh : q<H := by
    by_contra! ge
    have := Nat.pow_le_pow_left (Nat.mul_le_mul pl ge) 2
    omega
  exact False.elim (pairs p q pl lt qh pp qp eq)

#print axioms shape
#print axioms only_prime_powers
end OMA.PowerfulSupportMestrovic

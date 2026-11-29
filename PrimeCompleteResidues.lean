import PrimeCompleteWindows

namespace OMA.PrimeCompleteWindows

open Finset

/-- Every positive integer with prime factors at most B is a square modulo this
prime, whereas -1 is not. The same prime works for all multiplicities. -/
theorem separating_prime (B : ℕ) :
    ∃ ℓ > B, ℓ.Prime ∧ ¬ IsSquare (-1 : ZMod ℓ) ∧
      ∀ q ≤ B, q.Prime → IsSquare (q : ZMod ℓ) := by
  let M := 8 * B.factorial
  have Mpos : 0 < M := Nat.mul_pos (by decide) (Nat.factorial_pos B)
  obtain ⟨ℓ,hℓ,hp,cong⟩ := Nat.forall_exists_prime_gt_and_zmodEq (max B 8) (q:=M) (a:= -1)
    Mpos.ne' ⟨-1,0,by ring⟩
  have eight : (8:ℤ) ∣ M := by exact_mod_cast (dvd_mul_right 8 B.factorial)
  have h8 := Int.ModEq.of_dvd eight cong
  have h8' : ℓ % 8 = 7 := by
    change (ℓ:ℤ)%8 = (-1:ℤ)%8 at h8
    omega
  have h4 : ℓ % 4 = 3 := by omega
  have h2 : ℓ ≠ 2 := by omega
  let _ : Fact ℓ.Prime := ⟨hp⟩
  refine ⟨ℓ,lt_of_le_of_lt (le_max_left _ _) hℓ,hp,?_,?_⟩
  · simpa [ZMod.exists_sq_eq_neg_one_iff] using not_not_intro h4
  · intro q hq prime
    let _ : Fact q.Prime := ⟨prime⟩
    by_cases q2 : q = 2
    · subst q
      exact (ZMod.exists_sq_eq_two_iff h2).2 (Or.inr h8')
    have d : q ∣ M := dvd_trans (Nat.dvd_factorial prime.pos hq) (dvd_mul_left _ _)
    have reduce := Int.ModEq.of_dvd (show (q:ℤ) ∣ (M:ℤ) by exact_mod_cast d) cong
    have cast : (ℓ : ZMod q) = -1 := by simpa using (ZMod.intCast_eq_intCast_iff _ _ _).2 reduce
    obtain h1 | h3 : q % 4 = 1 ∨ q % 4 = 3 := by
      have := (Nat.Prime.mod_two_eq_one_iff_ne_two prime).2 q2
      omega
    · rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h1 h2,cast,
        ZMod.exists_sq_eq_neg_one_iff]
      omega
    · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 h3
            (show ℓ ≠ q by omega),cast,ZMod.exists_sq_eq_neg_one_iff]
      tauto

private theorem square_of_factors {ℓ : ℕ} {m : ℕ} (hm : 0 < m)
    (h : ∀ p, p.Prime → p ∣ m → IsSquare (p : ZMod ℓ)) : IsSquare (m : ZMod ℓ) := by
  have each : ∀ p ∈ m.primeFactorsList, IsSquare (p : ZMod ℓ) := fun p hp =>
    h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
  have prod := Nat.prod_primeFactorsList hm.ne'
  generalize m.primeFactorsList = L at each prod
  rw [← prod]
  clear prod h hm
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.prod_cons,Nat.cast_mul]
    exact (each a (by simp)).mul (ih (fun p hp => each p (by simp [hp])))

/-- A common square class for the start and every positive shift misses ℓ
throughout the window, because −1 is a quadratic nonresidue. -/
theorem square_start_cap {ℓ m k : ℕ} (prime : ℓ.Prime) (hk : k ≤ ℓ)
    (neg : ¬IsSquare (-1 : ZMod ℓ)) (nonzero : ¬ℓ ∣ m) (sm : IsSquare (m : ZMod ℓ))
    (small : ∀ j, 0 < j → j < k → IsSquare (j : ZMod ℓ))
    (pc : PC (∏ j ∈ range k, (m+j))) :
    ∀ p, p.Prime → p ∣ ∏ j ∈ range k, (m+j) → p < ℓ := by
  let _ : Fact ℓ.Prime := ⟨prime⟩
  have absent : ¬ℓ ∣ ∏ j ∈ range k, (m+j) := by
    intro divides
    obtain ⟨j,hj,hd⟩ := ((Nat.prime_iff.mp prime).dvd_finsetProd_iff (fun j => m+j)).mp divides
    have jk := mem_range.mp hj
    by_cases j0 : j=0
    · subst j
      exact nonzero (by simpa using hd)
    have jpos : 0 < j := by omega
    have sj := small j jpos jk
    have jnz : (j : ZMod ℓ) ≠ 0 := by
      intro eq
      have bad := Nat.le_of_dvd jpos ((ZMod.natCast_eq_zero_iff _ _).1 eq)
      omega
    have zero : (m:ZMod ℓ) + j = 0 := by
      rw [← Nat.cast_add,ZMod.natCast_eq_zero_iff]
      exact hd
    have eq : (m : ZMod ℓ) / j = -1 := (div_eq_iff jnz).2 (by linear_combination zero)
    exact neg (eq ▸ sm.div sj)
  intro p hp divides
  obtain lt | eq | gt := lt_trichotomy p ℓ
  · exact lt
  · exact (absent (eq ▸ divides)).elim
  · exact (absent (pc p ℓ hp prime gt divides)).elim

/-- If the start is B-smooth, prime completeness forces all k consecutive entries
to have a common fixed bound on their prime factors, independent of the start. -/
theorem smooth_start_window (B k : ℕ) :
    ∃ ℓ, ℓ.Prime ∧ ∀ m > 0, (∀ p, p.Prime → p ∣ m → p ≤ B) →
      PC (∏ j ∈ range k, (m+j)) →
      ∀ p, p.Prime → p ∣ ∏ j ∈ range k, (m+j) → p < ℓ := by
  obtain ⟨ℓ,hℓ,prime,neg,squares⟩ := separating_prime (max B k)
  refine ⟨ℓ,prime,?_⟩
  intro m hm smooth
  apply square_start_cap prime (by omega) neg
  · intro hd
    have := smooth ℓ prime hd
    omega
  · exact square_of_factors hm fun p hp hd => squares p ((smooth p hp hd).trans (le_max_left _ _)) hp
  · intro j pos jk
    exact square_of_factors pos fun p hp pd => squares p ((Nat.le_of_dvd pos pd).trans (by omega)) hp

end OMA.PrimeCompleteWindows

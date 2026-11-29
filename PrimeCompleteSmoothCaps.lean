import PrimeCompleteResidues

namespace OMA.PrimeCompleteWindows

open Finset

private theorem one_of_smooth {m B L : ℕ} (hm : 0 < m)
    (smooth : ∀ p, p.Prime → p ∣ m → p ≤ B)
    (small : ∀ p ≤ B, p.Prime → jacobiSym p L = 1) : jacobiSym m L = 1 := by
  have each : ∀ p ∈ m.primeFactorsList, jacobiSym p L = 1 := fun p h =>
    small p (smooth p (Nat.prime_of_mem_primeFactorsList h) (Nat.dvd_of_mem_primeFactorsList h))
      (Nat.prime_of_mem_primeFactorsList h)
  have prod := Nat.prod_primeFactorsList hm.ne'
  generalize m.primeFactorsList = A at each prod
  rw [← prod]
  clear prod smooth hm
  induction A with
  | nil => simp [jacobiSym.one_left]
  | cons a A ih =>
    simp only [List.prod_cons,Nat.cast_mul,jacobiSym.mul_left]
    rw [each a (by simp),ih (fun p hp => each p (by simp [hp])),one_mul]

private def Bad (w : ℤ) := w = 0 ∨ w = -1

private theorem local_bad {ℓ k m : ℕ} (prime : ℓ.Prime)
    (localTable : ∀ j : ℕ, j < k → Bad (jacobiSym (-(j:ℤ)) ℓ))
    (divides : ℓ ∣ ∏ j ∈ range k, (m+j)) : Bad (jacobiSym (m:ℤ) ℓ) := by
  obtain ⟨j,hj,div⟩ := ((Nat.prime_iff.mp prime).dvd_finsetProd_iff (fun j => m+j)).mp divides
  have d : (ℓ:ℤ) ∣ (m:ℤ)+j := by exact_mod_cast div
  have modEq : (m:ℤ) ≡ -(j:ℤ) [ZMOD ℓ] := by
    rw [Int.modEq_iff_dvd,show -(j:ℤ)-m = -(m+j) by ring]
    exact dvd_neg.mpr d
  rw [jacobiSym.mod_left' modEq]
  exact localTable j (mem_range.mp hj)

/-- A product of three zero or negative Jacobi symbols cannot equal +1.
Thus a start on which their product is +1 misses at least one of these primes. -/
private theorem triple_probe {m k a b c p : ℕ}
    [NeZero a] [NeZero b] [NeZero c] [NeZero (a*b)]
    (pa : a.Prime) (pb : b.Prime) (pc' : c.Prime)
    (ta : ∀ j : ℕ, j < k → Bad (jacobiSym (-(j:ℤ)) a))
    (tb : ∀ j : ℕ, j < k → Bad (jacobiSym (-(j:ℤ)) b))
    (tc : ∀ j : ℕ, j < k → Bad (jacobiSym (-(j:ℤ)) c))
    (one : jacobiSym m (a*b*c) = 1) (pc : PC (∏ j ∈ range k, (m+j)))
    (hp : p.Prime) (hd : p ∣ ∏ j ∈ range k, (m+j)) : p ≤ max (max a b) c := by
  by_contra! gt
  have x := local_bad pa ta (pc p a hp pa (by omega) hd)
  have y := local_bad pb tb (pc p b hp pb (by omega) hd)
  have z := local_bad pc' tc (pc p c hp pc' (by omega) hd)
  rw [jacobiSym.mul_right,jacobiSym.mul_right] at one
  rcases x with x|x <;> rcases y with y|y <;> rcases z with z|z <;> norm_num [x,y,z] at one

theorem three_character_cap {m p : ℕ} (one : jacobiSym m (31*71*79) = 1)
    (pc : PC (m*(m+1)*(m+2))) (hp : p.Prime) (hd : p ∣ m*(m+1)*(m+2)) : p ≤ 79 := by
  apply triple_probe (k:=3) (a:=31) (b:=71) (c:=79) (m:=m) (by decide) (by decide) (by decide)
  · intro j hj; interval_cases j <;> norm_num [Bad]
  · intro j hj; interval_cases j <;> norm_num [Bad]
  · intro j hj; interval_cases j <;> norm_num [Bad]
  · exact one
  · simpa [Finset.prod_range_succ] using pc
  · exact hp
  · simpa [Finset.prod_range_succ] using hd

theorem four_character_cap {m p : ℕ} (one : jacobiSym m (23*47*71) = 1)
    (pc : PC (m*(m+1)*(m+2)*(m+3))) (hp : p.Prime) (hd : p ∣ m*(m+1)*(m+2)*(m+3)) : p ≤ 71 := by
  apply triple_probe (k:=4) (a:=23) (b:=47) (c:=71) (m:=m) (by decide) (by decide) (by decide)
  · intro j hj; interval_cases j <;> norm_num [Bad]
  · intro j hj; interval_cases j <;> norm_num [Bad]
  · intro j hj; interval_cases j <;> norm_num [Bad]
  · exact one
  · simpa [Finset.prod_range_succ] using pc
  · exact hp
  · simpa [Finset.prod_range_succ] using hd

theorem three_smooth_cap {m p : ℕ} (hm : 0 < m) (smooth : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ 13)
    (pc : PC (m*(m+1)*(m+2))) (hp : p.Prime) (hd : p ∣ m*(m+1)*(m+2)) : p ≤ 79 := by
  apply three_character_cap _ pc hp hd
  apply one_of_smooth hm smooth
  intro q hq pq
  interval_cases q <;> norm_num at *

theorem four_smooth_cap {m p : ℕ} (hm : 0 < m) (smooth : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ 7)
    (pc : PC (m*(m+1)*(m+2)*(m+3))) (hp : p.Prime) (hd : p ∣ m*(m+1)*(m+2)*(m+3)) : p ≤ 71 := by
  apply four_character_cap _ pc hp hd
  apply one_of_smooth hm smooth
  intro q hq pq
  interval_cases q <;> norm_num at *

/-- Once a prime-complete product leaves the 97-smooth list, every prime
through 101 divides it. The supplied computational certificate finds the
first positive starts obeying this necessary condition. -/
theorem cover_through_101 {N : ℕ} (pc : PC N)
    (outside : ¬ ∀ p : ℕ, p.Prime → p ∣ N → p ≤ 97) :
    ∀ q : ℕ, q.Prime → q ≤ 101 → q ∣ N := by
  push Not at outside
  obtain ⟨p,hp,hd,large⟩ := outside
  have bound : 101 ≤ p := by
    by_contra! small
    interval_cases p <;> norm_num at hp
  intro q hq hbound
  obtain lt | eq := lt_or_eq_of_le (hbound.trans bound)
  · exact pc p q hp hq lt hd
  · exact eq ▸ hd

theorem first_triple_cover_not_complete :
    let m : ℕ := 78239926422758111576984419
    ¬ PC (m*(m+1)*(m+2)) := by
  intro m h
  have bad := h 1777 103 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [m,Nat.dvd_iff_mod_eq_zero])
  norm_num [m,Nat.dvd_iff_mod_eq_zero] at bad

theorem first_quad_cover_not_complete :
    let m : ℕ := 96734437194837272674269
    ¬ PC (m*(m+1)*(m+2)*(m+3)) := by
  intro m h
  have bad := h 379 103 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [m,Nat.dvd_iff_mod_eq_zero])
  norm_num [m,Nat.dvd_iff_mod_eq_zero] at bad

end OMA.PrimeCompleteWindows

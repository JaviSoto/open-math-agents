import PrimeCompleteFifthAnchors

namespace OMA.PrimeCompleteWindows.AlignedPowers

open Finset

/-- Of the offsets 1, 2, and 3, at most one times a fifth power can equal z. -/
theorem offset_unique {z i j x y : ℕ} (hz : 0 < z)
    (hi : i ∈ Icc 1 3) (hj : j ∈ Icc 1 3)
    (left : z = i*x^5) (right : z = j*y^5) : i = j := by
  have ip := (mem_Icc.mp hi).1
  have jp := (mem_Icc.mp hj).1
  have hx : x ≠ 0 := by rintro rfl; simp at left; omega
  have hy : y ≠ 0 := by rintro rfl; simp at right; omega
  have val (p : ℕ) : i.factorization p % 5 = j.factorization p % 5 := by
    have eq := congrArg (fun a : ℕ => a.factorization p) (left.symm.trans right)
    simp only [Nat.factorization_mul (by omega : i ≠ 0) (pow_ne_zero 5 hx),
      Nat.factorization_mul (by omega : j ≠ 0) (pow_ne_zero 5 hy),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at eq
    omega
  have table : ∀ a b : Fin 4, 0 < a.val → 0 < b.val →
      a.val.factorization 2 % 5 = b.val.factorization 2 % 5 →
      a.val.factorization 3 % 5 = b.val.factorization 3 % 5 → a.val = b.val := by
    decide +kernel
  exact table ⟨i,by have := (mem_Icc.mp hi).2; omega⟩
    ⟨j,by have := (mem_Icc.mp hj).2; omega⟩ ip jp (val 2) (val 3)

private theorem product_power {v : ℕ} (L : Finset ℕ)
    (prime : ∀ p ∈ L, Nat.Prime p)
    (powers : ∀ p ∈ L, ∃ w : ℕ, v = w^p) :
    ∃ w : ℕ, v = w^(∏ p ∈ L, p) := by
  induction L using Finset.induction_on with
  | empty => exact ⟨v,by simp⟩
  | @insert p S hp ih =>
    obtain ⟨a,ha⟩ := powers p (mem_insert_self ..)
    obtain ⟨b,hb⟩ := ih (fun q h => prime q (mem_insert_of_mem h))
      (fun q h => powers q (mem_insert_of_mem h))
    have cop : p.Coprime (∏ q ∈ S, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes (prime p (mem_insert_self ..))
        (prime q (mem_insert_of_mem hq))).mpr (by rintro rfl; exact hp hq)
    obtain ⟨c,hc,_⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow cop (ha.symm.trans hb)
    exact ⟨c,by rw [ha,hc,← pow_mul,prod_insert hp,Nat.mul_comm]⟩

/-- The common factor five locks every probe prime to the same true offset.
The varying prime exponents then multiply instead of costing separate offsets. -/
theorem aligned {z j y : ℕ} (hz : 0 < z) (hj : j ∈ Icc 1 3) (seed : z = j*y^5)
    (L : Finset ℕ) (prime : ∀ p ∈ L, Nat.Prime p)
    (probes : ∀ p ∈ L, ∃ i ∈ Icc 1 3, ∃ w : ℕ, z = i*w^(5*p)) :
    ∃ b : ℕ, z = j*b^(5*(∏ p ∈ L, p)) := by
  have jp := (mem_Icc.mp hj).1
  obtain ⟨b,hb⟩ := product_power L prime (v := y) (by
    intro p hp
    obtain ⟨i,hi,w,hw⟩ := probes p hp
    rw [Nat.mul_comm 5 p,pow_mul] at hw
    obtain rfl := offset_unique hz hi hj hw seed
    refine ⟨w,Nat.pow_left_injective (by decide : 5 ≠ 0) ?_⟩
    exact Nat.eq_of_mul_eq_mul_left jp (seed.symm.trans hw))
  exact ⟨b,by rw [seed,hb,← pow_mul,Nat.mul_comm _ 5]⟩

/-- Every retained prime in the fixed fifth-power test divides the same small
integer: its nonzero residue y has tenth power one. -/
theorem tenth {q M : ℕ} [Fact q.Prime] (cop : M.Coprime (q-1))
    {y : ZMod q} (unit : y ≠ 0)
    (hit : y^(5*M) = 1 ∨ y^(5*M) = -1) : y^10 = 1 := by
  have power : (y^10)^M = 1 := by
    rw [←pow_mul,show 10*M=5*M*2 by omega,pow_mul]
    rcases hit with h | h <;> simp [h]
  have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one power)
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (pow_ne_zero 10 unit)))
  rw [cop.gcd_eq_one] at d
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one d)

/-- An entry on a fixed geometric progression can meet an H-power offset
only if H divides every valuation minor of its prefactor and ratio. -/
theorem valuation_minor {A b j y n H : ℕ} (hA : A ≠ 0) (hb : b ≠ 0)
    (hj : j ≠ 0) (hy : y ≠ 0) (hit : A*b^n = j*y^H) (p q : ℕ) :
    (H : ℤ) ∣ ((A.factorization p : ℤ)-j.factorization p)*b.factorization q -
      ((A.factorization q : ℤ)-j.factorization q)*b.factorization p := by
  have val (s : ℕ) : (A.factorization s : ℤ)-j.factorization s =
      H*(y.factorization s : ℤ)-n*(b.factorization s : ℤ) := by
    have h := congrArg (fun a : ℕ => a.factorization s) hit
    simp only [Nat.factorization_mul hA (pow_ne_zero n hb),
      Nat.factorization_mul hj (pow_ne_zero H hy),Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h
    have hi : (A.factorization s : ℤ)+n*(b.factorization s : ℤ) =
        j.factorization s+H*(y.factorization s : ℤ) := by exact_mod_cast h
    linarith
  refine ⟨(y.factorization p : ℤ)*b.factorization q -
    (y.factorization q : ℤ)*b.factorization p,?_⟩
  rw [val p,val q]
  ring

end OMA.PrimeCompleteWindows.AlignedPowers

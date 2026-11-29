import BacherLocalHeight

/-! Exact preservation at a Bacher seed under a multiplier that is one
modulo each old prime predecessor. No theorem about prime distribution
is assumed in the arithmetic result. -/
namespace OMA.BacherPrimeCofactors
open Nat OMA.BacherExactOriginal
open private OMA.BacherExactOriginal.raw_value from BacherExactOriginal
open private OMA.BacherLocalHeight.transport from BacherLocalHeight

private theorem divisor (d : ℕ) : value d ∣ d := by
  rw [OMA.BacherExactOriginal.raw_value]
  exact Nat.gcd_dvd_left .. 

/-- The portion of the enlarged quotient supported with multiplicity by
the original seed t is preserved exactly. -/
theorem old {t u : ℕ} (ot : Odd t) (ou : Odd u)
    (fixes : ∀ p, p.Prime → p∣t → u≡1 [MOD p-1]) :
    t.gcd (value (t*u)) = value t := by
  have cong {p : ℕ} (pp : p.Prime) (pt : p∣t) : t*u ≡ t [MOD p-1] := by
    simpa only [mul_one] using (fixes p pp pt).mul_left t
  apply Nat.dvd_antisymm
  · apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
    intro p a pp h
    obtain ⟨dt,hx⟩ := Nat.dvd_gcd_iff.mp h
    rcases a with _|a
    · simp
    exact OMA.BacherLocalHeight.transport pp (by omega) (ot.mul ou) ot
      (dt.trans (dvd_mul_right ..)) dt (cong pp ((dvd_pow_self p (by omega)).trans dt)) hx
  · apply Nat.dvd_gcd (divisor t)
    apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
    intro p a pp h
    have dt := h.trans (divisor t)
    rcases a with _|a
    · simp
    exact OMA.BacherLocalHeight.transport pp (by omega) ot (ot.mul ou)
      dt (dt.trans (dvd_mul_right ..)) (cong pp ((dvd_pow_self p (by omega)).trans dt)).symm h

/-- On an old-prime-preserving multiplier coprime to t, the seed value is
unchanged exactly when the multiplier is coprime to the enlarged quotient. -/
theorem preserve {t u : ℕ} (ot : Odd t) (ou : Odd u) (cp : u.Coprime t)
    (fixes : ∀ p, p.Prime → p∣t → u≡1 [MOD p-1]) :
    value (t*u)=value t ↔ u.Coprime (value (t*u)) := by
  constructor
  · intro eqv
    rw [eqv]
    exact cp.of_dvd_right (divisor t)
  · intro un
    have dvd : value (t*u)∣t := un.symm.dvd_of_dvd_mul_right (divisor (t*u))
    rw [←old ot ou fixes]
    exact (Nat.gcd_eq_right dvd).symm

/-- The two rational-prime exclusions used in the semiprime family. -/
theorem semiprime {t p q : ℕ} (ot : Odd t) (pp : p.Prime) (pq : q.Prime)
    (op : Odd p) (oq : Odd q) (cp : (p*q).Coprime t)
    (fixes : ∀ s, s.Prime → s∣t → p*q≡1 [MOD s-1]) :
    value (t*(p*q))=value t ↔ ¬p∣value (t*(p*q)) ∧ ¬q∣value (t*(p*q)) := by
  rw [preserve ot (op.mul oq) cp fixes, Nat.coprime_mul_iff_left,
    pp.coprime_iff_not_dvd, pq.coprime_iff_not_dvd]

#print axioms semiprime
end OMA.BacherPrimeCofactors

import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Factorization.Basic

/-! A finite exact-range test for gcd(d,F(d)), at odd arguments d.
For Bernoulli numerators the two local inputs concern small prime powers
dividing d, and exclusion of a sufficiently large prime s at d=t*s. -/
namespace OMA.BacherExactRange
open Nat

def clipped (F : ℕ → ℕ) (L d : ℕ) : ℕ := (d.gcd L).gcd (F d)

theorem clipped_period (F : ℕ → ℕ) {L : ℕ}
    (localTest : ∀ {p a x y : ℕ}, p.Prime → 0<a → Odd x → Odd y →
      p^a ∣ x → p^a ∣ y → p^a ∣ L → x ≡ y [MOD L] →
      p^a ∣ F x → p^a ∣ F y)
    {d e : ℕ} (od : Odd d) (oe : Odd e) (h : d ≡ e [MOD L]) :
    clipped F L d = clipped F L e := by
  have step {x y : ℕ} (ox : Odd x) (oy : Odd y) (xy : x ≡ y [MOD L]) :
      clipped F L x ∣ clipped F L y := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
    intro p a pp dv
    rcases a with _|a
    · simp
    obtain ⟨⟨px,pl⟩,pa⟩ := (Nat.dvd_gcd_iff.mp dv).imp_left Nat.dvd_gcd_iff.mp
    have py : p^(a+1) ∣ y := Nat.modEq_zero_iff_dvd.mp
      ((xy.of_dvd pl).symm.trans (Nat.modEq_zero_iff_dvd.mpr px))
    exact Nat.dvd_gcd (Nat.dvd_gcd py pl) (localTest pp (by omega) ox oy px py pl xy pa)
  exact Nat.dvd_antisymm (step od oe h) (step oe od h.symm)

/-- Replace the part of a residue not shared with the modulus by one new
prime. Every sufficiently large prime in this single reduced class works. -/
theorem prime_ray (F : ℕ → ℕ) {L r : ℕ} (odd : Odd r)
    (period : ∀ {x y : ℕ}, Odd x → Odd y → x ≡ y [MOD L] →
      clipped F L x = clipped F L y)
    (exclude : ∀ t : ℕ, Odd t → ∃ B : ℕ, ∀ s : ℕ, s.Prime → B<s → ¬s∣F (t*s)) :
    let t := r.gcd L
    ∃ B : ℕ, ∀ s : ℕ, s.Prime → B<s → s ≡ r/t [MOD L/t] →
      Odd (t*s) ∧ t*s ≡ r [MOD L] ∧ (t*s).gcd (F (t*s)) = clipped F L r := by
  dsimp only
  let t := r.gcd L
  have tr : t ∣ r := Nat.gcd_dvd_left .. 
  have tl : t ∣ L := Nat.gcd_dvd_right ..
  have ot : Odd t := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr odd).of_dvd_right tr)
  obtain ⟨B,hB⟩ := exclude t ot
  refine ⟨max B 2,?_⟩
  intro s ps hs hsmod
  have lift : t*s ≡ r [MOD L] := by
    have z := hsmod.mul_left' t
    change t*s ≡ t*(r/t) [MOD t*(L/t)] at z
    simpa only [Nat.mul_div_cancel' tr,Nat.mul_div_cancel' tl] using z
  have os := ot.mul (ps.odd_of_ne_two (by omega))
  refine ⟨os,lift,?_⟩
  have g : (t*s).gcd L = t := lift.gcd_eq
  have ns := ps.coprime_iff_not_dvd.mpr (hB s ps (by omega))
  calc
    (t*s).gcd (F (t*s)) = t.gcd (F (t*s)) := Nat.Coprime.gcd_mul_right_cancel _ ns
    _ = clipped F L (t*s) := by simp only [clipped,g]
    _ = clipped F L r := period os odd lift

theorem finite_test (F : ℕ → ℕ) {m L : ℕ} (hL : 0<L) (evenL : 2∣L) (mL : m∣L)
    (period : ∀ {x y : ℕ}, Odd x → Odd y → x ≡ y [MOD L] →
      clipped F L x = clipped F L y)
    (exclude : ∀ t : ℕ, Odd t → ∃ B : ℕ, ∀ s : ℕ, s.Prime → B<s → ¬s∣F (t*s)) :
    (∃ d : ℕ, Odd d ∧ d.gcd (F d) = m) ↔
      ∃ r < L, Odd r ∧ clipped F L r = m := by
  constructor
  · rintro ⟨d,od,hit⟩
    have eqn := Nat.mod_modEq d L
    have md : (d%L)%2 = d%2 := eqn.of_dvd evenL
    have or : Odd (d%L) := Nat.odd_iff.mpr (md.trans (Nat.odd_iff.mp od))
    refine ⟨d%L,Nat.mod_lt _ hL,or,(period or od eqn).trans ?_⟩
    unfold clipped
    rw [Nat.gcd_right_comm,hit,Nat.gcd_eq_left mL]
  · rintro ⟨r,_,od,hit⟩
    let t := r.gcd L
    have tpos : 0<t := Nat.gcd_pos_of_pos_right _ hL
    obtain ⟨B,hB⟩ := prime_ray F od period exclude
    have lp : 0<L/t := Nat.div_pos (Nat.le_of_dvd hL (Nat.gcd_dvd_right ..)) tpos
    have cp : (r/t).Coprime (L/t) := Nat.coprime_div_gcd_div_gcd tpos
    obtain ⟨s,bs,ps,eqn⟩ := Nat.forall_exists_prime_gt_and_modEq B lp.ne' cp
    obtain ⟨os,_,value⟩ := hB s ps bs eqn
    exact ⟨t*s,os,value.trans hit⟩

#print axioms finite_test
end OMA.BacherExactRange

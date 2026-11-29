import BacherExactOriginal

/-! The first input on each Bacher prime-power branch. Arguments to
`value` are N-1, with N the original even Bernoulli index. -/
namespace OMA.BacherLocalHeight
open Nat Finset OMA.BacherExactOriginal
open private OMA.BacherExactOriginal.raw_value from BacherExactOriginal
open private OMA.QuarticIff284760.not_regular_den from QuarticIff284760

private theorem transport {p a x y : ℕ} (pp : p.Prime) (ha : 0 < a)
    (ox : Odd x) (oy : Odd y) (px : p^a ∣ x) (py : p^a ∣ y)
    (branch : x ≡ y [MOD p-1]) (hit : p^a ∣ value x) : p^a ∣ value y := by
  let : Fact p.Prime := ⟨pp⟩
  rw [OMA.BacherExactOriginal.raw_value, Nat.dvd_gcd_iff] at hit ⊢
  have pd := dvd_pow_self p ha.ne'
  have oddp := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr ox).of_dvd_right (pd.trans px))
  have large := pp.odd_iff.mp oddp
  have evx : Even (x+1) := by obtain ⟨i,hi⟩ := ox; exact ⟨i+1,by omega⟩
  have evy : Even (y+1) := by obtain ⟨i,hi⟩ := oy; exact ⟨i+1,by omega⟩
  have nd : ¬p-1 ∣ y+1 := by
    have nx := OMA.QuarticIff284760.not_regular_den (by omega : 0<x+1) evx (pd.trans hit.2)
    intro h
    exact nx (Nat.modEq_zero_iff_dvd.mp ((branch.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr h)))
  have cp : p.Coprime (p-1) := (Nat.coprime_self_sub_right pp.one_le).mpr (by simp)
  have sm := pow_dvd_pow p (by omega : a-1≤a)
  have cong : x ≡ y [MOD (p^a).totient] := by
    rw [Nat.totient_prime_pow pp ha, ←Nat.modEq_and_modEq_iff_modEq_mul (cp.pow_left _)]
    exact ⟨(Nat.modEq_zero_iff_dvd.mpr (sm.trans px)).trans (Nat.modEq_zero_iff_dvd.mpr (sm.trans py)).symm, branch⟩
  have bound := Nat.lt_two_pow_self (n:=a) |>.trans_le (Nat.pow_le_pow_left pp.two_le a)
  have hx := Nat.le_of_dvd ox.pos px
  have hy := Nat.le_of_dvd oy.pos py
  have xp := Nat.le_of_dvd ox.pos (pd.trans px)
  have yp := Nat.le_of_dvd oy.pos (pd.trans py)
  have nondiv {v : ℕ} (dv : p∣v) (c : ℕ) (hc : 0<c) (lt : c<p) : ¬p∣v+c :=
    fun h => (not_le.mpr lt) (Nat.le_of_dvd hc ((Nat.dvd_add_right dv).mp h))
  refine ⟨py, OMA.PrimePowerMestrovic.transfer pp large ha (by omega) (by omega) (by omega)
    (by omega) evx evy (nondiv (pd.trans px) 1 (by decide) (by omega))
    (nondiv (pd.trans px) 2 (by decide) (by omega))
    (nondiv (pd.trans py) 2 (by decide) (by omega)) nd (cong.add_right 1) hit.2⟩

/-- On a fixed diagonal branch the cofactor of p^a may be reduced modulo
p-1. Thus the least positive cofactor in each admissible residue already
detects every occurrence of this prime power on that branch. -/
theorem first {p a u : ℕ} (pp : p.Prime) (op : Odd p) (ha : 0<a) (ou : Odd u) :
    p^a ∣ value (p^a*u) ↔ p^a ∣ value (p^a*(u%(p-1))) := by
  have even : 2 ∣ p-1 := by obtain ⟨v,hv⟩ := op; exact ⟨v,by omega⟩
  have oddRem : Odd (u%(p-1)) := by
    rw [Nat.odd_iff, Nat.mod_mod_of_dvd u even]
    exact Nat.odd_iff.mp ou
  have eqv := (Nat.mod_modEq u (p-1)).symm.mul_left (p^a)
  exact ⟨transport pp ha (op.pow.mul ou) (op.pow.mul oddRem) (dvd_mul_right ..)
    (dvd_mul_right ..) eqv, transport pp ha (op.pow.mul oddRem) (op.pow.mul ou)
    (dvd_mul_right ..) (dvd_mul_right ..) eqv.symm⟩

#print axioms first
end OMA.BacherLocalHeight

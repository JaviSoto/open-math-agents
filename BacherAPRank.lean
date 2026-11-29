import BacherAPWords
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.FieldTheory.Finite.Basic

/-! A common translation on any finite tuple lowers all overlarge local
valuations without increasing another coordinate. Prime-rank bounds and
the boundary primality test are independent of the analytic counting. -/
namespace OMA.BacherAPRank
open Nat Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

private theorem add_at_unequal {p a z : ℕ} (pp : p.Prime) (ha : 0<a) (hz : 0<z)
    (ne : a.factorization p ≠ z.factorization p) :
    (a+z).factorization p = min (a.factorization p) (z.factorization p) := by
  let : Fact p.Prime := ⟨pp⟩
  simp only [Nat.factorization_def _ pp] at ne ⊢
  have vals : padicValRat p (a:ℚ) ≠ padicValRat p (z:ℚ) := by simpa using ne
  have eqn := padicValRat.add_eq_min (p:=p) (q:=(a:ℚ)) (r:=(z:ℚ))
    (by positivity) (by positivity) (by positivity) vals
  rw [←Nat.cast_add,padicValRat.of_nat,padicValRat.of_nat,padicValRat.of_nat] at eqn
  exact_mod_cast eqn

/-- A single positive multiple of L, added to every input, realizes all
local caps at once. The missing valuation level is chosen separately at
each prime, using only the k+1 levels beginning at v_p(L). -/
theorem common_shift {k L : ℕ} (hL : 0<L) (d : Fin k → ℕ) (pos : ∀ i,0<d i) :
    ∃ z > 0, L ∣ z ∧ ∀ p ∈ L.primeFactors, ∃ A : ℕ,
      L.factorization p ≤ A ∧ A ≤ L.factorization p + k ∧
      ∀ i, (d i+z).factorization p = min ((d i).factorization p) A := by
  classical
  have absent (p : ℕ) : ∃ A ∈ Icc (L.factorization p) (L.factorization p+k),
      ∀ i, (d i).factorization p≠A := by
    let vals := univ.image (fun i : Fin k => (d i).factorization p)
    have bound : vals.card ≤ k := by simpa [vals] using
      (Finset.card_image_le (s:=univ) (f:=fun i : Fin k => (d i).factorization p))
    have size : vals.card < (Icc (L.factorization p) (L.factorization p+k)).card := by
      rw [Nat.card_Icc]; omega
    obtain ⟨A,ha,out⟩ := exists_mem_notMem_of_card_lt_card size
    exact ⟨A,ha,fun i h => out (mem_image.mpr ⟨i,mem_univ _,h⟩)⟩
  choose A inrange free using absent
  let z := ∏ p ∈ L.primeFactors, p^(A p)
  have pp {p : ℕ} (hp : p∈L.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have zp : 0<z := Finset.prod_pos fun p hp => pow_pos (pp hp).pos _
  have divides : L ∣ z := by
    nth_rw 1 [Nat.prod_primeFactors_pow_factorization hL.ne']
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow _ (mem_Icc.mp (inrange p)).1
  refine ⟨z,zp,divides,?_⟩
  intro p hp
  have atp : z.factorization p = A p := by
    rw [show z = ∏ q ∈ L.primeFactors, q^(A q) from rfl,
      Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (pp hq).ne_zero),
      Finset.sum_eq_single_of_mem p hp]
    · simp [(pp hp).factorization_pow]
    · intro q hq hqp
      simp [(pp hq).factorization_pow,hqp]
  refine ⟨A p,(mem_Icc.mp (inrange p)).1,(mem_Icc.mp (inrange p)).2,fun i => ?_⟩
  rw [←atp]
  exact add_at_unequal (pp hp) (pos i) zp (atp ▸ free p i)

/-- In the finite modulus T, all shifted entries have a free digit at
every prime, and their clipped cofactors divide the old cofactors. -/
theorem dominates {k L : ℕ} (hL : 0<L) (d : Fin k → ℕ) (pos : ∀i,0<d i) :
    let T := L^(k+2)
    ∃ z > 0, L ∣ z ∧ (∀ i, (d i+z).gcd T ∣ (d i).gcd T) ∧
      ∀ p ∈ L.primeFactors, ∀ i, (d i+z).factorization p < T.factorization p := by
  let T := L^(k+2)
  have tp : 0<T := pow_pos hL _
  obtain ⟨z,hz,dv,H⟩ := common_shift hL d pos
  refine ⟨z,hz,dv,?_,?_⟩
  · intro i
    apply (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_right _ tp).ne'
      (Nat.gcd_pos_of_pos_right _ tp).ne').mp
    rw [Nat.factorization_gcd (by positivity) tp.ne',Nat.factorization_gcd (pos i).ne' tp.ne']
    intro p
    change min ((d i+z).factorization p) (T.factorization p) ≤
      min ((d i).factorization p) (T.factorization p)
    by_cases hp : p∈L.primeFactors
    · obtain ⟨A,_,_,all⟩ := H p hp
      rw [all i]
      exact min_le_min_right _ (min_le_left _ _)
    · have out : T.factorization p=0 := by
        apply Finsupp.notMem_support_iff.mp
        change p∉(L^(k+2)).primeFactors
        rwa [Nat.primeFactors_pow L (by omega : k+2≠0)]
      simp [out]
  · intro p hp i
    obtain ⟨A,_,high,all⟩ := H p hp
    have q := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hL.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    rw [all i]
    change min ((d i).factorization p) A < (L^(k+2)).factorization p
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact (min_le_right _ _).trans_lt (by nlinarith)

/-- If the increment exceeds the modulus, one new prime factor is
unavoidable. Equality means its entire cofactor is a single prime. -/
theorem boundary {d T : ℕ} (hT : 0<T) (large : T<d) :
    let t := d.gcd T
    Ω t + 1 ≤ Ω d ∧ (Ω d=Ω t+1 ↔ (d/t).Prime) := by
  let t := d.gcd T
  let q := d/t
  have tp : 0<t := Nat.gcd_pos_of_pos_right _ hT
  have fact : t*q=d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have small : t<d := (Nat.le_of_dvd hT (Nat.gcd_dvd_right ..)).trans_lt large
  have many : 1<q := by
    by_contra! low
    have := Nat.mul_le_mul_left t low
    omega
  have split : Ω d=Ω t+Ω q := by
    conv_lhs => rw [←fact]
    exact cardFactors_mul tp.ne' (by omega)
  have h := cardFactors_pos_iff_one_lt.mpr many
  change Ω t+1 ≤ Ω d ∧ (Ω d=Ω t+1 ↔ q.Prime)
  rw [←cardFactors_eq_one_iff_prime]
  omega

/-- Every part of k! coprime to the common difference divides the product
of k successive terms. In particular the local cost at p is at least
v_p(k!) when p does not divide the difference. -/
theorem factorial_cost {m b k : ℕ} (hm : m ∣ k.factorial) (cop : b.Coprime m) (a : ℕ) :
    m ∣ ∏ j ∈ range k, (a+j*b) := by
  have mp := Nat.pos_of_dvd_of_pos hm (Nat.factorial_pos _)
  have ph := Nat.totient_pos.mpr mp
  let u := b^(m.totient-1)
  have inv : u*b ≡ 1 [MOD m] := by
    dsimp [u]
    rw [←pow_succ,show m.totient-1+1=m.totient by omega]
    exact Nat.ModEq.pow_totient cop
  have pre : (∏ j ∈ range k, (a*u+j)*b) ≡ ∏ j ∈ range k, (a+j*b) [MOD m] := by
    apply Nat.ModEq.prod
    intro j _
    simpa only [Nat.add_mul,Nat.mul_assoc,Nat.mul_one] using (inv.mul_left a).add_right (j*b)
  have divides : m ∣ ∏ j ∈ range k, (a*u+j)*b := by
    rw [Finset.prod_mul_distrib,← Nat.ascFactorial_eq_prod_range]
    exact (hm.trans (Nat.factorial_dvd_ascFactorial _ _)).trans (dvd_mul_right ..)
  exact (pre.dvd_iff (dvd_refl m)).mp divides

#print axioms common_shift
#print axioms dominates
#print axioms boundary
#print axioms factorial_cost
end OMA.BacherAPRank

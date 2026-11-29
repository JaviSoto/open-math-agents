import Mathlib

/-! A common denominator bound for ordinary and signed harmonic segments. -/

namespace OMA.HarmonicBlockDen
open Finset Nat

private theorem sum_den {ι : Type*} (I : Finset ι) (f : ι → ℚ) :
    (∑ i ∈ I, f i).den ∣ I.lcm (fun i => (f i).den) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x I hx ih =>
    rw [Finset.sum_insert hx, Finset.lcm_insert]
    exact (Rat.add_den_dvd_lcm _ _).trans
      (Nat.lcm_dvd (Nat.dvd_lcm_left ..) (ih.trans (Nat.dvd_lcm_right ..)))

/-- Any prime power in the individual denominators that fails to survive the sum
must occur in at least two different denominators. -/
theorem cancellation {ι : Type*} (I : Finset ι) (f : ι → ℚ) (L : ℕ) (hL : L ≠ 0)
    (common : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ p : ℕ, p.Prime → ∀ v : ℕ,
      p^v ∣ (f i).den → p^v ∣ (f j).den → p^v ∣ L) :
    I.lcm (fun i => (f i).den) ∣ Nat.lcm (∑ i ∈ I, f i).den L := by
  classical
  apply Finset.lcm_dvd
  intro i hi
  let T := I.erase i
  let total := ∑ j ∈ I, f j
  let rest := ∑ j ∈ T, f j
  have restore : total-rest=f i := by
    dsimp [total, rest, T]; rw [← Finset.add_sum_erase _ _ hi]; ring
  have fi : (f i).den ∣ Nat.lcm total.den rest.den := by
    rw [← restore]; exact Rat.sub_den_dvd_lcm _ _
  change (f i).den ∣ Nat.lcm total.den L
  rw [← Nat.factorization_prime_le_iff_dvd (Rat.den_nz _) (Nat.lcm_ne_zero (Rat.den_nz _) hL)]
  intro p hp
  let v := (f i).den.factorization p
  change v ≤ (Nat.lcm total.den L).factorization p
  rw [Nat.factorization_lcm (Rat.den_nz _) hL, Finsupp.sup_apply]
  by_cases good : v ≤ total.den.factorization p
  · exact good.trans (le_max_left ..)
  have vi := (Nat.factorization_prime_le_iff_dvd (Rat.den_nz _) (Nat.lcm_ne_zero (Rat.den_nz _) (Rat.den_nz _))).mpr fi p hp
  rw [Nat.factorization_lcm (Rat.den_nz _) (Rat.den_nz _), Finsupp.sup_apply] at vi
  have vr : v ≤ rest.den.factorization p := by dsimp [v] at *; omega
  have TL : T.lcm (fun j => (f j).den) ≠ 0 := by simp
  have edge := (Nat.factorization_prime_le_iff_dvd (Rat.den_nz _) TL).mpr (sum_den T f) p hp
  have cover : v ≤ (T.lcm (fun j => (f j).den)).factorization p := vr.trans edge
  rw [Finset.factorization_lcm (fun j _ => Rat.den_nz (f j))] at cover
  obtain ⟨j,hj,hjv⟩ := (Finset.le_sup_iff (show 0 < v by omega)).mp cover
  obtain ⟨hne,hjI⟩ := Finset.mem_erase.mp hj
  have hit := common i hi j hjI (Ne.symm hne) p hp v
    ((hp.pow_dvd_iff_le_factorization (Rat.den_nz _)).mpr le_rfl)
    ((hp.pow_dvd_iff_le_factorization (Rat.den_nz _)).mpr hjv)
  exact ((hp.pow_dvd_iff_le_factorization hL).mp hit).trans (le_max_right ..)

/-- In a block of length `h`, canceling a term can lose only a prime power
dividing a nonzero difference of two indices, hence at most `h-1`. -/
theorem interval (a h : ℕ) (f : ℕ → ℚ)
    (hf : ∀ i ∈ Finset.Ioc a (a+h), (f i).den=i) :
    let I := Finset.Ioc a (a+h)
    let D := (∑ i ∈ I, f i).den
    D ∣ I.lcm id ∧ I.lcm id ∣ Nat.lcm D (Nat.lcmUpto (h-1)) := by
  let I := Finset.Ioc a (a+h)
  have eq : I.lcm (fun i => (f i).den) = I.lcm id := Finset.lcm_congr rfl hf
  refine ⟨eq ▸ sum_den I f, ?_⟩
  rw [← eq]
  apply cancellation I f _ (Nat.lcmUpto_ne_zero _)
  intro i hi j hj hne p hp v hpi hpj
  rw [hf i hi] at hpi
  rw [hf j hj] at hpj
  obtain ⟨il,ir⟩ := Finset.mem_Ioc.mp hi
  obtain ⟨jl,jr⟩ := Finset.mem_Ioc.mp hj
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (Nat.dvd_sub hpj hpi).trans (Finset.dvd_lcm (f:=id)
      (show j-i ∈ Finset.Icc 1 (h-1) by simp only [Finset.mem_Icc]; omega))
  · exact (Nat.dvd_sub hpi hpj).trans (Finset.dvd_lcm (f:=id)
      (show i-j ∈ Finset.Icc 1 (h-1) by simp only [Finset.mem_Icc]; omega))

private theorem has_multiple (a h q : ℕ) (hq : 0 < q) :
    (∃ x ∈ Finset.Ioc a (a+h), q ∣ x) ↔ q ≤ h+a%q := by
  have rem := Nat.mod_add_div a q
  have small := Nat.mod_lt a hq
  constructor
  · rintro ⟨x,hx,t,rfl⟩
    have ix := Finset.mem_Ioc.mp hx
    have dt : a/q<t := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using ix.1)
    have mul := Nat.mul_le_mul_left q (Nat.succ_le_of_lt dt)
    rw [Nat.mul_succ] at mul
    omega
  · intro r
    refine ⟨q*(a/q+1), Finset.mem_Ioc.mpr ?_, dvd_mul_right ..⟩
    rw [Nat.mul_add, Nat.mul_one]; omega

private theorem lcm_positive (a h : ℕ) : (Finset.Ioc a (a+h)).lcm id ≠ 0 := by
  simp [Finset.lcm_eq_zero_iff]

/-- For a translated block, the binomial coefficient and the block LCM differ
by at most the LCM of the *length*. Every base-p carry hits a multiple in the
block. Conversely, every prime power larger than the block length meeting the
block produces a carry. -/
theorem choose_lcm (a h : ℕ) :
    let I := Finset.Ioc a (a+h)
    (a+h).choose h ∣ I.lcm id ∧ I.lcm id ∣ (a+h).choose h * Nat.lcmUpto h := by
  let I := Finset.Ioc a (a+h)
  let C := (a+h).choose h
  let M := I.lcm id
  have cn : C ≠ 0 := Nat.choose_ne_zero (by omega)
  have mn : M ≠ 0 := lcm_positive a h
  constructor
  · apply (Nat.factorization_prime_le_iff_dvd cn mn).mp
    intro p hp
    change ((a+h).choose h).factorization p ≤ M.factorization p
    rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    suffices ({i ∈ Finset.Ico 1 (p.log (a+h)+1) | p^i ≤ h%p^i+a%p^i}).card ≤
        (Finset.Icc 1 (M.factorization p)).card by simpa using this
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi,carry⟩ := Finset.mem_filter.mp hi
    obtain ⟨x,hx,hm⟩ := (has_multiple a h (p^i) (pow_pos hp.pos i)).mpr
      (carry.trans (Nat.add_le_add_right (Nat.mod_le ..) _))
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hi).1, (hp.pow_dvd_iff_le_factorization mn).mp
      (hm.trans (Finset.dvd_lcm (f:=id) hx))⟩
  · apply Finset.lcm_dvd
    intro x hx
    have xx := Finset.mem_Ioc.mp hx
    have xn : x≠0 := by omega
    apply (Nat.factorization_prime_le_iff_dvd xn (mul_ne_zero cn (Nat.lcmUpto_ne_zero _))).mp
    intro p hp
    have cap : x.factorization p ≤ p.log (a+h) :=
      Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd (by omega) (Nat.ordProj_dvd x p)).trans xx.2)
    change x.factorization p ≤ ((a+h).choose h * Nat.lcmUpto h).factorization p
    rw [Nat.factorization_mul cn (Nat.lcmUpto_ne_zero _), Finsupp.add_apply,
      Nat.factorization_lcmUpto _ hp, Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    have fraction : (Finset.Ioc (p.log h) (x.factorization p)).card ≤
        ({i ∈ Finset.Ico 1 (p.log (a+h)+1) | p^i ≤ h%p^i+a%p^i}).card := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hi
      have skip := Nat.lt_pow_of_log_lt hp.one_lt hl
      have dv := (hp.pow_dvd_iff_le_factorization xn).mpr hr
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩, ?_⟩
      rw [Nat.mod_eq_of_lt skip]
      exact (has_multiple a h (p^i) (pow_pos hp.pos i)).mp ⟨x,hx,dv⟩
    rw [Nat.card_Ioc] at fraction
    simpa [add_comm] using (Nat.sub_le_iff_le_add').mp fraction

/-- The signed harmonic denominator lies between the binomial coefficient
divided by the short LCM and the binomial coefficient times the short LCM. -/
theorem sandwich (a h : ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ Ioc a (a+h), (f i).den=i) :
    let D := (∑ i ∈ Ioc a (a+h), f i).den
    (a+h).choose h ≤ D * Nat.lcmUpto (h-1) ∧ D ≤ (a+h).choose h * Nat.lcmUpto h := by
  let D := (∑ i ∈ Ioc a (a+h), f i).den
  obtain ⟨dm, md⟩ := interval a h f hf
  obtain ⟨cm, mc⟩ := choose_lcm a h
  refine ⟨Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Nat.lcmUpto_pos _))
    (cm.trans (md.trans (Nat.lcm_dvd_mul ..))), ?_⟩
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.lcmUpto_pos _)) (dm.trans mc)

/-- Specialization to signs attached to the positive integer indices. -/
theorem signed (a h : ℕ) (positive : ℕ → Bool) :
    let D := (∑ i ∈ Ioc a (a+h), if positive i then (i : ℚ)⁻¹ else -(i : ℚ)⁻¹).den
    (a+h).choose h ≤ D * Nat.lcmUpto (h-1) ∧ D ≤ (a+h).choose h * Nat.lcmUpto h := by
  apply sandwich
  intro i hi
  have hp : 0 < i := (Nat.zero_le a).trans_lt (Finset.mem_Ioc.mp hi).1
  split <;> simp [Rat.inv_natCast_den_of_pos hp]

end OMA.HarmonicBlockDen

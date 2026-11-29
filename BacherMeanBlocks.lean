import BacherLocalHeight
import Mathlib.Data.Nat.Count

/-! Complete-period and partial-period counts of marked Bacher increments. -/
namespace OMA.BacherMeanBlocks
open Nat Finset OMA.BacherExactOriginal
open private OMA.BacherExactOriginal.raw_value from BacherExactOriginal
open private OMA.BacherLocalHeight.transport from BacherLocalHeight

abbrev marked (p d : ℕ) : Prop := d%2=1 ∧ p∣value d

def branches (p : ℕ) : Finset ℕ :=
  (range (p-1)).filter fun j => marked p (p*j)

private theorem period {p d e : ℕ} (pp : p.Prime) (op : Odd p)
    (cong : d ≡ e [MOD p*(p-1)]) : marked p d ↔ marked p e := by
  have even : 2∣p-1 := by obtain ⟨z,h⟩ := op; exact ⟨z,by omega⟩
  have step {x y : ℕ} (c : x≡y [MOD p*(p-1)]) (h : marked p x) : marked p y := by
    have par : x%2=y%2 := c.of_dvd (even.trans (dvd_mul_left ..))
    have ox := Nat.odd_iff.mpr h.1
    have oy := Nat.odd_iff.mpr (par.symm.trans h.1)
    have dv := h.2
    rw [OMA.BacherExactOriginal.raw_value] at dv
    have px : p∣x := dv.trans (Nat.gcd_dvd_left ..)
    have py : p∣y := (c.dvd_iff (dvd_mul_right ..)).mp px
    refine ⟨par.symm.trans h.1,?_⟩
    simpa only [pow_one] using OMA.BacherLocalHeight.transport (a:=1) pp (by decide) ox oy
      (by simpa using px) (by simpa using py) (c.of_dvd (dvd_mul_left ..)) (by simpa using h.2)
  exact ⟨step cong,step cong.symm⟩

theorem block {p : ℕ} (pp : p.Prime) :
    Nat.count (marked p) (p*(p-1)) = (branches p).card := by
  rw [Nat.count_eq_card_filter_range]
  have seteq : (range (p*(p-1))).filter (marked p) = (branches p).image (p*·) := by
    ext d
    constructor
    · intro hd
      obtain ⟨lo,h⟩ := mem_filter.mp hd
      have hit := h.2
      rw [OMA.BacherExactOriginal.raw_value] at hit
      obtain ⟨j,rfl⟩ := hit.trans (Nat.gcd_dvd_left ..)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr
        (Nat.lt_of_mul_lt_mul_left (mem_range.mp lo)),h⟩,rfl⟩
    · intro hd
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      obtain ⟨lo,h⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp lo) pp.pos),h⟩
  rw [seteq, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left pp.pos h)]

/-- At an arbitrary cutoff, floor(X/[p(p-1)]) whole periods occur, and
the remaining partial period contains at most one mark per branch. -/
theorem counting {p : ℕ} (pp : p.Prime) (op : Odd p) (X : ℕ) :
    let m := p*(p-1)
    let b := (branches p).card
    (X/m)*b ≤ Nat.count (marked p) X ∧ Nat.count (marked p) X ≤ (X/m)*b+b := by
  let m := p*(p-1)
  let b := (branches p).card
  have pos : 0 < m := Nat.mul_pos pp.pos (by have := pp.two_le; omega)
  have periodic (n j : ℕ) : marked p (n*m+j) ↔ marked p j := by
    apply period pp op
    change n*m+j ≡ j [MOD m]
    simp [Nat.mul_comm n m]
  have counts (n y : ℕ) : Nat.count (marked p) (n*m+y) =
      Nat.count (marked p) (n*m) + Nat.count (marked p) y := by
    rw [Nat.count_add]
    congr 1
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    ext i
    simp [periodic]
  have whole (n : ℕ) : Nat.count (marked p) (n*m) = n*b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,counts,ih,block pp,Nat.succ_mul]
  have division : X/m*m+X%m=X := Nat.div_add_mod' X m
  have eqn := counts (X/m) (X%m)
  rw [division,whole] at eqn
  have small := Nat.count_monotone (marked p) (Nat.mod_lt X pos).le
  rw [show Nat.count (marked p) m=b from block pp] at small
  change (X/m)*b ≤ _ ∧ _ ≤ (X/m)*b+b
  omega

#print axioms counting
end OMA.BacherMeanBlocks

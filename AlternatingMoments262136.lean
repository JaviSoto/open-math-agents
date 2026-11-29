import AlternatingProgression262136

/-! The signed first moment of the indices constrains collisions on a
coprime progression. Reduction modulo the square of the step is defined
for each rational with denominator a unit; no field assumption is used. -/
namespace OMA.AlternatingMoments262136

open Finset
open AlternatingProgression262136 (alt block)

private def Represents {n : ℕ} (q : ℚ) (x : ZMod n) : Prop :=
  ∃ a : ℤ, ∃ d : ℕ, 0 < d ∧ q = (a:ℚ)/d ∧ IsUnit (d:ZMod n) ∧ x*d = a

private theorem unique {n : ℕ} {q : ℚ} {x y : ZMod n}
    (hx : Represents q x) (hy : Represents q y) : x = y := by
  obtain ⟨a,d,dp,hq,du,xd⟩ := hx
  obtain ⟨b,e,ep,hq',eu,ye⟩ := hy
  have eq : a * (e:ℤ) = b * (d:ℤ) := by
    have eq := (div_eq_div_iff (by positivity : (d:ℚ) ≠ 0) (by positivity : (e:ℚ) ≠ 0)).mp
      (hq.symm.trans hq')
    exact_mod_cast eq
  have cross := congrArg (fun z : ℤ => (z:ZMod n)) eq
  push_cast at cross
  rw [← xd, ← ye] at cross
  apply (du.mul eu).mul_right_cancel
  simpa only [mul_assoc, mul_comm (e:ZMod n) (d:ZMod n)] using cross

private theorem rep_add {n : ℕ} {a b : ℚ} {x y : ZMod n}
    (hx : Represents a x) (hy : Represents b y) : Represents (a+b) (x+y) := by
  obtain ⟨z,d,dp,r,du,xd⟩ := hx
  obtain ⟨w,e,ep,s,eu,ye⟩ := hy
  refine ⟨z*e+w*d,d*e,Nat.mul_pos dp ep,?_,?_,?_⟩
  · rw [r,s]
    push_cast
    field_simp
  · exact_mod_cast du.mul eu
  · push_cast
    rw [← xd, ← ye]
    ring

private theorem rep_sum {n : ℕ} {α : Type*} {q : α → ℚ} {x : α → ZMod n}
    (s : Finset α) (h : ∀ i ∈ s, Represents (q i) (x i)) :
    Represents (∑ i ∈ s, q i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Represents] using (show Represents (0:ℚ) (0:ZMod n) from
      ⟨0,1,by decide,by simp,by simp,by simp⟩)
  | @insert i s ni ih =>
    rw [sum_insert ni,sum_insert ni]
    exact rep_add (h i (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

private theorem scaled_power {R : Type*} [CommRing R] (A B : R) (nil : B*B = 0)
    (m : ℕ) : (A-(m:R)*B)*(A+B)^m = A^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (A+B), Nat.cast_succ]
    calc
      (A-((m:R)+1)*B)*((A+B)^m*(A+B)) =
          (A-(m:R)*B)*(A+B)^m*A - ((m:R)+1)*(A+B)^m*(B*B) := by ring
      _ = A^(m+1+1) := by rw [nil, mul_zero, sub_zero, ih, pow_succ A (m+1)]

private theorem step_sq_zero (u : ℕ) : (u:ZMod (u^2)) * u = 0 := by
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_two]

private theorem scaled_block {u v m j h : ℕ} (vu : v < u) (cop : u.Coprime v)
    (jp : 0 < j) : Represents
    (((-(v:ℚ))^(m+1))*block u v m j h 0)
    (alt (fun i => -(v:ZMod (u^2)) - (m:ZMod (u^2))*(u:ZMod (u^2))*((j:ZMod (u^2))+(i:ZMod (u^2)))) h) := by
  rw [block, alt, mul_sum]
  apply rep_sum
  intro i _
  have sub : v ≤ u*(j+i) := vu.le.trans (Nat.le_mul_of_pos_right _ (by omega))
  have pos : 0 < u*(j+i)-v := Nat.sub_pos_of_lt (vu.trans_le (Nat.le_mul_of_pos_right _ (by omega)))
  let d := (u*(j+i)-v)^m
  let a := (-(v:ℤ))^(m+1)*(-1:ℤ)^i
  have castD : (d:ZMod (u^2)) = (-(v:ZMod (u^2)) + (u:ZMod (u^2))*(j+i))^m := by
    dsimp [d]
    push_cast [Nat.cast_sub sub]
    ring
  have av : IsUnit (-(v:ZMod (u^2))) :=
    ((ZMod.isUnit_iff_coprime v (u^2)).mpr (cop.symm.pow_right _)).neg
  have nil : ((u:ZMod (u^2))*(j+i))*((u:ZMod (u^2))*(j+i)) = 0 := by
    calc
      _ = ((u:ZMod (u^2))*u)*(j+i)^2 := by ring
      _ = 0 := by rw [step_sq_zero,zero_mul]
  refine ⟨a,d,pow_pos pos _,?_,?_,?_⟩
  · simp [a,d, mul_div_assoc]
  · rw [castD]
    have rightInv := scaled_power (-(v:ZMod (u^2))) ((u:ZMod (u^2))*(j+i)) nil m
    exact isUnit_of_mul_isUnit_right (rightInv ▸ av.pow (m+1))
  · simp only [castD, a, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_natCast,
      Int.cast_one]
    rw [show (m:ZMod (u^2))*u*(j+i) = (m:ZMod (u^2))*((u:ZMod (u^2))*(j+i)) by ring,
      mul_assoc, scaled_power _ _ nil, mul_comm]

def zeroth (h : ℕ) : ℤ := alt (fun _ => 1) h

def first (j h : ℕ) : ℤ := alt (fun i => (j:ℤ)+i) h

private theorem affine_form (u v m j h : ℕ) :
    alt (fun i => -(v:ZMod (u^2)) - (m:ZMod (u^2))*(u:ZMod (u^2)) *
      ((j:ZMod (u^2))+(i:ZMod (u^2)))) h =
    -(v:ZMod (u^2)) * (zeroth h : ZMod (u^2)) -
      (m:ZMod (u^2))*(u:ZMod (u^2)) * (first j h : ZMod (u^2)) := by
  simp only [zeroth, first, alt, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_add, Int.cast_natCast]
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by ring)

theorem first_congruence {u v m j s h k : ℕ} (vu : v<u) (cop : u.Coprime v)
    (jp : 0<j) (sp : 0<s) (weight : zeroth h = zeroth k)
    (eq : block u v m j h 0 = block u v m s k 0) :
    (u:ℤ) ∣ (m:ℤ)*(first j h-first s k) := by
  have hx := scaled_block (m:=m) (j:=j) (h:=h) vu cop jp
  have hy := scaled_block (m:=m) (j:=s) (h:=k) vu cop sp
  rw [eq] at hx
  have hit := unique hx hy
  rw [affine_form, affine_form, weight] at hit
  have same := sub_right_inj.mp hit
  have z : (((u:ℤ)*m*(first j h-first s k) : ℤ) : ZMod (u^2)) = 0 := by
    push_cast
    linear_combination same
  have div := (CharP.intCast_eq_zero_iff (ZMod (u^2)) (u^2) _).mp z
  push_cast [pow_two] at div
  rw [mul_assoc] at div
  exact (mul_dvd_mul_iff_left (by exact_mod_cast (by omega : u ≠ 0) : (u:ℤ) ≠ 0)).mp div

private theorem moments_even (j a : ℕ) : zeroth (2*a) = 0 ∧ first j (2*a) = -(a:ℤ) := by
  induction a with
  | zero => simp [zeroth,first,alt]
  | succ a ih =>
    have ev : Even (2*a) := ⟨a,by omega⟩
    have od : Odd (2*a+1) := ⟨a,rfl⟩
    change alt (fun _ => (1:ℤ)) (2*a) = 0 ∧
      alt (fun i => (j:ℤ)+i) (2*a) = -(a:ℤ) at ih
    rw [show 2*(a+1)=2*a+1+1 by omega]
    simp only [zeroth,first,alt,sum_range_succ,ev.neg_pow,od.neg_pow,one_pow,one_mul,
      neg_mul, Nat.cast_add, Nat.cast_one]
    rw [show (∑ i∈range (2*a), (-1:ℤ)^i*1) = 0 from ih.1,
      show (∑ i∈range (2*a), (-1:ℤ)^i*((j:ℤ)+i)) = -(a:ℤ) from ih.2]
    constructor <;> ring

private theorem moments_odd (j a : ℕ) : zeroth (2*a+1) = 1 ∧ first j (2*a+1) = (j:ℤ)+a := by
  have ev : Even (2*a) := ⟨a,by omega⟩
  obtain ⟨z,f⟩ := moments_even j a
  simp only [zeroth,first,alt,sum_range_succ,ev.neg_pow,one_pow,one_mul,Nat.cast_mul,Nat.cast_ofNat]
  rw [show (∑ i∈range (2*a), (-1:ℤ)^i*1) = 0 from z,
    show (∑ i∈range (2*a), (-1:ℤ)^i*((j:ℤ)+i)) = -(a:ℤ) from f]
  constructor <;> ring

theorem even_congruence {u v m j s a b : ℕ} (vu : v<u) (cop : u.Coprime v)
    (jp : 0<j) (sp : 0<s) (eq : block u v m j (2*a) 0 = block u v m s (2*b) 0) :
    (u:ℤ) ∣ (m:ℤ)*((a:ℤ)-b) := by
  have hj := moments_even j a
  have hs := moments_even s b
  have div := first_congruence vu cop jp sp (hj.1.trans hs.1.symm) eq
  rw [hj.2, hs.2, show (m:ℤ)*(-(a:ℤ) - -(b:ℤ)) = -((m:ℤ)*((a:ℤ)-b)) by ring] at div
  exact dvd_neg.mp div

theorem odd_congruence {u v m j s a b : ℕ} (vu : v<u) (cop : u.Coprime v)
    (jp : 0<j) (sp : 0<s) (eq : block u v m j (2*a+1) 0 = block u v m s (2*b+1) 0) :
    (u:ℤ) ∣ (m:ℤ)*(((j:ℤ)+a)-((s:ℤ)+b)) := by
  have hj := moments_odd j a
  have hs := moments_odd s b
  simpa only [hj.2,hs.2] using first_congruence vu cop jp sp (hj.1.trans hs.1.symm) eq

#print axioms even_congruence
#print axioms odd_congruence

end OMA.AlternatingMoments262136

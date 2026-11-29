import AlternatingCentered262136
import AlternatingFixedLength262136
import AlternatingMoments262136

/-! The midpoint congruence, together with strict convexity, rules out a
collision of two distinct odd blocks with equal midpoint. -/
namespace OMA.AlternatingMidpoint262136

open Finset
open AlternatingProgression262136 (alt block)
open AlternatingFixedLength262136 (mag)
open AlternatingCentered262136 (centered)

private theorem magnitude {u v m j h : ℕ} (vu : v<u) (jp : 0<j) :
    block u v m j h 0 = mag m h u (u*j-v:ℕ) := by
  have uv : v≤u*j := vu.le.trans (Nat.le_mul_of_pos_right _ jp)
  change (∑ i∈range h, (-1:ℚ)^(0+i)/((u*(j+i)-v:ℕ):ℚ)^m) =
    ∑ i∈range h, (-1:ℚ)^i*(1/(((u*j-v:ℕ):ℚ)+u*i)^m)
  apply sum_congr rfl
  intro i _
  have den : u*(j+i)-v=(u*j-v)+u*i := by rw [Nat.mul_add]; omega
  rw [den,Nat.cast_add,Nat.cast_mul,Nat.zero_add,mul_one_div]

private theorem dyad (m : ℕ) (x u : ℚ) :
    mag m 2 u x = 1/x^m - 1/(x+u)^m := by
  change (∑ i∈range 2, (-1:ℚ)^i*(1/(x+u*i)^m)) = _
  norm_num [sum_range_succ,sub_eq_add_neg]

set_option maxHeartbeats 900000 in
theorem strict {m a b : ℕ} (mp : 0 < m) (ba : b < a) {x u : ℚ} (xp : 0 < x) (up : 0 < u) :
    mag m (2*b+1) u (x+u*(a-b:ℕ)) < mag m (2*a+1) u x := by
  let f : ℕ → ℚ := fun i => 1/(x+u*i)^m
  have drop : StrictAnti (fun i => f i-f (i+1)) := by
    intro i j ij
    have cmp : x+u*i < x+u*j := add_lt_add_right
      (mul_lt_mul_of_pos_left (show (i:ℚ)<(j:ℚ) by exact_mod_cast ij) up) x
    have pos : 0<x+u*i := by positivity
    have test := AlternatingFixedLength262136.monotone (m:=m) (h:=2)
      mp (by decide) up pos cmp
    rw [dyad,dyad] at test
    simpa [f,Nat.cast_add,Nat.cast_one,mul_add,add_assoc] using test
  have lt := AlternatingCentered262136.strict f drop 0 a ba (le_rfl : a≤a)
  have inner : centered f 0 a b = mag m (2*b+1) u (x+u*(a-b:ℕ)) := by
    change (∑ i∈range (2*b+1), (-1:ℚ)^i*(1/(x+u*((0+(a-b)+i:ℕ):ℚ))^m)) =
      ∑ i∈range (2*b+1), (-1:ℚ)^i*(1/((x+u*(a-b:ℕ))+u*i)^m)
    apply sum_congr rfl
    intro i _
    rw [Nat.zero_add,Nat.cast_add,mul_add,← add_assoc]
  have outer : centered f 0 a a = mag m (2*a+1) u x := by
    change alt (fun i => 1/(x+u*((0+(a-a)+i:ℕ):ℚ))^m) (2*a+1) =
      alt (fun i => 1/(x+u*i)^m) (2*a+1)
    simp only [Nat.sub_self,Nat.add_zero,Nat.zero_add]
  rwa [inner,outer] at lt

theorem equal_midpoint {u v m j s a b : ℕ} (vu : v < u) (mp : 0 < m)
    (jp : 0 < j) (sp : 0 < s) (js : j < s) (mid : j+a=s+b) :
    block u v m s (2*b+1) 0 < block u v m j (2*a+1) 0 := by
  rw [magnitude vu sp,magnitude vu jp]
  have base : v < u*j := vu.trans_le (Nat.le_mul_of_pos_right _ jp)
  have bx : (0:ℚ)<(u*j-v:ℕ) := by exact_mod_cast (Nat.sub_pos_of_lt base)
  have up : (0:ℚ)<u := by exact_mod_cast (by omega : 0<u)
  have equate : u*s-v=(u*j-v)+u*(a-b) := by
    rw [show s=j+(a-b) by omega,Nat.mul_add]
    omega
  have next := strict mp (by omega : b<a) bx up
  rw [equate,Nat.cast_add,Nat.cast_mul]
  exact next

#print axioms equal_midpoint

theorem reduced_divides {u m : ℕ} {z : ℤ} (u0 : 0 < u)
    (div : (u:ℤ) ∣ (m:ℤ)*z) : u/u.gcd m ∣ z.natAbs := by
  have h := Int.dvd_natAbs.mpr div
  rw [Int.natAbs_mul,Int.natAbs_natCast] at h
  have hn := Int.natCast_dvd_natCast.mp h
  let g := u.gcd m
  have gp : 0 < g := Nat.gcd_pos_of_pos_left m u0
  have up : g*(u/g)=u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u m)
  have mp : g*(m/g)=m := Nat.mul_div_cancel' (Nat.gcd_dvd_right u m)
  have fact : u/g ∣ (m/g)*z.natAbs := by
    apply (mul_dvd_mul_iff_left gp.ne').mp
    rw [up,← mul_assoc,mp]
    exact hn
  exact (Nat.coprime_div_gcd_div_gcd gp).dvd_of_dvd_mul_left fact

private theorem zero_of_close {u m : ℕ} {z : ℤ} (u0 : 0 < u)
    (div : (u:ℤ) ∣ (m:ℤ)*z) (close : z.natAbs < u/u.gcd m) : z=0 := by
  by_contra ne
  exact (Nat.not_le_of_gt close) (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (reduced_divides u0 div))

theorem even_close {u v m j s a b : ℕ} (vu : v < u) (cop : u.Coprime v) (mp : 0 < m)
    (jp : 0 < j) (js : j < s) (ap : 0 < a)
    (close : ((a:ℤ)-b).natAbs < u/u.gcd m) :
    block u v m j (2*a) 0 ≠ block u v m s (2*b) 0 := by
  intro eq
  have div := AlternatingMoments262136.even_congruence vu cop jp (jp.trans js) eq
  have zero := zero_of_close (by omega) div close
  have same : a=b := by omega
  subst b
  have strict := AlternatingFixedLength262136.fixed (e:=0) (f:=0) vu mp (by omega : 0<2*a) jp js
  rw [eq] at strict
  exact (lt_irrefl _ strict)

theorem odd_close {u v m j s a b : ℕ} (vu : v < u) (cop : u.Coprime v) (mp : 0 < m)
    (jp : 0 < j) (js : j < s)
    (close : (((j:ℤ)+a)-((s:ℤ)+b)).natAbs < u/u.gcd m) :
    block u v m j (2*a+1) 0 ≠ block u v m s (2*b+1) 0 := by
  intro eq
  have div := AlternatingMoments262136.odd_congruence vu cop jp (jp.trans js) eq
  have zero := zero_of_close (by omega) div close
  have mid : j+a=s+b := by omega
  exact (equal_midpoint vu mp jp (jp.trans js) js mid).ne eq.symm

#print axioms even_close
#print axioms odd_close

theorem normal_sign {u v m j h e : ℕ} (vu : v < u) (mp : 0 < m)
    (jp : 0 < j) (hp : 0 < h) : |block u v m j h e| = block u v m j h 0 := by
  let w : ℕ → ℚ := fun i => (((u*(j+i)-v:ℕ):ℚ)^m)⁻¹
  have pos (i : ℕ) : 0<((u*(j+i)-v:ℕ):ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt (vu.trans_le (Nat.le_mul_of_pos_right _ (by omega)))
  have decreasing : StrictAnti w := by
    intro i t it
    apply (inv_lt_inv₀ (pow_pos (pos t) _) (pow_pos (pos i) _)).2
    have gap : u*(j+i)-v < u*(j+t)-v := Nat.sub_lt_sub_right
      (vu.le.trans (Nat.le_mul_of_pos_right _ (by omega)))
      (Nat.mul_lt_mul_of_pos_left (by omega) (by omega : 0<u))
    exact pow_lt_pow_left₀ (by exact_mod_cast gap) (pos i).le mp.ne'
  have expand (f : ℕ) : block u v m j h f = (-1:ℚ)^f*alt w h := by
    unfold block alt
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp [w,pow_add,div_eq_mul_inv,mul_assoc]
  rw [expand e,expand 0, pow_zero,one_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_pos (AlternatingProgression262136.alt_pos w (fun i => inv_pos.mpr (pow_pos (pos i) _)) decreasing hp)]

/-- For blocks starting at different denominators at least two, there
are no collisions through index N if u/gcd(u,m) exceeds N minus the
earlier start. The starting signs are arbitrary. -/
theorem bounded_height {u v m n j s h k e f : ℕ} (vu : v < u) (cop : u.Coprime v) (mp : 0 < m)
    (jp : 0 < j) (js : j < s) (hp : 0 < h) (kp : 0 < k) (hj : j+h-1 ≤ n) (hs : s+k-1 ≤ n)
    (den : 2 ≤ u*j-v) (step : n-j < u/u.gcd m) :
    Int.fract (block u v m j h e) ≠ Int.fract (block u v m s k f) := by
  have sp := jp.trans js
  have u0 : 0<u := by omega
  have other : 3≤u*s-v := by
    have lt := Nat.mul_lt_mul_of_pos_left js u0
    omega
  have cap {d : ℕ} (d2 : 2≤d) : ((d:ℚ)^m)⁻¹ ≤ 1/2 := by
    have dp : (0:ℚ)<d := by exact_mod_cast (by omega : 0 < d)
    have atLeast : (2:ℚ)≤(d:ℚ)^m := by exact_mod_cast (d2.trans (Nat.le_self_pow mp.ne' _))
    simpa only [one_div] using (inv_le_inv₀ (pow_pos dp _) (by positivity : (0:ℚ)<2)).mpr atLeast
  have strict : ((u*s-v:ℕ):ℚ)^m>2 := by
    exact_mod_cast (show 2<(u*s-v)^m from lt_of_lt_of_le (by omega) (Nat.le_self_pow mp.ne' _))
  have tight : (((u*s-v:ℕ):ℚ)^m)⁻¹ < 1/2 := by
    simpa only [one_div] using (inv_lt_inv₀ (by positivity) (by positivity : (0:ℚ)<2)).mpr strict
  intro eq
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp eq
  have left := (AlternatingProgression262136.block_size (sign:=e) vu mp jp hp).2.1.trans (cap den)
  have right := (AlternatingProgression262136.block_size (sign:=f) vu mp sp kp).2.1.trans_lt tight
  have small : |(z:ℚ)| < 1 := by
    rw [← hz]
    linarith only [abs_sub (block u v m j h e) (block u v m s k f), left, right]
  have zero : z=0 := by have cut := abs_lt.mp small; norm_cast at cut; omega
  have hit := sub_eq_zero.mp (by simpa [zero] using hz : block u v m j h e-block u v m s k f=0)
  have common := congrArg abs hit
  rw [normal_sign vu mp jp hp, normal_sign vu mp sp kp] at common
  have big : 1 < u := by
    have nn : 1≤n-j := by omega
    have upper := (nn.trans_lt step).trans_le (Nat.div_le_self u (u.gcd m))
    omega
  have moment_small {z : ℤ} (lo : -((n-j:ℕ):ℤ)≤z) (hi : z≤((n-j:ℕ):ℤ)) :
      z.natAbs < u/u.gcd m := by
    have le : z.natAbs≤n-j := by
      rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
      exact abs_le.mpr ⟨lo,hi⟩
    exact le.trans_lt step
  rcases Nat.even_or_odd h with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Nat.even_or_odd k with ⟨b, hb⟩ | ⟨b, hb⟩
  · have hl : h=2*a := by omega
    have kl : k=2*b := by omega
    rw [hl,kl] at common
    exact even_close vu cop mp jp js (by omega) (moment_small (by omega) (by omega)) common
  · exact AlternatingProgression262136.mixed_parity big vu cop jp sp ⟨a,ha⟩ ⟨b,hb⟩ common
  · exact AlternatingProgression262136.mixed_parity big vu cop sp jp ⟨b,hb⟩ ⟨a,ha⟩ common.symm
  · rw [ha,hb] at common
    exact odd_close vu cop mp jp js (moment_small (by omega) (by omega)) common

#print axioms bounded_height

theorem block_add (u v m j h k e : ℕ) :
    block u v m j (h+k) e = block u v m j h e + block u v m (j+h) k (e+h) := by
  unfold block
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_assoc,Nat.add_assoc]

private theorem nonintegral {u v m j h e : ℕ} (vu : v < u) (mp : 0 < m)
    (jp : 0 < j) (hp : 0 < h) (den : 2 ≤ u*j-v) :
    Int.fract (block u v m j h e) ≠ 0 := by
  have size := AlternatingProgression262136.block_size (sign:=e) vu mp jp hp
  have base : (1:ℚ)<(u*j-v:ℕ) := by exact_mod_cast (show 1 < u*j-v by omega)
  have short := size.2.1.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ base mp.ne'))
  intro eq
  obtain ⟨z,hz⟩ := Int.fract_eq_zero_iff.mp eq
  rw [← hz] at short
  have z0 : z=0 := by have bound := abs_lt.mp short; norm_cast at bound; omega
  rw [← hz,z0,Int.cast_zero,abs_zero] at size
  exact lt_irrefl _ size.1

/-- Extending an alternating block at the same start adds a nonzero
alternating tail of magnitude less than one. -/
theorem same_start {u v m j h k e : ℕ} (vu : v < u) (mp : 0 < m)
    (jp : 0 < j) (hp : 0 < h) (hk : h < k) :
    Int.fract (block u v m j h e) ≠ Int.fract (block u v m j k e) := by
  have enough : 2≤u*(j+h)-v := by
    have lower := Nat.mul_le_mul_left u (by omega : 2 ≤ j+h)
    rw [Nat.mul_two] at lower
    omega
  have tail := nonintegral (e:=e+h) vu mp (by omega : 0<j+h) (by omega : 0<k-h) enough
  intro eq
  obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp eq.symm
  rw [show k=h+(k-h) by omega,block_add,add_sub_cancel_left] at hz
  exact tail (Int.fract_eq_zero_iff.mpr ⟨z,hz.symm⟩)

theorem same_start_intervals {u v m r j k t : ℕ} (vu : v < u) (mp : 0 < m) (r1 : r ≤ 1)
    (jp : 0 < j) (jk : j≤k) (jt : j≤t) (diff : k≠t) :
    Int.fract (OMA.S_oeis_a262136.T u v m r j k) ≠ Int.fract (OMA.S_oeis_a262136.T u v m r j t) := by
  change Int.fract (AlternatingProgression262136.progression u v m r j k) ≠
    Int.fract (AlternatingProgression262136.progression u v m r j t)
  rw [AlternatingProgression262136.progression_block jk r1,
    AlternatingProgression262136.progression_block jt r1]
  rcases lt_or_gt_of_ne diff with lt | gt
  · exact same_start vu mp jp (by omega) (by omega)
  · exact (same_start vu mp jp (by omega) (by omega)).symm

open private OMA.AlternatingProgression262136.denominator_cases from AlternatingProgression262136

private theorem early_denominator {u v j k : ℕ} (vu : v < u)
    (ja : OMA.S_oeis_a262136.Adm2 u v j k) : 2≤u*j-v ∨ (j=1 ∧ k=1 ∧ u-v=1) := by
  exact OMA.AlternatingProgression262136.denominator_cases vu ja.1 ja.2.1 ja.2.2

/-- The exact fractional-part statement for all admissible intervals
ending by N, in the sector u/gcd(u,m) > N minus the earlier start. -/
theorem bounded_progression {u v m r n j k s t : ℕ} (vu : v < u) (cop : u.Coprime v)
    (mp : 0 < m) (r1 : r ≤ 1) (ja : OMA.S_oeis_a262136.Adm2 u v j k)
    (sa : OMA.S_oeis_a262136.Adm2 u v s t) (order : j ≤ s) (diff : (j,k)≠(s,t))
    (kn : k ≤ n) (tn : t ≤ n) (step : n-j < u/u.gcd m) :
    Int.fract (OMA.S_oeis_a262136.T u v m r j k) ≠ Int.fract (OMA.S_oeis_a262136.T u v m r s t) := by
  by_cases strict : j<s
  · change Int.fract (AlternatingProgression262136.progression u v m r j k) ≠
      Int.fract (AlternatingProgression262136.progression u v m r s t)
    rw [AlternatingProgression262136.progression_block ja.2.1 r1,
      AlternatingProgression262136.progression_block sa.2.1 r1]
    rcases early_denominator vu ja with den | ⟨rfl,rfl,uv⟩
    · exact bounded_height vu cop mp ja.1 strict (by have := ja.2.1; omega)
        (by have := sa.2.1; omega) (by have := ja.2.1; omega)
        (by have := sa.2.1; omega) den step
    · let z : ℤ := (-1)^(1-r*1)
      have singleton : block u v m 1 (1+1-1) (1-r*1) = (z:ℚ) := by
        norm_num [z,block,uv]
      have den : 2≤u*s-v := by
        have lower := Nat.mul_le_mul_left u (by omega : 2 ≤ s)
        rw [Nat.mul_two] at lower
        omega
      rw [singleton,Int.fract_intCast]
      exact (nonintegral vu mp sa.1 (by have := sa.2.1; omega) den).symm
  · have eq : s=j := by omega
    subst s
    have kt : k≠t := fun h => diff (h ▸ rfl)
    exact same_start_intervals vu mp r1 ja.1 ja.2.1 sa.2.1 kt

#print axioms same_start
#print axioms bounded_progression

end OMA.AlternatingMidpoint262136

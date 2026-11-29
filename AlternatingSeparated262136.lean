import AlternatingMidpoint262136
import AlternatingExponent262136

/-! Disjoint odd blocks cannot collide. For even blocks, a collision with
distinct starts forces the later block to have strictly more terms. -/
namespace OMA.AlternatingSeparated262136

open Finset
open AlternatingProgression262136 (alt block alt_pos alt_le_first block_size)

private def w (u v m i : ℕ) : ℚ := (((u*i-v:ℕ):ℚ)^m)⁻¹

private theorem pos {u v m j : ℕ} (vu : v < u) (jp : 0 < j) : 0 < w u v m j := by
  have lo : (0:ℚ)<(u*j-v:ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt (vu.trans_le (Nat.le_mul_of_pos_right _ jp))
  exact inv_pos.mpr (pow_pos lo _)

private theorem anti {u v m j s : ℕ} (vu : v < u) (mp : 0 < m) (jp : 0 < j) (js : j<s) :
    w u v m s < w u v m j := by
  have jv := vu.trans_le (Nat.le_mul_of_pos_right _ jp)
  have lhs : u*j-v < u*s-v := Nat.sub_lt_sub_right jv.le
    (Nat.mul_lt_mul_of_pos_left js (by omega : 0 < u))
  have lo : (0:ℚ)<(u*j-v:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt jv
  have hi : ((u*j-v:ℕ):ℚ)<(u*s-v:ℕ) := by exact_mod_cast lhs
  exact (inv_lt_inv₀ (pow_pos (lo.trans hi) _) (pow_pos lo _)).mpr
    (pow_lt_pow_left₀ hi lo.le mp.ne')

private theorem as_alt (u v m j h : ℕ) : block u v m j h 0 = alt (fun i=>w u v m (j+i)) h := by
  simp only [block,alt,w,Nat.zero_add,div_eq_mul_inv]

theorem odd_disjoint {u v m j s a b : ℕ} (vu : v < u) (mp : 0 < m) (jp : 0 < j)
    (before : j+2*a<s) : block u v m s (2*b+1) 0 < block u v m j (2*a+1) 0 := by
  have sp : 0<s := by omega
  let F := fun i => w u v m (j+i)
  let G := fun i => w u v m (s+i)
  have Fpos i : 0<F i := by
    change 0<w u v m (j+i)
    exact pos vu (by omega)
  have Gpos i : 0<G i := by
    change 0<w u v m (s+i)
    exact pos vu (by omega)
  have Fanti : StrictAnti F := fun _ _ lt => anti vu mp (by omega) (by omega)
  have Ganti : StrictAnti G := fun _ _ lt => anti vu mp (by omega) (by omega)
  have upper := (alt_le_first G Gpos Ganti (by omega : 0<2*b+1)).1
  have nonnegative : 0≤alt F (2*a) := by
    rcases Nat.eq_zero_or_pos a with eq | ap
    · simp [eq,alt]
    · exact (alt_pos F Fpos Fanti (by omega : 0<2*a)).le
  have even : Even (2*a) := ⟨a,by omega⟩
  have lower : F (2*a)≤alt F (2*a+1) := by
    simpa only [alt,sum_range_succ,even.neg_pow,one_pow,one_mul,le_add_iff_nonneg_left] using nonnegative
  rw [as_alt,as_alt]
  exact upper.trans_lt ((anti vu mp (by omega) before).trans_le lower)

theorem even_requires_more {u v m j s a b : ℕ} (vu : v < u) (mp : 0 < m) (jp : 0 < j)
    (js : j<s) (bp : 0 < b) (eq : block u v m j (2*a) 0 = block u v m s (2*b) 0) : a<b := by
  by_contra! enough
  have strict := AlternatingFixedLength262136.fixed (e:=0) (f:=0) vu mp (by omega : 0<2*b) jp js
  rw [AlternatingMidpoint262136.normal_sign vu mp (jp.trans js) (by omega),
    AlternatingMidpoint262136.normal_sign vu mp jp (by omega)] at strict
  have increasing : block u v m j (2*b) 0 ≤ block u v m j (2*a) 0 := by
    rcases eq_or_lt_of_le enough with same | greater
    · rw [same]
    · let len := 2*(a-b)
      have append := AlternatingMidpoint262136.block_add u v m j (2*b) len 0
      have sum : 2*b+len=2*a := by dsimp [len]; omega
      have even : Even (2*b) := ⟨b,by omega⟩
      have aligned : block u v m (j+2*b) len (0+2*b) = block u v m (j+2*b) len 0 := by
        simp [block,pow_add,even.neg_pow]
      rw [sum,aligned] at append
      have positive := (block_size (sign:=0) vu mp (by omega : 0<j+2*b)
        (by dsimp [len]; omega : 0<len)).1
      rw [AlternatingMidpoint262136.normal_sign vu mp (by omega) (by dsimp [len]; omega)] at positive
      linarith only [append,positive]
  exact (strict.trans_le increasing).ne eq.symm

#print axioms odd_disjoint
#print axioms even_requires_more

/-- On disjoint blocks of a nontrivial progression, equal positive
magnitudes force even lengths and a positive half-length gap. -/
theorem lengths {u v m j s h k : ℕ} (u1 : 1 < u) (vu : v < u) (cop : u.Coprime v)
    (mp : 0 < m) (jp : 0 < j) (hp : 0 < h) (kp : 0 < k) (separate : j+h ≤ s)
    (eq : block u v m j h 0 = block u v m s k 0) :
    ∃ a b : ℕ, h=2*a ∧ k=2*b ∧ a<b ∧ u/u.gcd m ∣ b-a := by
  have js : j<s := by omega
  have sp := jp.trans js
  rcases Nat.even_or_odd h with ⟨a,ha⟩ | ⟨a,ha⟩ <;>
    rcases Nat.even_or_odd k with ⟨b,hb⟩ | ⟨b,hb⟩
  · have ka : h=2*a := by omega
    have tb : k=2*b := by omega
    rw [ka,tb] at eq
    have ab := even_requires_more vu mp jp js (by omega) eq
    have dvd := AlternatingMoments262136.even_congruence vu cop jp sp eq
    have red := AlternatingMidpoint262136.reduced_divides (by omega) dvd
    rw [show (a:ℤ)-b = -((b-a:ℕ):ℤ) by rw [Nat.cast_sub ab.le]; ring,
      Int.natAbs_neg, Int.natAbs_natCast] at red
    exact ⟨a,b,ka,tb,ab,red⟩
  · exact (AlternatingProgression262136.mixed_parity u1 vu cop jp sp ⟨a,ha⟩ ⟨b,hb⟩ eq).elim
  · exact (AlternatingProgression262136.mixed_parity u1 vu cop sp jp ⟨b,hb⟩ ⟨a,ha⟩ eq.symm).elim
  · rw [ha,hb] at eq
    exact ((odd_disjoint vu mp jp (by omega)).ne eq.symm).elim

/-- In the original convention, disjoint colliding intervals of step
greater than one must both be even and the later half-length exceeds
the earlier by a positive multiple of u/gcd(u,m). -/
theorem original {u v m r j k s t : ℕ} (u1 : 1 < u) (vu : v < u) (cop : u.Coprime v)
    (mp : 0 < m) (r1 : r ≤ 1) (ja : OMA.S_oeis_a262136.Adm2 u v j k)
    (sa : OMA.S_oeis_a262136.Adm2 u v s t) (ks : k < s)
    (hit : Int.fract (OMA.S_oeis_a262136.T u v m r j k) =
      Int.fract (OMA.S_oeis_a262136.T u v m r s t)) :
    ∃ a b : ℕ, k+1-j=2*a ∧ t+1-s=2*b ∧ a<b ∧ u/u.gcd m ∣ b-a := by
  have js := ja.2.1.trans_lt ks
  have jp := ja.1
  have sp := sa.1
  have eq := AlternatingExponent262136.reset_witness vu mp r1 ja sa js hit
  change AlternatingProgression262136.progression u v m 1 j k =
    AlternatingProgression262136.progression u v m 1 s t at eq
  rw [AlternatingProgression262136.progression_block ja.2.1 le_rfl,
    AlternatingProgression262136.progression_block sa.2.1 le_rfl] at eq
  simp only [one_mul,Nat.sub_self] at eq
  have jk := ja.2.1
  have st := sa.2.1
  exact lengths u1 vu cop mp jp (by omega) (by omega) (by omega) eq

#print axioms original

end OMA.AlternatingSeparated262136

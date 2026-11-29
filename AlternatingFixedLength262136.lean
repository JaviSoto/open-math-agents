import AltHarmonicSunSource
import AlternatingProgression262136

/-! For a fixed length every alternating reciprocal-power block strictly
decreases in magnitude as its first denominator increases. -/
namespace OMA.AlternatingFixedLength262136
open Finset OMA.S_oeis_a262136 OMA.AlternatingProgression262136

private def wt (m : ℕ) (x : ℚ) := 1/x^m

private theorem anti {m : ℕ} (hm : 0 < m) {x y : ℚ} (xp : 0<x) (xy : x<y) :
    wt m y < wt m x := one_div_lt_one_div_of_lt (pow_pos xp m) (pow_lt_pow_left₀ xy xp.le hm.ne')

private theorem difference {m : ℕ} (hm : 0 < m) {c x y : ℚ} (cp : 0<c) (xp : 0<x)
    (xy : x<y) : wt m y-wt m (y+c) < wt m x-wt m (x+c) := by
  have yp := xp.trans xy
  have factor (t : ℚ) (tp : 0<t) : wt m t-wt m (t+c)=wt m t*(1-(t/(t+c))^m) := by
    unfold wt; rw [div_pow]; field_simp
  rw [factor x xp,factor y yp]
  have cx : 0<x+c := by linarith
  have cy : 0<y+c := by linarith
  have ratio : x/(x+c)<y/(y+c) := (div_lt_div_iff₀ cx cy).mpr (by nlinarith only [mul_lt_mul_of_pos_right xy cp])
  have r := pow_lt_pow_left₀ ratio (div_nonneg xp.le cx.le) hm.ne'
  have small : (y/(y+c))^m < 1 := pow_lt_one₀ (by positivity) ((div_lt_one cy).mpr (by linarith)) hm.ne'
  have w : 0<wt m x := by unfold wt; positivity
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (anti hm xp xy) (by linarith only [r])
    (by dsimp [wt]; positivity) (by linarith only [small,r])

/-- The unsigned alternating sum at arbitrary positive rational start and step. -/
def mag (m h : ℕ) (u x : ℚ) := alt (fun i=>wt m (x+u*i)) h

theorem monotone {m h : ℕ} (hm : 0 < m) (hh : 0<h) {u x y : ℚ} (up : 0<u)
    (xp : 0<x) (xy : x<y) : mag m h u y < mag m h u x := by
  let D := fun i : ℕ => wt m (x+u*i)-wt m (y+u*i)
  have pos (i : ℕ) : 0 < D i := sub_pos.mpr (anti hm (by positivity) (by linarith))
  have decreasing : StrictAnti D := by
    intro i j ij
    have cpos : 0<y-x := by linarith
    have kg := mul_lt_mul_of_pos_left (show (i:ℚ)<j by exact_mod_cast ij) up
    have e := difference hm cpos (x:=x+u*i) (y:=x+u*j) (by positivity) (by linarith only [kg])
    simpa [D,show x+u*i+(y-x)=y+u*i by ring,show x+u*j+(y-x)=y+u*j by ring] using e
  have hpos := alt_pos D pos decreasing hh
  simpa [mag,alt,D,mul_sub,sum_sub_distrib,sub_pos] using hpos

private theorem shape {u v m j h s : ℕ} (vu : v<u) (mp : 0 < m) (jp : 0<j) (hp : 0<h) :
    |block u v m j h s|=mag m h u (u*j-v:ℕ) := by
  have uv : 0<u := by omega
  have uj := Nat.le_mul_of_pos_right u jp
  have base : (0:ℚ)<(u*j-v:ℕ) := by exact_mod_cast (show 0 < u*j-v by omega)
  let f := fun i : ℕ => wt m (((u*j-v:ℕ):ℚ)+u*i)
  have pos (i : ℕ) : 0<f i := by dsimp [f,wt]; positivity
  have dec : StrictAnti f := by
    intro i k lt
    have up : (0:ℚ)<u := by exact_mod_cast uv
    apply anti mp (by positivity)
    gcongr
  have e (i : ℕ) : u*(j+i)-v=u*j-v+u*i := by rw [Nat.mul_add];omega
  have fact : block u v m j h s=(-1:ℚ)^s*alt f h := by
    unfold block alt;rw [mul_sum];apply sum_congr rfl
    intro i hi
    simp [f,wt,e,pow_add,div_eq_mul_inv,mul_assoc]
  rw [fact,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos (alt_pos f pos dec hp)]
  rfl

theorem fixed {u v m h j s e f : ℕ} (vu : v<u) (mp : 0 < m) (hp : 0<h)
    (jp : 0<j) (js : j<s) : |block u v m s h f| < |block u v m j h e| := by
  rw [shape vu mp jp hp,shape vu mp (by omega : 0<s) hp]
  have lo := Nat.le_mul_of_pos_right u jp
  have lt := Nat.mul_lt_mul_of_pos_left js (by omega : 0<u)
  apply monotone mp hp (by exact_mod_cast (by omega : 0<u)) (by exact_mod_cast (by omega : 0<u*j-v))
  exact_mod_cast (by omega : u*j-v<u*s-v)

/-- Every fixed-length collection is pairwise distinct modulo one, for Sun's
two sign conventions. This needs neither coprimality nor an exponent/step
exclusion. -/
theorem original {u v m r j k s t : ℕ} (vu : v<u) (mp : 0 < m) (r1 : r ≤ 1)
    (ja : Adm2 u v j k) (sa : Adm2 u v s t) (js : j<s) (same : k+1-j=t+1-s) :
    Int.fract (T u v m r j k) ≠ Int.fract (T u v m r s t) := by
  change Int.fract (progression u v m r j k) ≠ Int.fract (progression u v m r s t)
  obtain ⟨jp,jk,ad⟩ := ja
  obtain ⟨sp,st,_⟩ := sa
  rw [progression_block jk r1,progression_block st r1,← same]
  let h := k+1-j
  let a := block u v m j h (j-r*j)
  let b := block u v m s h (s-r*s)
  change Int.fract a ≠ Int.fract b
  have hp : 0<h := by dsimp [h];omega
  have strict : |b| < |a| := fixed vu mp hp jp js
  have first := block_size (sign:=j-r*j) vu mp jp hp
  have last := block_size (sign:=s-r*s) vu mp sp hp
  have uj := Nat.le_mul_of_pos_right u jp
  have us := Nat.mul_lt_mul_of_pos_left js (by omega : 0<u)
  have cap {x : ℕ} (lo : 2 ≤ x) : ((x:ℚ)^m)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast (lo.trans (Nat.le_self_pow mp.ne' x))
  intro eq
  by_cases dn : 2 ≤ u*j-v
  · have low : |a| ≤ 1/2 := first.2.1.trans (cap dn)
    obtain ⟨z,e⟩ := Int.fract_eq_fract.mp eq
    obtain ⟨al,au⟩ := abs_le.mp low
    obtain ⟨bl,bu⟩ := abs_lt.mp (strict.trans_le low)
    have zl : (-1:ℤ)<z := by exact_mod_cast (by linarith : (-1:ℚ)<z)
    have zh : z<(1:ℤ) := by exact_mod_cast (by linarith : (z:ℚ)<1)
    have zz : z=0 := by omega
    have w : a=b := sub_eq_zero.mp (by simpa [zz] using e)
    exact strict.ne (congrArg _ w.symm)
  · have je : j=1 := by
      by_contra! bad
      have u2 := Nat.mul_le_mul_left u (by omega : 2 ≤ j)
      rw [Nat.mul_two] at u2;omega
    have uv : u-v=1 := by simpa [je] using (show u*j-v=1 by omega)
    have ke : k=1 := by by_contra! bad; have := ad (by omega) uv;omega
    have iz : a=((((-1:ℤ)^(j-r*j)):ℤ):ℚ) := by simp [a,block,h,je,ke,uv]
    have bz : 0 < |b| := last.1
    have bs : |b|≤1/2 := last.2.1.trans (cap (by omega))
    rw [iz,Int.fract_intCast] at eq
    obtain ⟨z,ez⟩ := Int.fract_eq_zero_iff.mp eq.symm
    rw [← ez] at bz bs
    obtain ⟨bl,bu⟩ := abs_le.mp bs
    have l : (-1:ℤ)<z := by exact_mod_cast (by linarith : (-1:ℚ)<z)
    have u : z<(1:ℤ) := by exact_mod_cast (by linarith : (z:ℚ)<1)
    have zz : z=0 := by omega
    simp [zz] at bz

#print axioms monotone
#print axioms original
end OMA.AlternatingFixedLength262136

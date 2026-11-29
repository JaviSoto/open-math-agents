import AltHarmonicSunSource
import AlternatingProgression262136

/-! A bound for the exponent in Sun's alternating-progression conjecture,
uniform in the progression step, offset, and both right endpoints. -/
namespace OMA.AlternatingExponent262136
open Finset OMA.S_oeis_a262136 OMA.AlternatingProgression262136

private theorem integer_zero {z : ℤ} (small : |(z:ℚ)| < 1) : z=0 := by
  have ⟨low,high⟩ := abs_lt.mp small
  norm_cast at low high
  omega

/-- The first reciprocal power is at most the block magnitude plus the
second reciprocal power, even when the block is a singleton. -/
theorem head {u v m j h q : ℕ} (vu : v < u) (mp : 0 < m) (hp : 0 < h) :
    (((u*j-v:ℕ):ℚ)^m)⁻¹ ≤ |block u v m j h q| + (((u*(j+1)-v:ℕ):ℚ)^m)⁻¹ := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let a : ℚ := (-1:ℚ)^q/((u*j-v:ℕ):ℚ)^m
  let t := block u v m (j+1) h (q+1)
  have decomposition : block u v m j (h+1) q=a+t := by
    unfold block
    rw [sum_range_succ']
    dsimp [a,t,block]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _;simp [Nat.add_assoc,Nat.add_comm 1 i]
  have ab : |a|=(((u*j-v:ℕ):ℚ)^m)⁻¹ := by
    dsimp [a];simp [abs_div,abs_pow,one_div]
  have tail : |t| ≤ (((u*(j+1)-v:ℕ):ℚ)^m)⁻¹ := by
    rcases Nat.eq_zero_or_pos h with rfl|hp
    · simp [t,block]
    · exact (block_size vu mp (Nat.succ_pos _) hp).2.1
  have diff : a=block u v m j (h+1) q-t := by rw [decomposition];ring
  calc _ = |a| := ab.symm
       _ = |block u v m j (h+1) q-t| := congrArg abs diff
       _ ≤ |block u v m j (h+1) q|+|t| := abs_sub ..
       _ ≤ _ := by linarith only [tail]

private theorem abs_eq {u v m r j k s t : ℕ} (vu : v < u) (mp : 0 < m) (r1 : r ≤ 1)
    (ja : Adm2 u v j k) (sa : Adm2 u v s t) (js : j < s)
    (fr : Int.fract (T u v m r j k)=Int.fract (T u v m r s t)) :
    |block u v m j (k+1-j) (j-r*j)|=|block u v m s (t+1-s) (s-r*s)| := by
  obtain ⟨jp,jk,ad⟩ := ja
  obtain ⟨sp,st,_⟩ := sa
  let a := block u v m j (k+1-j) (j-r*j)
  let b := block u v m s (t+1-s) (s-r*s)
  change Int.fract (progression u v m r j k)=Int.fract (progression u v m r s t) at fr
  rw [progression_block jk r1,progression_block st r1] at fr
  change Int.fract a=Int.fract b at fr
  change |a|=|b|
  have ax := block_size (sign:=j-r*j) vu mp jp (by omega : 0 < k+1-j)
  have bx := block_size (sign:=s-r*s) vu mp sp (by omega : 0 < t+1-s)
  change 0 < |a| ∧ |a| ≤ _ ∧ _ at ax
  change 0 < |b| ∧ |b| ≤ _ ∧ _ at bx
  have uj := Nat.le_mul_of_pos_right u jp
  have us := Nat.mul_lt_mul_of_pos_left js (by omega : 0 < u)
  have x : 0 < u*j-v := by omega
  have xy : u*j-v < u*s-v := by omega
  have invle {a b : ℕ} (ap : 0 < a) (le : a ≤ b) : (((b:ℚ)^m))⁻¹ ≤ (a:ℚ)⁻¹ := by
    have bp := ap.trans_le le
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    exact_mod_cast le.trans (Nat.le_self_pow mp.ne' b)
  by_cases small : 2 ≤ u*j-v
  · have ha : |a| ≤ (2:ℚ)⁻¹ := ax.2.1.trans (invle (by decide) small)
    have hb : |b| ≤ (3:ℚ)⁻¹ := bx.2.1.trans (invle (a:=3) (by decide) (by omega))
    obtain ⟨z,eq⟩ := Int.fract_eq_fract.mp fr
    have zz : z=0 := integer_zero (by rw [←eq];linarith only [abs_sub a b,ha,hb])
    exact congrArg abs (sub_eq_zero.mp (by simpa [zz] using eq))
  · have je : j=1 := by
      by_contra! ne
      have u2 := Nat.mul_le_mul_left u (show 2 ≤ j by omega)
      rw [Nat.mul_two] at u2;omega
    have uv : u-v=1 := by simpa [je] using (show u*j-v=1 by omega)
    have ke : k=1 := by by_contra! bad;have := ad (by omega) uv;omega
    have iz : a=((((-1:ℤ)^(j-r*j)):ℤ):ℚ) := by simp [a,block,je,ke,uv]
    rw [iz,Int.fract_intCast] at fr
    obtain ⟨z,eq⟩ := Int.fract_eq_zero_iff.mp fr.symm
    have narrow := bx.2.1.trans (invle (a:=2) (by decide) (by omega))
    have zz := integer_zero (z:=z) (by rw [eq];linarith only [narrow])
    rw [←eq,zz,Int.cast_zero,abs_zero] at bx
    exact False.elim (lt_irrefl _ bx.1)

private theorem normalized {u v m j h : ℕ} (vu : v<u) (mp : 0 < m) (jp : 0<j) (hp : 0<h) (q : ℕ) :
    |block u v m j h q|=block u v m j h 0 := by
  let f := fun i : ℕ => (((u*(j+i)-v:ℕ):ℚ)^m)⁻¹
  have pos (i : ℕ) : (0:ℚ)<(u*(j+i)-v:ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt (vu.trans_le (Nat.le_mul_of_pos_right u (by omega)))
  have dec : StrictAnti f := by
    intro i k ik
    apply (inv_lt_inv₀ (pow_pos (pos _) _) (pow_pos (pos _) _)).2
    apply pow_lt_pow_left₀ _ (pos i).le mp.ne'
    exact_mod_cast Nat.sub_lt_sub_right (vu.le.trans (Nat.le_mul_of_pos_right _ (by omega)))
      (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left ik j) (by omega : 0<u))
  have fp (i : ℕ) : 0<f i := inv_pos.mpr (pow_pos (pos i) _)
  have equip (e : ℕ) : block u v m j h e=(-1:ℚ)^e*alt f h := by
    unfold block alt
    rw [mul_sum]
    apply sum_congr rfl
    intro i _;simp [f,pow_add,div_eq_mul_inv,mul_assoc]
  rw [equip q,equip 0,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos (alt_pos _ fp dec hp)]
  simp

/-- Comparing the positive, start-reset values themselves suffices for
both of Sun's sign conventions, including the singleton at denominator one. -/
theorem reset_witness {u v m r j k s t : ℕ} (vu : v<u) (mp : 0 < m) (r1 : r≤1)
    (ja : Adm2 u v j k) (sa : Adm2 u v s t) (js : j<s)
    (fr : Int.fract (T u v m r j k)=Int.fract (T u v m r s t)) :
    T u v m 1 j k=T u v m 1 s t := by
  have eq := abs_eq vu mp r1 ja sa js fr
  change progression u v m 1 j k=progression u v m 1 s t
  rw [progression_block ja.2.1 (le_refl _),progression_block sa.2.1 (le_refl _)]
  simpa only [one_mul,Nat.sub_self] using ((normalized vu mp ja.1
    (show 0<k+1-j by have := ja.2.1;omega) (j-r*j)).symm.trans eq).trans
    (normalized vu mp sa.1 (show 0<t+1-s by have := sa.2.1;omega) (s-r*s))

/-- For a collision, the first term of the earlier block cannot exceed
the sum of the next reciprocal power and the first term of the later block. -/
theorem balance {u v m r j k s t : ℕ} (vu : v < u) (mp : 0 < m) (r1 : r ≤ 1)
    (ja : Adm2 u v j k) (sa : Adm2 u v s t) (js : j < s)
    (fr : Int.fract (T u v m r j k)=Int.fract (T u v m r s t)) :
    (((u*j-v:ℕ):ℚ)^m)⁻¹ ≤ (((u*(j+1)-v:ℕ):ℚ)^m)⁻¹ + (((u*s-v:ℕ):ℚ)^m)⁻¹ := by
  have eq := abs_eq vu mp r1 ja sa js fr
  obtain ⟨jp,jk,_⟩ := ja
  obtain ⟨sp,st,_⟩ := sa
  have first := head (j:=j) (q:=j-r*j) vu mp (by omega : 0 < k+1-j)
  have last := (block_size (sign:=s-r*s) vu mp sp (by omega : 0 < t+1-s)).2.1
  linarith only [eq,first,last]

private theorem strict_bernoulli (x : ℚ) (xp : 0 < x) (k : ℕ) :
    1+(k+2:ℚ)*x < (1+x)^(k+2) := by
  induction k with
  | zero => norm_num; nlinarith only [sq_pos_of_pos xp]
  | succ n ih =>
    have h := mul_lt_mul_of_pos_right ih (by linarith : 0 < 1+x)
    rw [pow_succ (1+x) (n+2)]
    push_cast
    nlinarith only [h,mul_nonneg (show 0 ≤ (n:ℚ)+2 by positivity) (sq_nonneg x)]

/-- With no parity or coprimality assumptions, a power at least two
must lie strictly below the earlier starting denominator measured in steps. -/
theorem original {u v m r j k s t : ℕ} (vu : v < u) (mp : 2 ≤ m) (r1 : r ≤ 1)
    (ja : Adm2 u v j k) (sa : Adm2 u v s t) (js : j < s)
    (fr : Int.fract (T u v m r j k)=Int.fract (T u v m r s t)) :
    (u*(j+1)-v)^m ≤ 2*(u*j-v)^m ∧ m*u < u*j-v ∧ m < j := by
  have bal := balance vu (by omega) r1 ja sa js fr
  have jp := ja.1
  have uj := Nat.le_mul_of_pos_right u jp
  let X : ℚ := (u*j-v:ℕ)
  let Y : ℚ := (u*(j+1)-v:ℕ)
  let Z : ℚ := (u*s-v:ℕ)
  have x : 0 < X := by dsimp [X];exact_mod_cast (show 0 < u*j-v by omega)
  have up : (0:ℚ)<u := by exact_mod_cast (show 0 < u by omega)
  have next : Y=X+u := by dsimp [Y,X];exact_mod_cast (show u*(j+1)-v=(u*j-v)+u by rw [Nat.mul_succ];omega)
  have y : 0 < Y := next ▸ (by positivity)
  have yz : Y ≤ Z := by
    dsimp [Y,Z]
    exact_mod_cast Nat.sub_le_sub_right (Nat.mul_le_mul_left u js) v
  have z : 0 < Z := y.trans_le yz
  have zsmall : (Z^m)⁻¹ ≤ (Y^m)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).2 (pow_le_pow_left₀ y.le yz _)
  change (X^m)⁻¹ ≤ (Y^m)⁻¹+(Z^m)⁻¹ at bal
  have doubled : (X^m)⁻¹ ≤ 2*(Y^m)⁻¹ := by linarith only [bal,zsmall]
  rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at doubled
  have ratio : (1+(u:ℚ)/X)^m ≤ 2 := by
    rw [show 1+(u:ℚ)/X=Y/X by rw [next];field_simp,div_pow]
    exact (div_le_iff₀ (by positivity)).mpr doubled
  have expansion := strict_bernoulli ((u:ℚ)/X) (by positivity) (m-2)
  rw [show m-2+2=m by omega] at expansion
  have cast : ((m-2:ℕ):ℚ)+2=m := by exact_mod_cast (show m-2+2=m by omega)
  rw [cast] at expansion
  have linear : (m:ℚ)*((u:ℚ)/X) < 1 := by linarith only [expansion,ratio]
  rw [←mul_div_assoc,div_lt_iff₀ x,one_mul] at linear
  dsimp [X] at linear
  dsimp [X,Y] at doubled
  have small : m*u < u*j-v := by exact_mod_cast linear
  refine ⟨by exact_mod_cast doubled,small,?_⟩
  by_contra! bad
  have large := Nat.mul_le_mul_right u bad
  rw [Nat.mul_comm j u] at large;omega

#print axioms balance
#print axioms original
#print axioms reset_witness

private theorem spacing_bound {X Y Z : ℚ} {m : ℕ} (x : 0<X) (xy : X<Y) (xz : X<Z)
    (balance : (X^m)⁻¹ ≤ (Y^m)⁻¹+(Z^m)⁻¹) (mp : 0 < m) :
    (m:ℚ)^2*(Y-X)*(Z-X) ≤ X^2 ∧ (2 ≤ m → (m:ℚ)^2*(Y-X)*(Z-X) < X^2) := by
  let D := (Y-X)/X
  let E := (Z-X)/X
  let A := (1+D)^m
  let B := (1+E)^m
  have d : 0<D := div_pos (sub_pos.mpr xy) x
  have e : 0<E := div_pos (sub_pos.mpr xz) x
  have y := x.trans xy
  have z := x.trans xz
  have a : A=(Y/X)^m := by dsimp [A,D];congr 1;field_simp;ring
  have b : B=(Z/X)^m := by dsimp [B,E];congr 1;field_simp;ring
  have ap : 0<A := a ▸ pow_pos (div_pos y x) _
  have bp : 0<B := b ▸ pow_pos (div_pos z x) _
  have inverse : (1:ℚ) ≤ A⁻¹+B⁻¹ := by
    rw [a,b,div_pow,div_pow,inv_div,inv_div]
    have lhs := mul_le_mul_of_nonneg_left balance (pow_pos x m).le
    simpa [mul_add,←div_eq_mul_inv,(pow_pos x m).ne'] using lhs
  have folded : (A-1)*(B-1) ≤ 1 := by
    field_simp at inverse
    nlinarith only [inverse]
  have left : (m:ℚ)*D ≤ A-1 := by
    have := one_add_mul_le_pow (show -2 ≤ D by linarith) m
    dsimp [A];linarith
  have right : (m:ℚ)*E ≤ B-1 := by
    have := one_add_mul_le_pow (show -2 ≤ E by linarith) m
    dsimp [B];linarith
  have pos : 0<(m:ℚ)*E := by positivity
  have factor : (m:ℚ)^2*(Y-X)*(Z-X)/X^2=(m*D)*(m*E) := by dsimp [D,E];ring
  constructor
  · apply (div_le_one (sq_pos_of_pos x)).mp
    rw [factor]
    exact (mul_le_mul left right pos.le (le_trans (by positivity) left)).trans folded
  · intro two
    apply (div_lt_one (sq_pos_of_pos x)).mp
    rw [factor]
    have strong := strict_bernoulli D d (m-2)
    rw [show m-2+2=m by omega,show ((m-2:ℕ):ℚ)+2=m by exact_mod_cast (show m-2+2=m by omega)] at strong
    have lt : (m:ℚ)*D < A-1 := by dsimp [A];linarith only [strong]
    exact ((mul_lt_mul_of_pos_right lt pos).trans_le
      (mul_le_mul_of_nonneg_left right (le_trans (by positivity) left))).trans_le folded

/-- A bound for the separation of the starts which does not depend on
either right endpoint, on the parity of the step, or on coprimality. -/
theorem spacing {u v m r j k s t : ℕ} (vu : v<u) (mp : 0 < m) (r1 : r≤1)
    (ja : Adm2 u v j k) (sa : Adm2 u v s t) (js : j<s)
    (fr : Int.fract (T u v m r j k)=Int.fract (T u v m r s t)) :
    m^2*u^2*(s-j) ≤ (u*j-v)^2 ∧ m^2*(s-j) ≤ j^2 ∧ (2 ≤ m → m^2*(s-j) < j^2) := by
  have bal := balance vu mp r1 ja sa js fr
  have up : 0<u := by omega
  have uj := Nat.le_mul_of_pos_right u ja.1
  have us := Nat.mul_lt_mul_of_pos_left js up
  let X : ℚ := (u*j-v:ℕ)
  let Y : ℚ := (u*(j+1)-v:ℕ)
  let Z : ℚ := (u*s-v:ℕ)
  have x : 0<X := by dsimp [X];exact_mod_cast (show 0<u*j-v by omega)
  have xy : X<Y := by dsimp [X,Y];exact_mod_cast (show u*j-v<u*(j+1)-v by rw [Nat.mul_succ];omega)
  have xz : X<Z := by dsimp [X,Z];exact_mod_cast (show u*j-v<u*s-v by omega)
  have y : Y-X=u := by
    apply sub_eq_iff_eq_add.mpr;dsimp [X,Y]
    exact_mod_cast (show u*(j+1)-v=u+(u*j-v) by rw [Nat.mul_succ];omega)
  have z : Z-X=(u:ℚ)*(s-j:ℕ) := by
    apply sub_eq_iff_eq_add.mpr;dsimp [X,Z]
    exact_mod_cast (show u*s-v=u*(s-j)+(u*j-v) by rw [Nat.mul_sub];omega)
  have ⟨bound,strict⟩ := spacing_bound x xy xz bal mp
  rw [y,z] at bound strict
  have rearr : (m:ℚ)^2*u*((u:ℚ)*(s-j:ℕ))=m^2*u^2*(s-j:ℕ) := by ring
  rw [rearr] at bound strict
  dsimp [X] at bound strict
  have cap : (u*j-v)^2 ≤ u^2*j^2 := by rw [←mul_pow];exact Nat.pow_le_pow_left (Nat.sub_le ..) 2
  have apos : 0<u^2 := by positivity
  have h : m^2*u^2*(s-j) ≤ (u*j-v)^2 := by exact_mod_cast bound
  refine ⟨h,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ apos
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h.trans cap
  · intro big
    have h' : m^2*u^2*(s-j) < (u*j-v)^2 := by exact_mod_cast strict big
    apply Nat.lt_of_mul_lt_mul_left (a:=u^2)
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h'.trans_le cap

#print axioms spacing
end OMA.AlternatingExponent262136

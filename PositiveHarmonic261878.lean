import PositiveSunSource261878

/-! Positive reciprocal-power sums: step and exponent bounds for a
collision, independently of the two endpoints. -/
namespace OMA.PositiveHarmonic261878
open Finset OMA.S_oeis_a261878

def block (x u : ℚ) (m h : ℕ) : ℚ := ∑ i∈range h, ((x+u*i)^m)⁻¹

abbrev start (u v j : ℕ) : ℚ := (u:ℚ)*j-v

theorem at_start {u v m j k : ℕ} (jk : j ≤ k) : S u v m j k = block (start u v j) u m (k+1-j) := by
  unfold S block
  symm
  refine sum_bij (fun i _=>j+i) ?_ ?_ ?_ ?_
  · intro i hi;have := mem_range.mp hi;exact mem_Icc.mpr (by omega)
  · intro i hi l hl e;omega
  · intro i hi;obtain ⟨lo,high⟩ := mem_Icc.mp hi
    exact ⟨i-j,mem_range.mpr (by omega),by omega⟩
  · intro i _;rw [one_div];congr 2;dsimp [start];push_cast;ring

private theorem step {x u : ℚ} {m : ℕ} (xp : 0 < x) (up : 0 < u) :
    (m:ℚ)*u*((x+u)^(m+1))⁻¹ ≤ (x^m)⁻¹-((x+u)^m)⁻¹ := by
  have y : 0 < x+u := by positivity
  have du : 0 < u/x := div_pos up xp
  have bern := one_add_mul_le_pow (show -2 ≤ u/x by linarith) m
  rw [show 1+u/x=(x+u)/x by field_simp,div_pow] at bern
  have small : u/(x+u) ≤ u/x := div_le_div_of_nonneg_left up.le xp (by linarith)
  have bound : 1+(m:ℚ)*(u/(x+u)) ≤ (x+u)^m/x^m := by
    linarith only [bern, mul_le_mul_of_nonneg_left small (Nat.cast_nonneg m : (0:ℚ) ≤ m)]
  have scaled := (div_le_div_iff_of_pos_right (pow_pos y m)).mpr bound
  calc
    _ = (1+m*(u/(x+u)))/(x+u)^m-1/(x+u)^m := by rw [pow_succ];field_simp;ring
    _ ≤ ((x+u)^m/x^m)/(x+u)^m-1/(x+u)^m := sub_le_sub_right scaled _
    _ = _ := by field_simp

/-- A finite upper bound on the tail after denominator x, sharpened
by keeping the terminal summand of the antiderivative. -/
theorem tail {x u : ℚ} (xp : 0 < x) (up : 0 < u) (m h : ℕ) :
    (m:ℚ)*u*block (x+u) u (m+1) h ≤ (x^m)⁻¹-((x+u*h)^m)⁻¹ := by
  induction h with
  | zero => simp [block]
  | succ h ih =>
    have at_h : 0 < x+u*h := by positivity
    have last := step (m:=m) at_h up
    have id : x+u*h+u=x+u*(h+1) := by ring
    have b : block (x+u) u (m+1) (h+1) = block (x+u) u (m+1) h+((x+u*h+u)^(m+1))⁻¹ := by
      unfold block; rw [sum_range_succ];ring_nf
    rw [b,mul_add,Nat.cast_succ,←id]
    linarith only [ih,last]

private theorem positive {x u : ℚ} {m h : ℕ} (xp : 0 < x) (up : 0 < u) (hp : 0 < h) :
    0 < block x u m h := by
  apply Finset.sum_pos
  · intro i _;apply inv_pos.mpr; positivity
  · exact nonempty_range_iff.mpr hp.ne'

private theorem decreasing {x y u : ℚ} {m h : ℕ} (xp : 0 < x) (xy : x < y) (up : 0 < u)
    (mp : 0 < m) (hp : 0 < h) : block y u m h < block x u m h := by
  apply Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hp.ne')
  intro i _
  have xi : 0 < x+u*i := by positivity
  have cmp : x+u*i < y+u*i := by linarith only [xy]
  have yi := xi.trans cmp
  apply (inv_lt_inv₀ (pow_pos yi m) (pow_pos xi m)).2
  exact pow_lt_pow_left₀ cmp xi.le mp.ne'

private theorem first {x u : ℚ} {m h : ℕ} (xp : 0 < x) (up : 0 < u) (hp : 0 < h) :
    (x^m)⁻¹ ≤ block x u m h := by
  have hi := single_le_sum (s:=range h) (f:=fun i : ℕ=>((x+u*i)^m)⁻¹)
    (fun i _=>by positivity) (mem_range.mpr hp)
  simpa [block] using hi

private theorem above_two {x u : ℚ} {m h : ℕ} (x2 : 2 ≤ x) (u1 : 1 ≤ u) (m2 : 2 ≤ m) :
    block x u m h < 1 := by
  have cmp : block x u m h ≤ block 2 1 2 h := by
    apply sum_le_sum
    intro i _
    have base : 2+1*(i:ℚ) ≤ x+u*i := by
      linarith only [x2,mul_le_mul_of_nonneg_right u1 (Nat.cast_nonneg i : (0:ℚ) ≤ i)]
    have ip : 0 ≤ (i:ℚ) := by positivity
    have lo : 1 ≤ x+u*i := by linarith only [base,ip]
    apply (inv_le_inv₀ (pow_pos (by linarith : 0 < x+u*i) m) (by positivity)).2
    exact (pow_le_pow_left₀ (by positivity) base 2).trans (pow_le_pow_right₀ lo m2)
  have cap := tail (x:=1) (u:=1) (by decide) (by decide) 1 h
  norm_num at cap
  have pos : 0 < ((1:ℚ)+h)⁻¹ := by positivity
  linarith only [cmp,cap,pos]

private theorem wide {x u : ℚ} {m h : ℕ} (x2 : 2 ≤ x) (u1 : 1 ≤ u) (hm : 0 < m)
    (size : (h:ℚ) ≤ u) : block x u m h < 1 := by
  have cap {b : ℚ} (hb : 1 ≤ b) : (b^m)⁻¹ ≤ b⁻¹ :=
    (inv_le_inv₀ (pow_pos (by linarith) _) (by linarith)).2 (le_self_pow₀ hb hm.ne')
  have up : 0 < u := by linarith
  have xp : 0 < x := by linarith
  have a : (x^m)⁻¹ ≤ 1/2 := (cap (by linarith)).trans
    (by rw [one_div];exact (inv_le_inv₀ xp (by norm_num)).2 x2)
  rcases h with _|h
  · simp [block]
  rcases h with _|h
  · simpa [block] using a.trans_lt (by norm_num : (1:ℚ)/2 < 1)
  change ((h+1+1:ℕ):ℚ) ≤ u at size
  push_cast at size
  have b : ((x+u)^m)⁻¹ < u⁻¹ := (cap (by linarith)).trans_lt
    ((inv_lt_inv₀ (by positivity) up).2 (by linarith))
  have rest : (∑ i∈range h, ((x+u*((i:ℚ)+2))^m)⁻¹) ≤ (h:ℚ)/(2*u) := by
    have term (i : ℕ) : ((x+u*((i:ℚ)+2))^m)⁻¹ ≤ (2*u)⁻¹ := by
      have lt : 2*u ≤ x+u*((i:ℚ)+2) := by nlinarith only [xp,mul_nonneg up.le (Nat.cast_nonneg i : (0:ℚ) ≤ i)]
      exact (cap (by linarith)).trans ((inv_le_inv₀ (by positivity) (by positivity)).2 lt)
    simpa [div_eq_mul_inv] using sum_le_sum (s:=range h) (fun i _=>term i)
  have expand : block x u m (h+1+1) = (x^m)⁻¹+((x+u)^m)⁻¹+
      ∑ i∈range h, ((x+u*((i:ℚ)+2))^m)⁻¹ := by
    unfold block
    rw [sum_range_succ',sum_range_succ'];push_cast;simp;ring_nf
  have tailcap : u⁻¹+(h:ℚ)/(2*u) ≤ 1/2 := by
    field_simp
    linarith only [size]
  rw [expand]
  linarith only [a,b,rest,tailcap]

def Admissible (u v j k : ℕ) := 1 ≤ j ∧ j ≤ k ∧ (1 < k ∧ u-v=1 → 1 < j)

private theorem start_pos {u v j : ℕ} (vu : v < u) (jp : 0 < j) : 0 < start u v j := by
  have lo := Nat.le_mul_of_pos_right u jp
  dsimp [start];apply sub_pos.mpr;exact_mod_cast vu.trans_le lo

private theorem start_lt {u v j s : ℕ} (vu : v < u) (js : j < s) : start u v j < start u v s := by
  dsimp [start]
  apply sub_lt_sub_right
  exact_mod_cast Nat.mul_lt_mul_of_pos_left js (by omega : 0 < u)

private theorem start_cases {u v j k : ℕ} (vu : v < u) (ja : Admissible u v j k) :
    2 ≤ start u v j ∨ (j=1 ∧ k=1 ∧ u-v=1) := by
  obtain ⟨jp,jk,ad⟩ := ja
  by_cases big : v+2 ≤ u*j
  · left;dsimp [start];have : (v:ℚ)+2 ≤ u*j := by exact_mod_cast big
    linarith
  have uj := Nat.le_mul_of_pos_right u jp
  have je : j=1 := by
    by_contra! ne
    have large := Nat.mul_le_mul_left u (by omega : 2 ≤ j)
    rw [Nat.mul_two] at large;omega
  subst j
  simp only [Nat.mul_one] at big
  have uv : u-v=1 := by omega
  exact Or.inr ⟨rfl,by by_contra! notOne; exact (by have := ad ⟨by omega,uv⟩;omega),uv⟩

private theorem equal_or_unit {u v m n j k s t : ℕ} (vu : v < u) (mp : 0 < m)
    (ja : Admissible u v j k) (sa : Admissible u v s t) (order : j ≤ s) (diff : (j,k)≠(s,t))
    (kn : k ≤ n) (tn : t ≤ n) (condition : 2 ≤ m ∨ n-j < u)
    (fr : Int.fract (S u v m j k)=Int.fract (S u v m s t)) : S u v m j k=S u v m s t := by
  have jp := ja.1;have jk := ja.2.1;have sp := sa.1;have st := sa.2.1
  have u1 : (1:ℚ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  have small {i l : ℕ} (ji : j ≤ i) (ip : 0 < i) (il : i ≤ l) (ln : l ≤ n) (x2:2 ≤ start u v i) :
      0 < S u v m i l ∧ S u v m i l < 1 := by
    rw [at_start il]
    refine ⟨positive (start_pos vu ip) (by linarith) (by omega),?_⟩
    rcases condition with m2|su
    · exact above_two x2 u1 m2
    · exact wide x2 u1 mp (by exact_mod_cast (show l+1-i ≤ u by omega))
  rcases start_cases vu ja with x2|⟨rfl,rfl,uv⟩
  · have y2 : 2 ≤ start u v s := x2.trans (by rcases eq_or_lt_of_le order with rfl|lt;exact le_refl _;exact (start_lt vu lt).le)
    have a := small (le_refl _) jp jk kn x2
    have b := small order sp st tn y2
    obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp fr
    have lo : (-1:ℤ) < z := by exact_mod_cast (show (-1:ℚ) < z by linarith only [hz,a.1,b.2])
    have hi : z < (1:ℤ) := by exact_mod_cast (show (z:ℚ) < 1 by linarith only [hz,b.1,a.2])
    have zz : z=0 := by omega
    exact sub_eq_zero.mp (by simpa [zz] using hz)
  · have ve : u=v+1 := by omega
    have one : S u v m 1 1=1 := by simp [S,ve]
    rw [one,Int.fract_one] at fr
    rcases start_cases vu sa with y2|⟨es,et,_⟩
    · have b := small order sp st tn y2
      obtain ⟨z,eq⟩ := Int.fract_eq_zero_iff.mp fr.symm
      rw [←eq] at b
      have lo : (0:ℤ) < z := by exact_mod_cast b.1
      have hi : z < (1:ℤ) := by exact_mod_cast b.2
      omega
    · exact False.elim (diff (by simp [es,et]))

private theorem right_strict {u v m j k t : ℕ} (vu : v < u) (jp : 0 < j) (jk : j ≤ k) (kt : k < t) :
    S u v m j k < S u v m j t := by
  apply sum_lt_sum_of_subset (i:=t)
  · exact Icc_subset_Icc_right kt.le
  · exact mem_Icc.mpr ⟨by omega,le_refl _⟩
  · simp;omega
  · exact one_div_pos.mpr (pow_pos (start_pos vu (by omega)) m)
  · intro i hi _
    exact (one_div_pos.mpr (pow_pos (start_pos vu (by have := (mem_Icc.mp hi).1;omega)) m)).le

private theorem diff_start {u v m j k s t : ℕ} (vu : v < u) (ja : Admissible u v j k)
    (sa : Admissible u v s t) (js : j ≤ s) (ne : (j,k)≠(s,t))
    (eq : S u v m j k=S u v m s t) : j < s := by
  apply lt_of_le_of_ne js
  rintro rfl
  have kt : k≠t := fun e => ne (by rw [e])
  rcases lt_or_gt_of_ne kt with less|more
  · exact (right_strict vu ja.1 ja.2.1 less).ne eq
  · exact (right_strict vu sa.1 sa.2.1 more).ne eq.symm

/-- Without any coprimality requirement, a collision
at a power m≥2 forces the earlier starting denominator to exceed (m−1)u. -/
theorem exponent {u v m j k s t : ℕ} (vu : v < u) (m2 : 2 ≤ m)
    (ja : Admissible u v j k) (sa : Admissible u v s t) (order : j ≤ s) (diff : (j,k)≠(s,t))
    (fr : Int.fract (S u v m j k)=Int.fract (S u v m s t)) :
    j < s ∧ (m-1)*u < u*j-v ∧ m ≤ j := by
  have eq := equal_or_unit vu (by omega) ja sa order diff (le_max_left k t) (le_max_right k t) (Or.inl m2) fr
  have js := diff_start vu ja sa order diff eq
  have jp := ja.1;have jk := ja.2.1;have sp := sa.1;have st := sa.2.1
  have up : 0 < (u:ℚ) := by exact_mod_cast (show 0 < u by omega)
  have x := start_pos vu jp
  let X := start u v j
  let h := t+1-(j+1)
  have x0 : 0 < X := x
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  have low := first (m:=l+1) x up (by omega : 0 < k+1-j)
  rw [←at_start jk,eq] at low
  have contain : S u v (l+1) s t ≤ S u v (l+1) (j+1) t := by
    apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left js)
    intro i hi _
    exact (one_div_pos.mpr (pow_pos (start_pos vu (by have := (mem_Icc.mp hi).1;omega)) _)).le
  rw [at_start (show j+1 ≤ t by omega)] at contain
  have next : start u v (j+1)=X+u := by dsimp [start,X];push_cast;ring
  rw [next] at contain
  change (X^(l+1))⁻¹ ≤ _ at low
  have cap := tail x0 up l h
  have rp : 0 < ((X+u*h)^l)⁻¹ := by positivity
  have lower := mul_le_mul_of_nonneg_left (low.trans contain) (show (0:ℚ) ≤ l*u by positivity)
  change (l:ℚ)*u*(X^(l+1))⁻¹ ≤ (l:ℚ)*u*block (X+u) u (l+1) h at lower
  have less : (l:ℚ)*u*(X^(l+1))⁻¹ < (X^l)⁻¹ := by linarith only [lower,cap,rp]
  rw [←div_eq_mul_inv,←one_div,div_lt_div_iff₀ (pow_pos x0 _) (pow_pos x0 _),one_mul,pow_succ] at less
  have lu : (l:ℚ)*u < X := (mul_lt_mul_iff_left₀ (pow_pos x0 l)).1 (by simpa [mul_comm,mul_left_comm,mul_assoc] using less)
  have prod := Nat.le_mul_of_pos_right u jp
  have ex : X=((u*j-v:ℕ):ℚ) := by simp [X,start,Nat.cast_sub (vu.le.trans prod)]
  rw [ex] at lu
  have ans : l*u < u*j-v := by exact_mod_cast lu
  refine ⟨js,by simpa using ans,?_⟩
  by_contra! bad
  have contrary := Nat.mul_le_mul_left u (show j ≤ l by omega)
  rw [Nat.mul_comm u l] at contrary;omega

section Residues

/-- A positive reciprocal-power sum can be represented over integers by
unit denominator b, with c times its numerator congruent to card·b. -/
private theorem residue {u : ℕ} {c : ZMod u} (unit : IsUnit c) (D : ℕ→ℕ) (I : Finset ℕ)
    (pos : ∀i∈I,0 < D i) (flat : ∀i∈I,(D i:ZMod u)=c) :
    ∃ a b : ℕ, 0 < b ∧ IsUnit (b:ZMod u) ∧ (∑i∈I,((D i:ℚ))⁻¹)=(a:ℚ)/b ∧
      (a:ZMod u)*c=I.card*b := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0,1,by decide,by simp,by simp,by simp⟩
  | @insert i I ni ih =>
    obtain ⟨a,b,bp,bu,rat,mod⟩ := ih (fun i hi=>pos i (mem_insert_of_mem hi)) (fun i hi=>flat i (mem_insert_of_mem hi))
    have dp := pos i (mem_insert_self i I)
    have di := flat i (mem_insert_self i I)
    refine ⟨a*D i+b,b*D i,Nat.mul_pos bp dp,?_,?_,?_⟩
    · push_cast;rw [di];exact bu.mul unit
    · rw [sum_insert ni,rat];push_cast;field_simp;ring
    · rw [card_insert_of_notMem ni];push_cast;rw [di];linear_combination c*mod

private theorem lengths {u v m j k s t : ℕ} (vu : v < u) (cop : u.Coprime v)
    (jp : 0 < j) (sp : 0 < s) (eq : S u v m j k=S u v m s t) :
    ((k+1-j:ℕ):ZMod u)=((t+1-s:ℕ):ZMod u) := by
  let c : ZMod u := (-(v:ZMod u))^m
  let D := fun i => (u*i-v)^m
  have unit : IsUnit c := ((ZMod.isUnit_iff_coprime ..).mpr cop.symm).neg.pow m
  have piece {i l : ℕ} (ip : 0 < i) : ∃ a b : ℕ, 0 < b ∧ IsUnit (b:ZMod u) ∧ S u v m i l=(a:ℚ)/b ∧
      (a:ZMod u)*c=(l+1-i:ℕ)*b := by
    have natCast {n : ℕ} (np : 0 < n) : ((u*n-v:ℕ):ℚ)=start u v n := by
      simp [start,Nat.cast_sub (vu.le.trans (Nat.le_mul_of_pos_right u np))]
    have lem := residue unit D (Icc i l) (by
      intro n hn;apply pow_pos; exact Nat.sub_pos_of_lt (vu.trans_le (Nat.le_mul_of_pos_right _ (ip.trans_le (mem_Icc.mp hn).1)))) (by
      intro n hn;dsimp [D,c];push_cast [Nat.cast_sub (vu.le.trans (Nat.le_mul_of_pos_right _ (ip.trans_le (mem_Icc.mp hn).1)))];simp)
    obtain ⟨a,b,bp,bu,rat,mod⟩ := lem
    refine ⟨a,b,bp,bu,?_,by simpa using mod⟩
    rw [←rat];apply sum_congr rfl
    intro n hn;dsimp [D];rw [Nat.cast_pow,natCast (ip.trans_le (mem_Icc.mp hn).1),one_div]
  obtain ⟨a,b,bp,bu,rat,A⟩ := piece (l:=k) jp
  obtain ⟨d,e,ep,eu,rat',B⟩ := piece (l:=t) sp
  have cross : a*e=d*b := by exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp (rat.symm.trans (eq.trans rat'))
  have z : (a:ZMod u)*e=d*b := by exact_mod_cast congrArg (fun q:ℕ=>(q:ZMod u)) cross
  apply (bu.mul eu).mul_right_cancel
  linear_combination -(e:ZMod u)*A + (b:ZMod u)*B + c*z

end Residues

private theorem longer {u v m j k s t : ℕ} (vu : v < u) (cop : u.Coprime v) (mp : 0 < m)
    (ja : Admissible u v j k) (sa : Admissible u v s t) (js : j < s)
    (eq : S u v m j k=S u v m s t) :
    k+1-j < t+1-s ∧ u ∣ (t+1-s)-(k+1-j) := by
  have jp := ja.1;have jk := ja.2.1;have sp := sa.1;have st := sa.2.1
  have md := (ZMod.natCast_eq_natCast_iff ..).mp (lengths vu cop jp sp eq)
  have lt : k+1-j < t+1-s := by
    by_contra! le
    have up : (0:ℚ) < u := by exact_mod_cast (show 0 < u by omega)
    have fixed := decreasing (m:=m) (start_pos vu jp) (start_lt vu js) up mp (by omega : 0 < k+1-j)
    have incl : block (start u v s) u m (t+1-s) ≤ block (start u v s) u m (k+1-j) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono le)
      intro i _ _;have x := start_pos vu sp;positivity
    rw [at_start jk,at_start st] at eq
    exact (incl.trans_lt fixed).ne eq.symm
  exact ⟨lt,(Nat.modEq_iff_dvd' lt.le).mp md⟩

/-- The later block must be longer by a positive multiple of the step
when the exponent is at least two. -/
theorem lengths_of_collision {u v m j k s t : ℕ} (vu : v < u) (cop : u.Coprime v) (m2 : 2 ≤ m)
    (ja : Admissible u v j k) (sa : Admissible u v s t) (order : j ≤ s) (diff : (j,k)≠(s,t))
    (fr : Int.fract (S u v m j k)=Int.fract (S u v m s t)) :
    k+1-j < t+1-s ∧ u ∣ (t+1-s)-(k+1-j) := by
  have eq := equal_or_unit vu (by omega) ja sa order diff (le_max_left k t) (le_max_right k t) (Or.inl m2) fr
  exact longer vu cop (by omega) ja sa (diff_start vu ja sa order diff eq) eq

/-- The finite parameter box for the exact original fractional-part
question with no initial bound on u, v, or m. -/
theorem finite_parameters {u v m n j k s t : ℕ} (vu : v < u) (cop : u.Coprime v) (mp : 0 < m)
    (ja : Admissible u v j k) (sa : Admissible u v s t) (order : j ≤ s) (diff : (j,k)≠(s,t))
    (kn : k ≤ n) (tn : t ≤ n) (fr : Int.fract (S u v m j k)=Int.fract (S u v m s t)) :
    u ≤ n-j ∧ m ≤ j ∧ (2 ≤ m → u ≤ t-s) := by
  have jp := ja.1;have jk := ja.2.1;have sp := sa.1;have st := sa.2.1
  have width (eq : S u v m j k=S u v m s t) : u ≤ t-s := by
    have ⟨lt,dv⟩ := longer vu cop mp ja sa (diff_start vu ja sa order diff eq) eq
    have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv
    omega
  constructor
  · by_contra! wide
    have eq := equal_or_unit vu mp ja sa order diff kn tn (Or.inr wide) fr
    have := width eq;omega
  constructor
  · by_cases m2 : 2 ≤ m
    · exact (exponent vu m2 ja sa order diff fr).2.2
    · omega
  · intro m2;exact width (equal_or_unit vu mp ja sa order diff kn tn (Or.inl m2) fr)

#print axioms exponent
#print axioms lengths_of_collision
#print axioms finite_parameters

end OMA.PositiveHarmonic261878

import Mathlib

/-! Modular and monotonic restrictions on part (ii) of A262136. -/
namespace OMA.AlternatingProgression262136
open Nat Finset

def alt {R : Type*} [Ring R] (f : ℕ → R) (h : ℕ) : R :=
  ∑ i∈range h, (-1:R)^i*f i

private theorem alt_constant_even {R : Type*} [Ring R] (x : R) (h : ℕ) :
    alt (fun _=>x) (2*h)=0 := by
  induction h with
  | zero => simp [alt]
  | succ h ih =>
    have ev : Even (2*h) := ⟨h,by omega⟩
    have ho : Odd (2*h+1) := ⟨h,rfl⟩
    rw [show 2*(h+1)=2*h+1+1 by omega]
    simp only [alt,Finset.sum_range_succ,ev.neg_pow,ho.neg_pow,one_pow,one_mul,neg_mul,add_neg_cancel_right]
    exact ih

private theorem alt_constant_odd {R : Type*} [Ring R] (x : R) (h : ℕ) :
    alt (fun _=>x) (2*h+1)=x := by
  have ev : Even (2*h) := ⟨h,by omega⟩
  have zero := alt_constant_even x h
  unfold alt at zero ⊢
  rw [sum_range_succ,zero,ev.neg_pow,one_pow,one_mul,zero_add]

private theorem cast_sum {α ι : Type*} [DivisionRing α] (s : Finset ι) (f : ι→ℚ)
    (units : ∀ i∈s, ((f i).den:α)≠0) :
    (((∑ i∈s,f i).den:ℕ):α)≠0 ∧ ((∑ i∈s,f i : ℚ):α)=∑ i∈s,(f i:α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s is ih =>
    have ai := units i (mem_insert_self ..)
    obtain ⟨as_,cast⟩ := ih (fun j hj=>units j (mem_insert_of_mem hj))
    rw [sum_insert is,sum_insert is]
    refine ⟨?_, (Rat.cast_add_of_ne_zero ai as_).trans (by rw [cast])⟩
    rintro bad
    obtain ⟨k,hk⟩ := Rat.add_den_dvd (f i) (∑j∈s,f j)
    have e := congrArg (fun n:ℕ=>(n:α)) hk
    push_cast at e
    rw [bad,zero_mul] at e
    exact (mul_ne_zero ai as_) e

def block (u v power start length sign : ℕ) : ℚ :=
  ∑ i∈range length, (-1:ℚ)^(sign+i)/((u*(start+i)-v:ℕ):ℚ)^power

private theorem block_mod {p u v power start length sign : ℕ} [Fact p.Prime]
    (pu : p∣u) (pv : ¬p∣v) (vu : v<u) (j : 0<start) :
    ((block u v power start length sign : ℚ):ZMod p) =
      (-1:ZMod p)^sign*alt (fun _=>((-(v:ZMod p))^power)⁻¹) length := by
  let D := fun i => (u*(start+i)-v)^power
  let X := fun i => (-1:ℤ)^(sign+i)
  let f := fun i=>mkRat (X i) (D i)
  have castD (i : ℕ) : (D i:ZMod p)=(-(v:ZMod p))^power := by
    have hu : (u:ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr pu
    have sub : v≤u*(start+i) := vu.le.trans (Nat.le_mul_of_pos_right _ (by omega))
    simp only [D,Nat.cast_pow,Nat.cast_sub sub,Nat.cast_mul,hu,zero_mul,zero_sub]
  have unit (i : ℕ) : (D i:ZMod p)≠0 := by
    rw [castD]
    exact pow_ne_zero _ (neg_ne_zero.mpr (fun zero=>pv ((ZMod.natCast_eq_zero_iff ..).mp zero)))
  have unitF (i : ℕ) (_ : i∈range length) : ((f i).den:ZMod p)≠0 := by
    have dv : (f i).den∣D i := by
      change (mkRat (X i) (D i)).den∣D i
      rw [Rat.mkRat_eq_divInt]
      exact_mod_cast Rat.den_dvd (X i) (D i:ℤ)
    obtain ⟨k,hk⟩ := dv
    intro zero
    have z := congrArg (fun n:ℕ=>(n:ZMod p)) hk
    push_cast at z
    rw [zero,zero_mul] at z
    exact unit i z
  have eq : block u v power start length sign=∑ i∈range length,f i := by
    apply sum_congr rfl
    intros
    simp [f,X,D,Rat.mkRat_eq_div]
  rw [eq,(cast_sum (α:=ZMod p) (range length) f unitF).2,alt,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [show f i=mkRat (X i) (D i) by rfl,Rat.cast_mkRat_of_ne_zero (X i) (unit i),castD]
  simp [X,pow_add,div_eq_mul_inv,mul_assoc]

/-- If the step exceeds one, alternating blocks of different length parity
cannot be equal, even when the signs have been normalized at each start. -/
theorem mixed_parity {u v power j s h k e f : ℕ} (u1 : 1<u) (vu : v<u)
    (cop : u.Coprime v) (jp : 0<j) (sp : 0<s) (he : Even h) (ko : Odd k) :
    block u v power j h e ≠ block u v power s k f := by
  intro eq
  obtain ⟨p,pp,pu⟩ := Nat.exists_prime_and_dvd (show u≠1 by omega)
  let : Fact p.Prime := ⟨pp⟩
  have pv : ¬p∣v := by
    intro d
    have a := Nat.dvd_gcd pu d
    rw [show u.gcd v=1 from cop] at a
    exact pp.not_dvd_one a
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := ko
  have eh : h=2*a := by omega
  have co := congrArg (fun x:ℚ=>(x:ZMod p)) eq
  rw [block_mod pu pv vu jp,block_mod pu pv vu sp,eh,hb,alt_constant_even,alt_constant_odd,mul_zero] at co
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (inv_ne_zero (pow_ne_zero _ ?_)) co.symm
  exact neg_ne_zero.mpr (fun z=>pv ((ZMod.natCast_eq_zero_iff ..).mp z))

private theorem alt_even_nonneg (f : ℕ→ℚ) (decreasing : Antitone f) (n : ℕ) :
    0≤alt f (2*n) := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    have en : Even (2*n) := ⟨n,by omega⟩
    have on : Odd (2*n+1) := ⟨n,rfl⟩
    have pair := decreasing (Nat.le_succ (2*n))
    unfold alt at ih ⊢
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [sum_range_succ,en.neg_pow,on.neg_pow,one_pow,one_mul,neg_mul]
    linarith only [ih,pair]

theorem alt_pos (f : ℕ→ℚ) (positive : ∀ i, 0<f i) (decreasing : StrictAnti f)
    {n : ℕ} (n0 : 0<n) : 0<alt f n := by
  have before := alt_even_nonneg f decreasing.antitone (n/2)
  have earlier := alt_even_nonneg f decreasing.antitone (n/2-1)
  rcases Nat.even_or_odd n with ev | od
  · let k := n/2-1
    have h : n=2*k+1+1 := by obtain ⟨j,hj⟩:=ev; dsimp [k]; omega
    have ek : Even (2*k) := ⟨k,by omega⟩
    have ok : Odd (2*k+1) := ⟨k,rfl⟩
    have pair := decreasing (Nat.lt_succ_self (2*k))
    change 0≤alt f (2*k) at earlier
    unfold alt at earlier ⊢
    rw [h]
    simp only [sum_range_succ,ek.neg_pow,ok.neg_pow,one_pow,one_mul,neg_mul]
    linarith only [earlier,pair]
  · have h : n=2*(n/2)+1 := by obtain ⟨j,hj⟩:=od; omega
    have ev : Even (2*(n/2)) := ⟨n/2,by omega⟩
    have last := positive (2*(n/2))
    unfold alt at before ⊢
    rw [h]
    rw [sum_range_succ,ev.neg_pow,one_pow,one_mul]
    linarith only [before,last]

private theorem alt_shift (f : ℕ→ℚ) (n : ℕ) :
    alt f (n+1)=f 0-alt (fun i=>f (i+1)) n := by
  unfold alt
  rw [sum_range_succ']
  simp only [pow_succ,pow_zero,one_mul,mul_neg,mul_one,neg_mul,Finset.sum_neg_distrib]
  ring

theorem alt_le_first (f : ℕ→ℚ) (positive : ∀ i, 0<f i) (decreasing : StrictAnti f)
    {n : ℕ} (n0 : 0<n) : alt f n≤f 0 ∧ (1<n → alt f n<f 0) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
  rw [alt_shift]
  have less (kp : 0<k) : 0<alt (fun i=>f (i+1)) k :=
    alt_pos _ (fun i=>positive _) (fun _ _ h=>decreasing (Nat.succ_lt_succ h)) kp
  constructor
  · rcases Nat.eq_zero_or_pos k with h | h
    · simp [h,alt]
    · linarith only [less h]
  · intro h
    linarith only [less (by omega : 0<k)]

theorem block_size {u v power start length sign : ℕ} (vu : v<u) (m : 0<power)
    (j : 0<start) (l : 0<length) :
    0 < |block u v power start length sign| ∧
    |block u v power start length sign| ≤ (((u*start-v:ℕ):ℚ)^power)⁻¹ ∧
    (1 < length → |block u v power start length sign| < (((u*start-v:ℕ):ℚ)^power)⁻¹) := by
  let f := fun i : ℕ => (((u*(start+i)-v:ℕ):ℚ)^power)⁻¹
  have positive (i : ℕ) : 0<((u*(start+i)-v:ℕ):ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt (vu.trans_le (Nat.le_mul_of_pos_right u (by omega)))
  have fpos (i : ℕ) : 0<f i := inv_pos.mpr (pow_pos (positive i) _)
  have ff : StrictAnti f := by
    intro i k ik
    dsimp [f]
    apply (inv_lt_inv₀ (pow_pos (positive k) _) (pow_pos (positive i) _)).2
    have base : u*(start+i)-v < u*(start+k)-v :=
      Nat.sub_lt_sub_right (vu.le.trans (Nat.le_mul_of_pos_right _ (by omega)))
        (Nat.mul_lt_mul_of_pos_left (by omega) (by omega : 0<u))
    exact pow_lt_pow_left₀ (by exact_mod_cast base) (positive i).le m.ne'
  have shape : block u v power start length sign=(-1:ℚ)^sign*alt f length := by
    unfold block alt
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp [f,pow_add,div_eq_mul_inv,mul_assoc]
  have palt := alt_pos f fpos ff l
  have cmp := alt_le_first f fpos ff l
  rw [shape,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos palt]
  simpa [f] using And.intro palt cmp

/-- At admissible starts with denominator at least two, different length
parities also cannot give the same fractional part in a nontrivial step. -/
theorem mixed_fract {u v power j s h k e f : ℕ} (u1 : 1<u) (vu : v<u)
    (cop : u.Coprime v) (m : 0<power) (jp : 0<j) (sp : 0<s)
    (jd : 2≤u*j-v) (sd : 2≤u*s-v) (hp : 0<h) (he : Even h) (ko : Odd k) :
    Int.fract (block u v power j h e) ≠ Int.fract (block u v power s k f) := by
  intro hit
  obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp hit
  have h2 : 1<h := by obtain ⟨a,ha⟩:=he; omega
  have kb : 0<k := ko.pos
  have jbound := (block_size (sign:=e) vu m jp hp).2.2 h2
  have sbound := (block_size (sign:=f) vu m sp kb).2.1
  have half {d : ℕ} (dn : 2≤d) : ((d:ℚ)^power)⁻¹≤1/2 := by
    have atLeast : (2:ℚ)≤(d:ℚ)^power := by
      calc (2:ℚ) ≤ d := by exact_mod_cast dn
           _ ≤ (d:ℚ)^power := le_self_pow₀ (by exact_mod_cast (show 1≤d by omega)) m.ne'
    simpa only [one_div] using (inv_le_inv₀ (by positivity) (by positivity)).mpr atLeast
  have narrow : |(z:ℚ)| < 1 := by
    rw [←hz]
    have triangle := abs_sub (block u v power j h e) (block u v power s k f)
    linarith only [triangle,jbound,sbound,half jd,half sd]
  have zero : z=0 := by
    have bounds := abs_lt.mp narrow
    norm_cast at bounds
    omega
  have eq : block u v power j h e = block u v power s k f := by rw [zero,Int.cast_zero] at hz; exact sub_eq_zero.mp hz
  exact mixed_parity u1 vu cop jp sp he ko eq

def progression (u v power r j k : ℕ) : ℚ :=
  ∑ i∈Icc j k, (-1:ℚ)^(i-r*j)/((u*i-v:ℕ):ℚ)^power

theorem progression_block {u v power r j k : ℕ} (jk : j≤k) (r1 : r≤1) :
    progression u v power r j k = block u v power j (k+1-j) (j-r*j) := by
  unfold progression block
  symm
  refine Finset.sum_bij (fun i _=>j+i) ?_ ?_ ?_ ?_
  · intro i hi
    have hi := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr (by omega)
  · intro i hi l hl eq
    omega
  · intro a ha
    have bounds := Finset.mem_Icc.mp ha
    exact ⟨a-j,Finset.mem_range.mpr (by omega),by omega⟩
  · intro i _
    have mul := Nat.mul_le_mul_right j r1
    simp only [one_mul] at mul
    rw [show (j-r*j)+i=j+i-r*j by omega]

private theorem denominator_cases {u v j k : ℕ} (vu : v<u) (jp : 1≤j) (jk : j≤k)
    (admissible : 1<k → u-v=1 → 1<j) : 2≤u*j-v ∨ (j=1 ∧ k=1 ∧ u-v=1) := by
  by_cases denom : 2≤u*j-v
  · exact Or.inl denom
  have j1 : j=1 := by
    by_contra! ne
    have large := Nat.mul_le_mul_left u (show 2≤j by omega)
    rw [Nat.mul_two] at large
    omega
  subst j
  have uv : u-v=1 := by
    simp only [mul_one] at denom
    omega
  exact Or.inr ⟨rfl,by by_contra! ne; have := admissible (by omega) uv; omega,uv⟩

/-- The mixed parity exclusion for the exact interval and sign conventions
of Sun's generalized statement, including the admissible singleton at 1. -/
theorem progression_mixed {u v m r j k s t : ℕ} (u1 : 1 < u) (vu : v < u)
    (cop : u.Coprime v) (mp : 0 < m) (r1 : r ≤ 1)
    (jp : 1 ≤ j) (jk : j ≤ k) (ja : 1 < k → u-v = 1 → 1 < j)
    (sp : 1 ≤ s) (st : s ≤ t) (sa : 1 < t → u-v = 1 → 1 < s)
    (ev : Even (k+1-j)) (od : Odd (t+1-s)) :
    Int.fract (progression u v m r j k) ≠ Int.fract (progression u v m r s t) := by
  rw [progression_block jk r1,progression_block st r1]
  have jd : 2≤u*j-v := by
    rcases denominator_cases vu jp jk ja with ok | ⟨rfl,rfl,uv⟩
    · exact ok
    · rcases ev with ⟨q,hq⟩
      omega
  rcases denominator_cases vu sp st sa with sd | ⟨rfl,rfl,uv⟩
  · exact mixed_fract u1 vu cop mp jp sp jd sd (by omega) ev od
  let z : ℤ := (-1)^(1-r*1)
  have singleton : block u v m 1 (1+1-1) (1-r*1) = (z:ℚ) := by
    norm_num [z,block,uv]
  rw [singleton]
  intro eq
  obtain ⟨e,he⟩ := Int.fract_eq_fract.mp eq
  have int_value : block u v m j (k+1-j) (j-r*j) = (e+z:ℤ) := by
    push_cast
    linarith only [he]
  have bnd := block_size (sign:=j-r*j) vu mp jp (by omega : 0<k+1-j)
  have cap : (((u*j-v:ℕ):ℚ)^m)⁻¹<1 := by
    apply inv_lt_one_of_one_lt₀
    exact one_lt_pow₀ (by exact_mod_cast (show 1<u*j-v by omega)) mp.ne'
  have small := bnd.2.1.trans_lt cap
  rw [int_value] at small
  have eb := abs_lt.mp small
  norm_cast at eb
  have z0 : e+z=0 := by omega
  rw [int_value,z0,Int.cast_zero,abs_zero] at bnd
  exact (lt_irrefl _ bnd.1)

#print axioms mixed_parity
#print axioms mixed_fract
#print axioms progression_mixed
end OMA.AlternatingProgression262136

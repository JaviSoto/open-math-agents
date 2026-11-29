import AltHarmonicSunSource

/-! A unique largest power of two in consecutive terms of an odd-step
arithmetic progression. -/
namespace OMA.AlternatingPeak262136
open Finset

theorem strip {x : ℕ} (xp : 0<x) : ∃ z : ℕ, Odd z ∧ x=2^(padicValNat 2 x)*z := by
  obtain ⟨e,z,oz,h⟩ := Nat.exists_eq_two_pow_mul_odd xp.ne'
  have zp : z≠0 := by intro bad; simp [bad] at h;omega
  have v : padicValNat 2 x=e := by
    rw [h,padicValNat.mul (by positivity) zp,padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (Nat.not_even_iff_odd.mpr oz ∘ even_iff_two_dvd.mpr),add_zero]
  exact ⟨z,oz,by rw [v,h]⟩

private theorem higher {x u i j : ℕ} (xp : 0<x) (ou : Odd u) (ij : i<j)
    (tie : padicValNat 2 (x+u*i)=padicValNat 2 (x+u*j)) :
    ∃ k, i<k ∧ k ≤ j ∧ padicValNat 2 (x+u*i)<padicValNat 2 (x+u*k) := by
  let e := padicValNat 2 (x+u*i)
  let p := 2^e
  have pp : 0<p := by dsimp [p];positivity
  obtain ⟨A,oA,hA⟩ := strip (show 0<x+u*i by positivity)
  obtain ⟨B,oB,hB⟩ := strip (show 0<x+u*j by positivity)
  rw [← tie] at hB
  change x+u*i=p*A at hA
  change x+u*j=p*B at hB
  have cp : p.Coprime u := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (Nat.not_even_iff_odd.mpr ou ∘ even_iff_two_dvd.mpr)).pow_left e
  have d : p ∣ u*(j-i) := by
    have xj : p ∣ x+u*j := ⟨B,hB⟩
    have xi : p ∣ x+u*i := ⟨A,hA⟩
    simpa [Nat.mul_sub,Nat.add_sub_add_left] using Nat.dvd_sub xj xi
  have sz := Nat.le_of_dvd (by omega : 0<j-i) (cp.dvd_mul_left.mp d)
  refine ⟨i+p,by omega,by omega,?_⟩
  have even : Even (A+u) := oA.add_odd ou
  obtain ⟨z,ez⟩ := even.two_dvd
  have dvd : 2^(e+1) ∣ x+u*(i+p) := ⟨z,by
    rw [Nat.mul_add,← Nat.add_assoc,hA,pow_succ]
    change p*A+u*p=p*2*z
    nlinarith only [congrArg (fun a:ℕ=>p*a) ez]⟩
  exact (Nat.pow_dvd_iff_le_padicValNat (by decide : 2≠1) (by positivity)).mp dvd

theorem unique_peak (x u h : ℕ) (xp : 0<x) (ou : Odd u) (hh : 2 ≤ h) :
    ∃ i ∈ range h, 0 < padicValNat 2 (x+u*i) ∧
      ∀ j ∈ range h, j≠i → padicValNat 2 (x+u*j)<padicValNat 2 (x+u*i) := by
  obtain ⟨i,hi,maximal⟩ := exists_max_image (range h) (fun i=>padicValNat 2 (x+u*i))
    (nonempty_range_iff.mpr (by omega))
  have someEven : ∃ j ∈ range h, 2 ∣ x+u*j := by
    rcases Nat.even_or_odd x with ev|od
    · exact ⟨0,mem_range.mpr (by omega),by simpa using ev.two_dvd⟩
    · exact ⟨1,mem_range.mpr (by omega),by simpa using (od.add_odd ou).two_dvd⟩
  obtain ⟨j,hj,even⟩ := someEven
  have atLeast : 1 ≤ padicValNat 2 (x+u*j) := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2≠1)
    (by positivity)).mp (by simpa using even : 2^1 ∣ x+u*j)
  refine ⟨i,hi,atLeast.trans (maximal j hj),?_⟩
  intro j hj ne
  apply lt_of_le_of_ne (maximal j hj)
  intro tie
  have bounds := mem_range.mp hi
  have bounds' := mem_range.mp hj
  rcases lt_or_gt_of_ne ne with ji|ij
  · obtain ⟨k,_,u,h⟩ := higher xp ou ji tie
    have z := maximal k (mem_range.mpr (by omega))
    omega
  · obtain ⟨k,_,u,h⟩ := higher xp ou ij tie.symm
    exact (maximal k (mem_range.mpr (by omega))).not_gt h

theorem reciprocal_norm {d : ℕ} (dp : 0<d) (m : ℕ) :
    padicNorm 2 (1/(d:ℚ)^m)=(2:ℚ)^(m*padicValNat 2 d) := by
  rw [one_div,padicNorm.eq_zpow_of_nonzero (by positivity),padicValRat.inv,padicValRat.pow,
    padicValRat.of_nat,neg_neg,← Nat.cast_mul,zpow_natCast]
  rfl

theorem sum_bound {T : Finset ℕ} {f : ℕ → ℚ} {B : ℚ} (bp : 0 ≤ B)
    (bound : ∀ i∈T, padicNorm 2 (f i) ≤ B) : padicNorm 2 (∑ i∈T,f i) ≤ B := by
  induction T using Finset.induction_on with
  | empty => simpa using bp
  | insert a s aS ih =>
    rw [sum_insert aS]
    exact padicNorm.nonarchimedean.trans (max_le (bound _ (mem_insert_self ..))
      (ih (fun i hi=>bound _ (mem_insert_of_mem hi))))

theorem not_integer {T : Finset ℕ} {d : ℕ → ℕ} {i m : ℕ} (hi : i∈T)
    (pos : ∀j∈T,0<d j) (topPos : 0 < padicValNat 2 (d i))
    (top : ∀j∈T,j≠i → padicValNat 2 (d j)<padicValNat 2 (d i))
    (hm : 2 ≤ m) (w : ℕ → ℤ) (weight : w i=1 ∨ w i= -1 ∨ w i=2 ∨ w i= -2) (z : ℤ) :
    (∑ j∈T, (w j:ℚ)/(d j:ℚ)^m)≠(z:ℚ) := by
  let f := fun j => (w j:ℚ)/(d j:ℚ)^m
  let E := padicValNat 2 (d i)
  let B := (2:ℚ)^(m*(E-1))
  have norm {j : ℕ} (mem : j∈T) :
      padicNorm 2 (f j)=padicNorm 2 (w j:ℚ)*(2:ℚ)^(m*padicValNat 2 (d j)) := by
    rw [← reciprocal_norm (pos j mem) m,← padicNorm.mul]
    congr 1; dsimp [f]; ring
  have bp : (1:ℚ) ≤ B := one_le_pow₀ (by norm_num)
  have rest : padicNorm 2 (∑ j∈T.erase i,f j) ≤ B := by
    apply sum_bound (by linarith)
    intro j hj
    obtain ⟨di,mem⟩ := mem_erase.mp hj
    have low : padicValNat 2 (d j) ≤ E-1 := by have := top j mem di;dsimp [E];omega
    rw [norm mem]
    calc
      _ ≤ 1*(2:ℚ)^(m*padicValNat 2 (d j)) := mul_le_mul_of_nonneg_right (padicNorm.of_int _) (by positivity)
      _ ≤ B := by rw [one_mul];dsimp [B];gcongr; norm_num
  have cap : 1/2 ≤ padicNorm 2 (w i:ℚ) := by
    have p : padicNorm 2 (2:ℚ)=1/2 := by simpa [one_div] using (padicNorm.padicNorm_p (by decide : 1<(2:ℕ)))
    rcases weight with h|h|h|h <;> rw [h] <;> push_cast <;> simp only [padicNorm.neg,padicNorm.one,p] <;> norm_num
  have ex : m*E=m*(E-1)+m := by rw [← Nat.mul_succ];congr 1;dsimp [E];omega
  have fac : (4:ℚ) ≤ (2:ℚ)^m := by
    have x := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hm
    norm_num at x;exact x
  have peak : B < padicNorm 2 (f i) := by
    rw [norm hi]
    change B < padicNorm 2 (w i:ℚ)*(2:ℚ)^(m*E)
    rw [ex,pow_add]
    change B < padicNorm 2 (w i:ℚ)*(B*2^m)
    nlinarith only [mul_le_mul cap fac (by positivity) (by positivity),
      mul_le_mul_of_nonneg_right (mul_le_mul cap fac (by positivity) (by positivity)) (show 0 ≤ B by linarith),bp]
  change (∑ j∈T,f j)≠z
  intro eq
  have e := congrArg (padicNorm 2) eq
  rw [← add_sum_erase T f hi,padicNorm.add_eq_max_of_ne (peak.trans_le' rest).ne',
    max_eq_left (rest.trans peak.le)] at e
  linarith only [peak,bp,e,padicNorm.of_int (p:=2) z]

theorem peak_Icc {u v j e : ℕ} (vu : v<u) (ou : Odd u) (jp : 0<j) (je : j<e) :
    ∃ i ∈ Icc j e, 0 < padicValNat 2 (u*i-v) ∧
      ∀ k ∈ Icc j e,k≠i → padicValNat 2 (u*k-v)<padicValNat 2 (u*i-v) := by
  have uj := Nat.le_mul_of_pos_right u jp
  have tr (k : ℕ) : u*(j+k)-v=u*j-v+u*k := by rw [Nat.mul_add];omega
  obtain ⟨a,ha,valid,major⟩ := unique_peak (u*j-v) u (e+1-j) (by omega) ou (by omega)
  have ar := mem_range.mp ha
  refine ⟨j+a,mem_Icc.mpr ⟨by omega,by omega⟩,by rwa [tr],?_⟩
  intro k hk ne
  obtain ⟨kl,ku⟩ := mem_Icc.mp hk
  have sub : j+(k-j)=k := by omega
  have ok := major (k-j) (mem_range.mpr (by omega)) (by omega)
  rw [← tr,sub,← tr] at ok
  exact ok

theorem lift_sum (A U : Finset ℕ) (sub : A⊆U) (f : ℕ → ℚ) :
    ∑ i∈U, (if i∈A then f i else 0) = ∑ i∈A,f i := by
  rw [← sum_filter]
  congr 1
  ext i; simp; exact fun h=>sub h

/-- At every odd progression step, two overlapping blocks of opposite
starting parity and independently reset signs cannot collide modulo one
at any exponent at least two. -/
theorem original {u v m j k s t : ℕ} (vu : v<u) (ou : Odd u) (hm : 2 ≤ m)
    (jp : 0<j) (js : j<s) (sk : s ≤ k) (st : s ≤ t) (diff : Odd (s-j)) :
    Int.fract (S_oeis_a262136.T u v m 1 j k) ≠ Int.fract (S_oeis_a262136.T u v m 1 s t) := by
  let A := Icc j k
  let B := Icc s t
  let U := Icc j (max k t)
  have au : A⊆U := by intro i hi;obtain ⟨l,r⟩ := mem_Icc.mp hi; exact mem_Icc.mpr ⟨l,by omega⟩
  have bu : B⊆U := by intro i hi;obtain ⟨l,r⟩ := mem_Icc.mp hi; exact mem_Icc.mpr ⟨by omega,by omega⟩
  have inside {i : ℕ} (hi : i∈U) : i∈A ∨ i∈B := by
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    simp [A,B];omega
  let c := fun i => (if i∈A then (-1:ℤ)^(i-j) else 0)-(if i∈B then (-1:ℤ)^(i-s) else 0)
  let d := fun i=>u*i-v
  have identity : S_oeis_a262136.T u v m 1 j k-S_oeis_a262136.T u v m 1 s t =
      ∑ i∈U, (c i:ℚ)/(d i:ℚ)^m := by
    unfold S_oeis_a262136.T
    simp only [one_mul]
    rw [← lift_sum A U au,← lift_sum B U bu,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases ha : i∈A <;> by_cases hb : i∈B <;> simp [c,d,ha,hb,sub_div,neg_div]
  have weight (i : ℕ) (hi : i∈U) : c i=1 ∨ c i= -1 ∨ c i=2 ∨ c i= -2 := by
    have sign (r : ℕ) : (-1:ℤ)^r=1 ∨ (-1:ℤ)^r= -1 := by
      rcases Nat.even_or_odd r with even|odd
      · exact Or.inl (by rw [even.neg_pow,one_pow])
      · exact Or.inr (by rw [odd.neg_pow,one_pow])
    by_cases a : i∈A
    · by_cases b : i∈B
      · have l := (mem_Icc.mp b).1
        have minus : (-1:ℤ)^(i-j)= -((-1:ℤ)^(i-s)) := by
          rw [show i-j=(i-s)+(s-j) by omega,pow_add,diff.neg_pow,one_pow,mul_neg_one]
        rcases sign (i-s) with sg|sg <;> norm_num [c,a,b,minus,sg]
      · rcases sign (i-j) with sg|sg <;> simp [c,a,b,sg]
    · have b := (inside hi).resolve_left a
      rcases sign (i-s) with sg|sg <;> simp [c,a,b,sg]
  obtain ⟨i,hi,hp,major⟩ := peak_Icc vu ou jp (by omega : j < max k t)
  have pos (l : ℕ) (hl : l∈U) : 0<d l := by
    obtain ⟨jl,_⟩ := mem_Icc.mp hl
    have := Nat.le_mul_of_pos_right u (by omega : 0<l)
    dsimp [d];omega
  intro eq
  obtain ⟨z,ez⟩ := Int.fract_eq_fract.mp eq
  rw [identity] at ez
  exact not_integer hi pos hp major hm c (weight i hi) z ez

#print axioms unique_peak
#print axioms original
end OMA.AlternatingPeak262136

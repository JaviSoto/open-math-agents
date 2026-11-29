import Mathlib

namespace OMA.EvenPell
open Finset

/-- The usual two-sided normalized Pell sequence is the specialization u=2. -/
structure Normalized (k : ℕ) (u : ℝ) (F : ℤ → ℝ) : Prop where
  one : F 1=1
  zeros : ∀ n : ℤ, 2-(k:ℤ) ≤ n → n≤0 → F n=0
  recur : ∀ n : ℤ, F n=(u-1)*F (n-1)+∑ j ∈ range k, F (n-j-1)

private def reach (w t : ℕ) : Prop := ∃ m : ℕ, 0 < m ∧ m*w ≤ t ∧ t < m*w+2*m

private theorem reach_small {w t : ℕ} (ht : t ≤ w+1) : reach w t ↔ w ≤ t := by
  constructor
  · rintro ⟨m,hm,lo,_⟩
    cases m with
    | zero => omega
    | succ m => rw [Nat.succ_mul] at lo; omega
  · intro lo
    exact ⟨1,by omega,by simpa,by simpa using (show t < w+2 by omega)⟩

private theorem reach_step (w j : ℕ) :
    reach w (j+w+2) ↔ reach w j ∨ reach w (j+1) ∨ reach w (j+2) := by
  constructor
  · rintro ⟨m,hm,lo,hi⟩
    cases m with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_mul,Nat.mul_succ] at lo hi
      have mp : 0 < m := by
        by_contra! e
        simp [show m=0 by omega] at hi
      by_cases a : m*w ≤ j
      · exact Or.inl ⟨m,mp,a,by omega⟩
      by_cases b : m*w ≤ j+1
      · exact Or.inr (Or.inl ⟨m,mp,b,by omega⟩)
      · exact Or.inr (Or.inr ⟨m,mp,by omega,by omega⟩)
  · rintro (⟨m,mp,lo,hi⟩|⟨m,mp,lo,hi⟩|⟨m,mp,lo,hi⟩) <;>
      refine ⟨m+1,by omega,?_,?_⟩ <;> simp only [Nat.succ_mul,Nat.mul_succ] <;> omega

private lemma back {k : ℕ} {u : ℝ} {F : ℤ → ℝ} (H : Normalized k u F) (n : ℤ) :
    F (n-k-1)=(u+1)*F (n-1)-(u-1)*F (n-2)-F n := by
  have a := sum_range_succ (fun j : ℕ => F (n-j-1)) k
  have b := sum_range_succ' (fun j : ℕ => F (n-j-1)) k
  have shift (j:ℕ) : F (n-(↑(j+1):ℤ)-1)=F (n-1-j-1) := by push_cast; congr 1; ring
  simp only [shift,Nat.cast_zero,sub_zero] at b
  have r2 := H.recur (n-1)
  rw [show n-1-1=n-2 by ring] at r2
  linarith [H.recur n]

private def signed (F : ℤ → ℝ) (t : ℕ) : ℝ := (-1)^(t+1)*F (-(t:ℤ))

private lemma initial {k : ℕ} (hk : 4 ≤ k) (ek : Even k) {u : ℝ} {F : ℤ → ℝ}
    (H : Normalized k u F) {t : ℕ} (ht : t ≤ k) :
    signed F t = if t+2 ≤ k then 0 else 1 := by
  have fk : F (-(k:ℤ)) = -1 := by
    have h := back H 1
    norm_num [show (1:ℤ)-k-1= -k by ring,H.zeros 0 (by omega) (by omega),
      H.zeros (-1) (by omega) (by omega),H.one] at h
    exact h
  have fkm : F (1-(k:ℤ))=1 := by
    have h := H.recur 1
    rw [sum_eq_single (k-1)] at h
    · rw [H.one,sub_self,H.zeros 0 (by omega) (by omega),mul_zero,zero_add] at h
      convert! h.symm using 2
      omega
    · intro j hj ne
      apply H.zeros <;> have := mem_range.mp hj <;> omega
    · simp [show k-1 < k by omega]
  by_cases sm : t+2 ≤ k
  · simp [signed,sm,H.zeros (-(t:ℤ)) (by omega) (by omega)]
  · rw [if_neg sm]
    rcases lt_or_eq_of_le ht with lt|rfl
    · simp [signed,show t+1=k by omega,ek.neg_one_pow,show -(t:ℤ)=1-k by omega,fkm]
    · simp [signed,pow_succ,ek.neg_one_pow,fk]

private lemma recurrence {k : ℕ} (ek : Even k) {u : ℝ} {F : ℤ → ℝ} (H : Normalized k u F)
    (j : ℕ) : signed F (j+k+1) = (u+1)*signed F (j+1)+(u-1)*signed F (j+2)+signed F j := by
  have h := back H (-(j:ℤ))
  rw [show -(j:ℤ)-k-1 = -(↑(j+k+1):ℤ) by push_cast; ring,
    show -(j:ℤ)-1= -(↑(j+1):ℤ) by push_cast; ring,
    show -(j:ℤ)-2= -(↑(j+2):ℤ) by push_cast; ring] at h
  unfold signed
  rw [h]
  simp [pow_succ,pow_add,ek.neg_one_pow]
  ring

private theorem support {k : ℕ} (hk : 4 ≤ k) (ek : Even k) {u : ℝ} (hu : 1 < u)
    {F : ℤ → ℝ} (H : Normalized k u F) (t : ℕ) :
    0 ≤ signed F t ∧ (0 < signed F t ↔ reach (k-1) t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases sm : t ≤ k
    · rw [initial hk ek H sm,reach_small (by omega)]
      split <;> constructor <;> norm_num
      all_goals omega
    · let j := t-k-1
      have eq : t=j+k+1 := by dsimp [j]; omega
      obtain ⟨n0,p0⟩ := ih j (by omega)
      obtain ⟨n1,p1⟩ := ih (j+1) (by omega)
      obtain ⟨n2,p2⟩ := ih (j+2) (by omega)
      rw [eq,recurrence ek H,show j+k+1=j+(k-1)+2 by omega,reach_step]
      constructor
      · positivity
      · rw [←p0,←p1,←p2]
        constructor
        · contrapose!
          rintro ⟨a,b,c⟩
          simp [le_antisymm a n0,le_antisymm b n1,le_antisymm c n2]
        · rintro (p|p|p) <;> positivity

/-- Exact nonzero set at nonpositive original indices, without an order cutoff. -/
theorem nonzero {k : ℕ} (hk : 4 ≤ k) (ek : Even k) {u : ℝ} (hu : 1 < u)
    {F : ℤ → ℝ} (H : Normalized k u F) (t : ℕ) :
    F (-(t:ℤ)) ≠ 0 ↔ ∃ m : ℕ, 0 < m ∧ m*(k-1) ≤ t ∧ t < m*(k+1) := by
  have ⟨nn,p⟩ := support hk ek hu H t
  have e : (signed F t≠0) ↔ F (-(t:ℤ))≠0 := by simp [signed]
  have p' : (signed F t≠0) ↔ 0 < signed F t :=
    ⟨fun h => lt_of_le_of_ne nn h.symm,fun h => ne_of_gt h⟩
  rw [←e,p',p]
  simp only [reach,show k+1=(k-1)+2 by omega,Nat.mul_add,mul_comm _ 2]

/-- A zero test requiring only one natural-number division. -/
theorem zero_iff {k : ℕ} (hk : 4 ≤ k) (ek : Even k) {u : ℝ} (hu : 1 < u)
    {F : ℤ → ℝ} (H : Normalized k u F) (t : ℕ) :
    F (-(t:ℤ))=0 ↔ t < (t/(k+1)+1)*(k-1) := by
  have test : (∃ m : ℕ, 0 < m ∧ m*(k-1) ≤ t ∧ t < m*(k+1)) ↔
      (t/(k+1)+1)*(k-1) ≤ t := by
    constructor
    · rintro ⟨m,_,lo,hi⟩
      have lt := (Nat.div_lt_iff_lt_mul (show 0 < k+1 by omega)).mpr hi
      exact (Nat.mul_le_mul_right _ (show t/(k+1)+1 ≤ m by omega)).trans lo
    · intro lt
      exact ⟨t/(k+1)+1,Nat.zero_lt_succ _,lt,(Nat.div_lt_iff_lt_mul (show 0 < k+1 by omega)).1
        (show t/(k+1) < t/(k+1)+1 by omega)⟩
  have e := (nonzero hk ek hu H t).trans test
  exact not_iff_not.mp (by simpa using e)

/-- Disjoint zero blocks for order 2r; the index t=0 is included. -/
def blocks (r : ℕ) : Finset ℕ :=
  (range r).biUnion fun j => Ico (j*(2*r+1)) ((j+1)*(2*r-1))

private theorem blocks_iff {r t : ℕ} (hr : 2 ≤ r) :
    t∈blocks r ↔ t < (t/(2*r+1)+1)*(2*r-1) := by
  let b := 2*r+1
  have bp : 0 < b := by dsimp [b]; omega
  have wb : 2*r-1+2=b := by dsimp [b]; omega
  have upper (j) : (j+1)*(2*r-1)≤(j+1)*b := Nat.mul_le_mul_left _ (by omega)
  constructor
  · intro ht
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp ht
    obtain ⟨lo,hi⟩ := mem_Ico.mp hj
    have eq : t/b=j := by
      apply le_antisymm
      · have he := (Nat.div_lt_iff_lt_mul bp).2 (hi.trans_le (upper j))
        omega
      · exact (Nat.le_div_iff_mul_le bp).2 lo
    change t < (t/b+1)*(2*r-1)
    rwa [eq]
  · intro lt
    let j := t/b
    have low : j*b ≤ t := Nat.div_mul_le_self _ _
    have hi : t < (j+1)*(2*r-1) := lt
    have jsmall : j < r := by
      rw [←wb,Nat.mul_add] at low
      rw [Nat.succ_mul] at hi
      omega
    exact mem_biUnion.mpr ⟨j,mem_range.mpr jsmall,mem_Ico.mpr ⟨low,hi⟩⟩

private theorem sum_odd (r : ℕ) : ∑ i ∈ range r, (2*i+1)=r^2 := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ,ih]; ring

theorem blocks_card {r : ℕ} (hr : 2 ≤ r) : (blocks r).card=r^2 := by
  let b := 2*r+1
  have wb : 2*r-1+2=b := by dsimp [b]; omega
  have dis (i j : ℕ) (lt : i < j) :
      Disjoint (Ico (i*b) ((i+1)*(2*r-1))) (Ico (j*b) ((j+1)*(2*r-1))) := by
    rw [Finset.disjoint_left]
    intro t hi hj
    have lo := (mem_Ico.mp hj).1
    have high := (mem_Ico.mp hi).2
    have := (Nat.mul_le_mul_left (i+1) (show 2*r-1 ≤ b by omega)).trans
      (Nat.mul_le_mul_right b (show i+1 ≤ j by omega))
    omega
  unfold blocks
  rw [card_biUnion]
  · simp only [Nat.card_Ico]
    calc
      _ = ∑ i ∈ range r, (2*(r-1-i)+1) := by
        apply sum_congr rfl
        intro i ir
        have ig := mem_range.mp ir
        change (i+1)*(2*r-1)-i*b=_
        rw [Nat.succ_mul,←wb,Nat.mul_add]
        omega
      _ = _ := (sum_range_reflect (fun i => 2*i+1) r).trans (sum_odd r)
  · intro i _ j _ ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact dis i j lt
    · exact (dis j i gt).symm

/-- Exactly r² nonpositive-index zeros for every even order 2r≥4. -/
theorem zero_count {r : ℕ} (hr : 2 ≤ r) {u : ℝ} (hu : 1 < u) {F : ℤ → ℝ}
    (H : Normalized (2*r) u F) :
    {t : ℕ | F (-(t:ℤ))=0}=(blocks r : Set ℕ) ∧
      {t : ℕ | F (-(t:ℤ))=0}.ncard=r^2 := by
  have seteq : {t : ℕ | F (-(t:ℤ))=0}=(blocks r : Set ℕ) := by
    ext t
    exact (zero_iff (by omega) (even_two_mul r) hu H t).trans (blocks_iff hr).symm
  exact ⟨seteq,by rw [seteq,Set.ncard_coe_finset,blocks_card hr]⟩

/-- Forward positivity for the original normalization and positive weights. -/
theorem positive {k : ℕ} {u : ℝ} (hu : 1 < u) {F : ℤ → ℝ}
    (H : Normalized k u F) (t : ℕ) : 0 < F ((t:ℤ)+1) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => simp [H.one]
    | succ s =>
      have prev := ih s (Nat.lt_succ_self _)
      have nonneg : 0 ≤ ∑ j ∈ range k, F ((↑(s+1):ℤ)+1-j-1) := by
        apply sum_nonneg
        intro j hj
        have lt := mem_range.mp hj
        let z : ℤ := (↑(s+1):ℤ)+1-j-1
        change 0 ≤ F z
        by_cases neg : z ≤ 0
        · rw [H.zeros _ (by dsimp [z]; omega) neg]
        · have back : z=(↑(z.toNat-1):ℤ)+1 := by omega
          rw [back]
          apply (ih _ ?_).le
          dsimp [z]
          omega
      rw [H.recur,show (↑(s+1):ℤ)+1-1=(s:ℤ)+1 by omega]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu) prev) nonneg

/-- The same exact count over all integer indices, including zero. -/
theorem all_zeros {r : ℕ} (hr : 2 ≤ r) {u : ℝ} (hu : 1 < u) {F : ℤ → ℝ}
    (H : Normalized (2*r) u F) :
    {n : ℤ | F n=0}=((blocks r).image (fun t : ℕ => -(t:ℤ)) : Set ℤ) ∧
      {n : ℤ | F n=0}.ncard=r^2 := by
  have part := (zero_count hr hu H).1
  have mem (t : ℕ) : F (-(t:ℤ))=0 ↔ t∈blocks r := Set.ext_iff.mp part t
  have seteq : {n : ℤ | F n=0}=((blocks r).image (fun t : ℕ => -(t:ℤ)) : Set ℤ) := by
    ext n
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_image]
    constructor
    · intro zn
      by_cases neg : n ≤ 0
      · have en : -(↑(-n).toNat:ℤ)=n := by omega
        exact ⟨(-n).toNat,(mem _).1 (en.symm ▸ zn),en⟩
      · have en : (↑(n.toNat-1):ℤ)+1=n := by omega
        exact False.elim ((positive hu H (n.toNat-1)).ne' (en.symm ▸ zn))
    · rintro ⟨t,ht,rfl⟩
      exact (mem t).2 ht
  refine ⟨seteq,?_⟩
  rw [seteq,Set.ncard_coe_finset,Finset.card_image_of_injective _ (by
    intro a b eq; change -(a:ℤ)= -(b:ℤ) at eq; omega),blocks_card hr]

end OMA.EvenPell

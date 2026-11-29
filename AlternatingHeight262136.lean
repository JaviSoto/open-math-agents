import AlternatingUnitGap262136
import AlternatingProgression262136

/-! Exponent-height obstruction in an odd-step arithmetic progression. -/
namespace OMA.AlternatingHeight262136
open Finset OMA.S_oeis_a262136 OMA.AlternatingPeak262136 OMA.AlternatingUnitGap262136

private def d (u v i : ℕ) := u*i-v

private theorem mono {u v a b : ℕ} (vu : v<u) (ap : 0<a) (ab : a<b) : d u v a<d u v b := by
  have lo := Nat.le_mul_of_pos_right u ap
  have high := Nat.mul_lt_mul_of_pos_left ab (by omega : 0<u)
  dsimp [d];omega

private theorem ordered {u v a b : ℕ} (vu : v<u) (ap : 0<a) (ab : a ≤ b) : d u v a ≤ d u v b := by
  rcases eq_or_lt_of_le ab with rfl|lt
  · rfl
  · exact (mono vu ap lt).le

private theorem zero_int {z : ℤ} (h : |(z:ℚ)|<1) : z=0 := by
  obtain ⟨a,b⟩ := abs_lt.mp h
  have l : (-1:ℤ)<z := by exact_mod_cast a
  have u : z<(1:ℤ) := by exact_mod_cast b
  omega

private theorem singleton {x y m : ℕ} (x2 : 2 ≤ x) (xy : x<y) (mp : 2 ≤ m)
    {a b z : ℤ} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    (a:ℚ)/(x:ℚ)^m+(b:ℚ)/(y:ℚ)^m≠z := by
  let A := (a:ℚ)/(x:ℚ)^m
  let B := (b:ℚ)/(y:ℚ)^m
  have yp : 0 < y := by omega
  have exactA : |A|=1/(x:ℚ)^m := by rcases ha with rfl|rfl <;> dsimp [A] <;> rw [abs_div,abs_of_pos (by positivity : 0<(x:ℚ)^m)] <;> norm_num
  have exactB : |B|=1/(y:ℚ)^m := by rcases hb with rfl|rfl <;> dsimp [B] <;> rw [abs_div,abs_of_pos (by positivity : 0<(y:ℚ)^m)] <;> norm_num
  have capped : |A| ≤ 1/2 := by
    rw [exactA];apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast x2.trans (Nat.le_self_pow (by omega : m≠0) x)
  have less : |B| < |A| := by
    rw [exactB,exactA]; apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast Nat.pow_lt_pow_left xy (by omega : m≠0)
  change A+B≠z
  intro eq
  have total := abs_add_le A B
  rw [eq] at total
  have zz : z=0 := zero_int (by linarith)
  have e : A= -B := by rw [zz,Int.cast_zero] at eq; linarith only [eq]
  rw [e,abs_neg] at less;exact less.false

private theorem peak {u v a b : ℕ} (vu : v<u) (ou : Odd u) (ap : 0<a) (ab : a ≤ b) :
    ∃ i∈Icc a b, (a<b → 0<padicValNat 2 (d u v i)) ∧
      ∀ j∈Icc a b,j≠i → padicValNat 2 (d u v j)<padicValNat 2 (d u v i) := by
  rcases eq_or_lt_of_le ab with rfl|lt
  · exact ⟨a,by simp,by omega,by simp⟩
  · obtain ⟨i,hi,pos,maximal⟩ := peak_Icc vu ou ap lt
    exact ⟨i,hi,fun _=>pos,maximal⟩

private theorem not_above {u v a b c t m : ℕ} (vu : v<u) (ou : Odd u) (mp : 2 ≤ m)
    (ap : 0<a) (ab : a ≤ b) (bc : b<c) (ct : c ≤ t) (x2 : 2 ≤ d u v a)
    (w : ℕ → ℤ) (z : ℤ) (unit : ∀ j∈Icc a b ∪ Icc c t,w j=1 ∨ w j= -1)
    (eq : ∑ j∈Icc a b ∪ Icc c t, (w j:ℚ)/(d u v j:ℚ)^m=z) :
    2^(m-padicValNat 2 m) < d u v t ∧
      (Even m → ∃ i∈Icc a b,∃ k∈Icc c t, Even (k-i) ∧ w i≠w k) := by
  let V := fun i=>padicValNat 2 (d u v i)
  let T := Icc a b ∪ Icc c t
  obtain ⟨i,hi,fst,win⟩ := peak vu ou ap ab
  obtain ⟨k,hk,snd,win'⟩ := peak vu ou (by omega : 0<c) ct
  have memi : i∈T := mem_union_left _ hi
  have memk : k∈T := mem_union_right _ hk
  obtain ⟨ai,ib⟩ := mem_Icc.mp hi
  obtain ⟨ck,kt⟩ := mem_Icc.mp hk
  have pos (l : ℕ) (hl : l∈T) : 0<d u v l := by
    rcases mem_union.mp hl with hl|hl <;> obtain ⟨lo,_⟩ := mem_Icc.mp hl <;>
      exact lt_of_lt_of_le (by omega : 0<d u v a) (ordered vu ap (by omega))
  have forbid (y : ℕ) (ym : y∈T) (yp : 0<V y)
      (strict : ∀ l∈T,l≠y → V l < V y) : False := by
    apply not_integer ym pos yp strict mp w _ z eq
    rcases unit y ym with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have fst_le (l : ℕ) (hl : l∈Icc a b) : V l ≤ V i := by
    rcases eq_or_ne l i with rfl|ne
    · rfl
    · exact (win l hl ne).le
  have snd_le (l : ℕ) (hl : l∈Icc c t) : V l ≤ V k := by
    rcases eq_or_ne l k with rfl|ne
    · rfl
    · exact (win' l hl ne).le
  rcases lt_trichotomy (V i) (V k) with lt|same|gt
  · apply False.elim (forbid k memk (by omega) ?_)
    intro j hj ne
    rcases mem_union.mp hj with h|h
    · exact (fst_le j h).trans_lt lt
    · exact win' j h ne
  · by_cases zero : V i=0
    · have az : a=b := by by_contra! ne; have p : 0<V i := fst (by omega);omega
      have cz : c=t := by by_contra! ne; have p : 0<V k := snd (by omega);omega
      subst b;subst t
      have ac : a≠c := by omega
      simp [ac] at eq
      exact False.elim (singleton x2 (mono vu ap bc) mp (unit a (by simp)) (unit c (by simp)) (by simpa [add_comm] using eq))
    · obtain ⟨A,oa,di⟩ := strip (pos i memi)
      obtain ⟨B,ob,dk⟩ := strip (pos k memk)
      change d u v i=2^(V i)*A at di
      change d u v k=2^(V k)*B at dk
      rw [←same] at dk
      have ik : i<k := by omega
      have gap := mono vu (by omega : 0 < i) ik
      rw [di,dk] at gap
      have strict : A<B := Nat.lt_of_mul_lt_mul_left gap
      have h := two_peaks memi memk ik.ne (by omega : 0<V i) (by omega : 0 < m) pos oa ob strict.ne di dk
        (by
          intro j hj ni nk
          rcases mem_union.mp hj with h|h
          · exact win j h ni
          · exact (win' j h nk).trans_le same.ge)
        w (unit _ memi) (unit _ memk) z eq
      have mult : 2 ≤ 2^(V i) := Nat.le_self_pow zero 2
      have bound := ordered vu (by omega : 0<k) kt
      rw [dk] at bound
      refine ⟨by nlinarith only [h.1,strict,Nat.mul_le_mul_right B mult,bound],?_⟩
      intro ev
      refine ⟨i,mem_Icc.mpr ⟨ai,ib⟩,k,mem_Icc.mpr ⟨ck,kt⟩,?_,h.2 ev⟩
      have mod2 {l Q : ℕ} (lp : 0 < l) (id : d u v l=2^(V i)*Q) : l%2=v%2 := by
        have dvd : 2∣d u v l := id ▸ dvd_mul_of_dvd_left (dvd_pow_self _ zero) _
        have lo := vu.le.trans (Nat.le_mul_of_pos_right u lp)
        have add : d u v l+v=u*l := Nat.sub_add_cancel lo
        have congr := congrArg (fun a:ℕ=>a%2) add
        have um : u%2=1 := by obtain ⟨l,e⟩ := ou;omega
        simpa [Nat.add_mod,Nat.mul_mod,um,Nat.mod_eq_zero_of_dvd dvd] using congr.symm
      have mi := mod2 (by omega : 0 < i) di
      have mk := mod2 (by omega : 0 < k) dk
      apply even_iff_two_dvd.mpr;omega
  · apply False.elim (forbid i memi (by omega) ?_)
    intro j hj ne
    rcases mem_union.mp hj with h|h
    · exact win j h ne
    · exact (snd_le j h).trans_lt gt

private theorem one_range {u v a b m : ℕ} (vu : v<u) (ou : Odd u) (mp : 2 ≤ m)
    (ap : 0<a) (ab : a ≤ b) (x2 : 2 ≤ d u v a) (w : ℕ → ℤ) (z : ℤ)
    (unit : ∀ j∈Icc a b,w j=1 ∨ w j= -1) :
    ∑ j∈Icc a b,(w j:ℚ)/(d u v j:ℚ)^m≠z := by
  rcases eq_or_lt_of_le ab with rfl|lt
  · simp only [Icc_self,sum_singleton]
    have zp : 0 < (d u v a:ℚ)^m := by positivity
    have sub : 1 < (d u v a:ℚ)^m := by exact_mod_cast
      (show 1<d u v a^m from lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega : m≠0) _))
    have cap : 0 < 1/(d u v a:ℚ)^m ∧ 1/(d u v a:ℚ)^m<1 := ⟨one_div_pos.mpr zp,(div_lt_iff₀ zp).mpr (by simpa using sub)⟩
    rcases unit a (by simp) with h|h <;> rw [h] <;> push_cast <;> intro e
    · have zz := zero_int (z:=z) (by rw [← e,abs_of_pos cap.1];exact cap.2)
      rw [zz,Int.cast_zero] at e;linarith
    · have e' : -(1/(d u v a:ℚ)^m)=z := by simpa only [neg_div] using e
      have zz := zero_int (z:=z) (by rw [←e',abs_neg,abs_of_pos cap.1];exact cap.2)
      rw [zz,Int.cast_zero] at e';linarith
  · obtain ⟨i,hi,ep,top⟩ := peak_Icc vu ou ap lt
    apply not_integer hi _ ep top mp w _ z
    · intro j hj
      exact lt_of_lt_of_le (by omega : 0 < d u v a) (ordered vu ap (mem_Icc.mp hj).1)
    · exact (unit i hi).imp_right Or.inl

private theorem ordinary {u v m r j k s t : ℕ} (vu : v<u) (ou : Odd u) (mp : 2 ≤ m)
    (r1 : r ≤ 1) (jp : 0<j) (jk : j ≤ k) (js : j ≤ s) (st : s ≤ t)
    (ne : (j,k)≠(s,t)) (x2 : 2 ≤ d u v j)
    (fr : Int.fract (T u v m r j k)=Int.fract (T u v m r s t)) :
    2^(m-padicValNat 2 m) < d u v (max k t) ∧
      (Even m → j<s ∧ k<t ∧ (r=1 → Even (s-j))) := by
  let A := Icc j k
  let B := Icc s t
  let U := A∪B
  let H := (A\B)∪(B\A)
  let w := fun i => (if i∈A then (-1:ℤ)^(i-r*j) else 0)-(if i∈B then (-1:ℤ)^(i-r*s) else 0)
  let f := fun i => (w i:ℚ)/(d u v i:ℚ)^m
  have lift : T u v m r j k-T u v m r s t=∑ i∈U,f i := by
    unfold T
    rw [← lift_sum A U (subset_union_left ..),← lift_sum B U (subset_union_right ..),← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases a : i∈A <;> by_cases b : i∈B <;> simp [f,w,d,a,b,sub_div]
  obtain ⟨z,ez⟩ := Int.fract_eq_fract.mp fr
  rw [lift] at ez
  have notOpp : ¬(r=1 ∧ Odd (s-j) ∧ s ≤ k) := by
    rintro ⟨rfl,od,sk⟩
    have J : j<s := by obtain ⟨q,hq⟩ := od;omega
    exact AlternatingPeak262136.original vu ou mp jp J sk st od fr
  have neutral {i : ℕ} (a : i∈A) (b : i∈B) : w i=0 := by
    have jl := (mem_Icc.mp a).1
    have ku := (mem_Icc.mp a).2
    have sl := (mem_Icc.mp b).1
    by_cases zero : r=0
    · simp [w,a,b,zero]
    · have re : r=1 := by omega
      have ev := Nat.not_odd_iff_even.mp (show ¬Odd (s-j) by intro od;exact notOpp ⟨re,od,by omega⟩)
      simp [w,a,b,re,show i-j=(i-s)+(s-j) by omega,pow_add,ev.neg_pow]
  have reduced : ∑ i∈H,f i=z := by
    rw [←ez];apply sum_subset
    · intro i hi;simpa [H,U] using (by simpa [H] using hi : i∈A ∧ i∉B ∨ i∈B ∧ i∉A) |>.elim
        (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)
    · intro i hi out
      have ab : i∈A ∧ i∈B := by
        simp only [H,U,mem_union,mem_sdiff] at hi out
        tauto
      simp [f,neutral ab.1 ab.2]
  have unit (i : ℕ) (hi : i∈H) : w i=1 ∨ w i= -1 := by
    have sign (q : ℕ) : (-1:ℤ)^q=1 ∨ (-1:ℤ)^q= -1 := by
      rcases Nat.even_or_odd q with e|o
      · exact Or.inl (by rw [e.neg_pow,one_pow])
      · exact Or.inr (by rw [o.neg_pow,one_pow])
    rcases mem_union.mp hi with a|b
    · obtain ⟨a,b⟩ := mem_sdiff.mp a
      simpa [w,a,b] using sign (i-r*j)
    · obtain ⟨b,a⟩ := mem_sdiff.mp b
      rcases sign (i-r*s) with sg|sg <;> simp [w,a,b,sg]
  have single {a b : ℕ} (ds : H=Icc a b) (ja : j ≤ a) (ab : a ≤ b) : False := by
    rw [ds] at unit reduced
    exact one_range vu ou mp (by omega) ab (x2.trans (ordered vu jp ja)) w z unit reduced
  have pair {a b c t' : ℕ} (ds : H=Icc a b ∪ Icc c t') (ja : j ≤ a) (ab : a ≤ b)
      (bc : b<c) (ct : c ≤ t') (endbound : t' ≤ max k t) :
      2^(m-padicValNat 2 m) < d u v (max k t) ∧
        (Even m → ∃ i∈Icc a b,∃ l∈Icc c t', Even (l-i) ∧ w i≠w l) := by
    rw [ds] at unit reduced
    have h := not_above vu ou mp (by omega) ab bc ct (x2.trans (ordered vu jp ja)) w z unit reduced
    exact ⟨h.1.trans_le (ordered vu (by omega) endbound),h.2⟩
  have align {i l x : ℕ} (xi : x ≤ i) (il : i ≤ l) (ev : Even (l-i)) :
      (-1:ℤ)^(i-x)=(-1:ℤ)^(l-x) := by
    rw [show l-x=(i-x)+(l-i) by omega,pow_add,ev.neg_pow,one_pow,mul_one]
  by_cases dis : k<s
  · have ds : H = Icc j k ∪ Icc s t := by ext i;simp [H,A,B];omega
    obtain ⟨height,sign⟩ := pair ds (le_refl _) jk dis st (le_max_right ..)
    refine ⟨height,fun ev=>⟨by omega,by omega,?_⟩⟩
    intro re
    apply Nat.not_odd_iff_even.mp
    intro od
    obtain ⟨i,hi,l,hl,il,neq⟩ := sign ev
    obtain ⟨ji,ik⟩ := mem_Icc.mp hi
    obtain ⟨sl,lt⟩ := mem_Icc.mp hl
    have gap := align ji (by omega : i ≤ l) il
    rw [show l-j=(l-s)+(s-j) by omega,pow_add,od.neg_pow,one_pow,mul_neg_one] at gap
    exact neq (by simp [w,show i∈A from hi,show l∈B from hl,
      show i∉B by simp [B];omega,show l∉A by simp [A];omega,re,gap])
  by_cases jj : j=s
  · subst s
    have ends : k≠t := by intro e;exact ne (by rw [e])
    apply False.elim (single (a:=min k t+1) (b:=max k t) _ (by omega) (by omega))
    ext i;simp [H,A,B];omega
  by_cases ends : k=t
  · subst t
    apply False.elim (single (a:=j) (b:=s-1) _ (by omega) (by omega))
    ext i;simp [H,A,B];omega
  have ds : H=Icc j (s-1) ∪ Icc (min k t+1) (max k t) := by ext i;simp [H,A,B];omega
  obtain ⟨height,sign⟩ := pair ds (by omega) (by omega) (by omega) (by omega) (le_refl _)
  refine ⟨height,fun ev=>⟨by omega,?_,fun re=>Nat.not_odd_iff_even.mp (fun od=>notOpp ⟨re,od,by omega⟩)⟩⟩
  by_contra! nest
  obtain ⟨i,hi,l,hl,il,neq⟩ := sign ev
  obtain ⟨ji,isu⟩ := mem_Icc.mp hi
  obtain ⟨tl,lk⟩ := mem_Icc.mp hl
  have rj := Nat.mul_le_mul_right j r1
  rw [one_mul] at rj
  have gap := align (rj.trans ji) (by omega : i ≤ l) il
  exact neq (by simp [w,show i∈A by simp [A];omega,show l∈A by simp [A];omega,
    show i∉B by simp [B];omega,show l∉B by simp [B];omega,gap])

open OMA.AlternatingProgression262136

private theorem ordered_collision {u v m r j k s t : ℕ} (vu : v<u) (ou : Odd u)
    (mp : 2 ≤ m) (r1 : r ≤ 1) (ja : Adm2 u v j k) (sa : Adm2 u v s t)
    (js : j ≤ s) (ne : (j,k)≠(s,t))
    (fr : Int.fract (T u v m r j k)=Int.fract (T u v m r s t)) :
    2^(m-padicValNat 2 m) < d u v (max k t) ∧
      (Even m → j<s ∧ k<t ∧ (r=1 → Even (s-j))) := by
  obtain ⟨jp,jk,ad⟩ := ja
  obtain ⟨sp,st,ad'⟩ := sa
  by_cases dn : 2 ≤ u*j-v
  · exact ordinary vu ou mp r1 jp jk js st ne dn fr
  have uj := Nat.le_mul_of_pos_right u jp
  have je : j=1 := by
    by_contra! bad
    have u2 := Nat.mul_le_mul_left u (by omega : 2 ≤ j)
    rw [Nat.mul_two] at u2;omega
  have uv : u-v=1 := by simpa [je] using (show u*j-v=1 by omega)
  have ke : k=1 := by by_contra! bad; have := ad (by omega) uv;omega
  have J : j<s := by
    by_contra! not_lt
    have se : s=1 := by omega
    have te : t=1 := by by_contra! bad; have := ad' (by omega) uv;omega
    exact ne (by simp [je,ke,se,te])
  have us := Nat.mul_lt_mul_of_pos_left J (by omega : 0<u)
  have xl : 2 ≤ u*s-v := by omega
  change Int.fract (progression u v m r j k)=Int.fract (progression u v m r s t) at fr
  rw [progression_block jk r1,progression_block st r1] at fr
  have iz : block u v m j (k+1-j) (j-r*j)=((((-1:ℤ)^(j-r*j)):ℤ):ℚ) := by
    simp [block,je,ke,uv]
  rw [iz,Int.fract_intCast] at fr
  obtain ⟨z,ez⟩ := Int.fract_eq_zero_iff.mp fr.symm
  have sz := block_size (sign:=s-r*s) vu (by omega : 0 < m) sp (by omega : 0 < t+1-s)
  rw [← ez] at sz
  have bound : 1 < ((u*s-v:ℕ):ℚ)^m := by
    exact_mod_cast (show 1 < (u*s-v)^m from lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega : m≠0) _))
  have lt : (((u*s-v:ℕ):ℚ)^m)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr bound
  have zz := zero_int (sz.2.1.trans_lt lt)
  simp [zz] at sz

/-- A collision in Sun's original family with odd step must reach a
denominator strictly above the stated exponent-dependent height. -/
theorem counterexample_height {u v m r j k s t : ℕ} (vu : v<u) (ou : Odd u)
    (mp : 2 ≤ m) (r1 : r ≤ 1) (ja : Adm2 u v j k) (sa : Adm2 u v s t)
    (ne : (j,k)≠(s,t)) (fr : Int.fract (T u v m r j k)=Int.fract (T u v m r s t)) :
    2^(m-padicValNat 2 m) < u * max k t - v := by
  rcases le_total j s with js|sj
  · exact (ordered_collision vu ou mp r1 ja sa js ne fr).1
  · simpa [max_comm,d] using (ordered_collision vu ou mp r1 sa ja sj ne.symm fr.symm).1

/-- For even exponents and odd steps, neither block can contain the other.
If signs restart at the left endpoint, the two starts have the same parity. -/
theorem even_shape {u v m r j k s t : ℕ} (vu : v<u) (ou : Odd u)
    (mp : 2 ≤ m) (ev : Even m) (r1 : r ≤ 1) (ja : Adm2 u v j k) (sa : Adm2 u v s t)
    (js : j ≤ s) (ne : (j,k)≠(s,t)) (fr : Int.fract (T u v m r j k)=Int.fract (T u v m r s t)) :
    j<s ∧ k<t ∧ (r=1 → Even (s-j)) :=
  (ordered_collision vu ou mp r1 ja sa js ne fr).2 ev

#print axioms counterexample_height
#print axioms even_shape
end OMA.AlternatingHeight262136

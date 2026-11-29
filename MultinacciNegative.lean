import Mathlib

namespace OMA.MultinacciNegative

open Finset

/-- Normalization used by Pethő–Szalay, for recurrence indices of both signs. -/
structure Normalized (k : ℕ) (F : ℤ → ℤ) : Prop where
  one : F 1=1
  zeros : ∀ n : ℤ, 2-(k:ℤ)≤n → n≤0 → F n=0
  recurs : ∀ n : ℤ, F n=∑ j ∈ range k, F (n-j-1)

private lemma trinomial {k : ℕ} {F : ℤ → ℤ} (H : Normalized k F) (n : ℤ) :
    F (n-k-1)=2*F (n-1)-F n := by
  have a := sum_range_succ (fun j : ℕ => F (n-j-1)) k
  have b := sum_range_succ' (fun j : ℕ => F (n-j-1)) k
  have shift (j:ℕ) : F (n-(↑(j+1):ℤ)-1)=F (n-1-j-1) := by push_cast; congr 1; ring
  simp only [shift,Nat.cast_zero,sub_zero] at b
  rw [←H.recurs] at b
  linarith [H.recurs n]

private def signed (F : ℤ → ℤ) (t : ℕ) : ℤ := (-1)^(t+1)*F (-(t:ℤ))

private lemma signed_base {k : ℕ} (hk : 2≤k) (ek : Even k) {F : ℤ → ℤ} (H : Normalized k F)
    (t : ℕ) (ht : t≤k) : signed F t = if t+2≤k then 0 else 1 := by
  have kp : 0<k := by omega
  have fk : F (-(k:ℤ)) = -1 := by
    have a := trinomial H 1
    rw [show (1:ℤ)-k-1= -k by ring, sub_self,H.zeros 0 (by omega) (by omega),H.one] at a
    linarith
  have fk1 : F (1-(k:ℤ))=1 := by
    have c := H.recurs 1
    rw [sum_eq_single (k-1)] at c
    · rw [H.one] at c
      convert! c.symm using 2
      omega
    · intro j hj ne
      apply H.zeros <;> have := mem_range.mp hj <;> omega
    · simp [show k-1<k by omega]
  by_cases small : t+2≤k
  · simp [signed,small,H.zeros (-(t:ℤ)) (by omega) (by omega)]
  · rw [if_neg small]
    rcases lt_or_eq_of_le ht with lt|rfl
    · have add : t+1=k := by omega
      simp [signed,add,ek.neg_one_pow,show -(t:ℤ)=1-k by omega,fk1]
    · simp [signed,pow_succ,ek.neg_one_pow,fk]

private lemma signed_rec {k : ℕ} (ek : Even k) {F : ℤ → ℤ} (H : Normalized k F) (t : ℕ) :
    signed F (t+k+1)=2*signed F (t+1)+signed F t := by
  have c := trinomial H (-(t:ℤ))
  rw [show -(t:ℤ)-k-1 = -(↑(t+k+1):ℤ) by push_cast; ring,
    show -(t:ℤ)-1 = -(↑(t+1):ℤ) by push_cast; ring] at c
  unfold signed
  rw [c]
  simp [pow_succ,pow_add,ek.neg_one_pow]
  ring

/-- On even orders the signed reverse sequence is nonnegative and equals the
original absolute values; its two positive steps are at lags k and k+1. -/
theorem magnitude {k : ℕ} (hk : 2≤k) (ek : Even k) {F : ℤ → ℤ} (H : Normalized k F) :
    (∀ t, t≤k → |F (-(t:ℤ))| = if t+2≤k then 0 else 1) ∧
    ∀ t : ℕ, |F (-(↑(t+k+1):ℤ))|=2*|F (-(↑(t+1):ℤ))| + |F (-(t:ℤ))| := by
  have nonneg (t : ℕ) : 0 ≤ signed F t := by
    induction t using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n≤k
      · rw [signed_base hk ek H n small]
        split <;> norm_num
      · let j := n-k-1
        have eq : n=j+k+1 := by dsimp [j]; omega
        rw [eq,signed_rec ek H]
        exact add_nonneg (mul_nonneg (by norm_num) (ih (j+1) (by omega))) (ih j (by omega))
  have ab (t : ℕ) : |F (-(t:ℤ))| = signed F t := by
    calc
      _ = |signed F t| := by simp [signed,abs_mul,abs_pow]
      _ = _ := abs_of_nonneg (nonneg t)
  refine ⟨fun t ht => (ab _).trans (signed_base hk ek H t ht),?_⟩
  intro t
  simp only [ab,signed_rec ek H]

/-- Once all first differences in one full lag window are positive, they remain positive. -/
theorem propagate {k T : ℕ} (hk : 2≤k) {a : ℕ → ℤ}
    (recurs : ∀ t, a (t+k+1)=2*a (t+1)+a t)
    (win : ∀ i≤k, a (T+i)<a (T+i+1)) : ∀ t, T≤t → a t<a (t+1) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases near : n≤T+k
    · simpa [Nat.add_sub_of_le hn] using win (n-T) (by omega)
    · let j := n-k-1
      have eq : n=j+k+1 := by dsimp [j]; omega
      have h1 := ih j (by omega) (by omega)
      have h2 := ih (j+1) (by omega) (by omega)
      rw [eq,show j+k+1+1=(j+1)+k+1 by omega,recurs (j+1),recurs j]
      linarith

/-- A lookup table only needs to act as a left inverse at the certified singleton
inputs. The correctness argument does not assume anything about the key order. -/
def search (a : ℕ → ℕ) (keys : Array ℕ) (v lo hi : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 =>
    let mid := (lo+hi)/2
    let i := keys[mid]?.getD 0
    if v=a i then i else if v<a i then search a keys v lo mid d
      else search a keys v (mid+1) hi d

/-- A finite certificate accounts for all collisions in the two-sided infinite sequence. -/
theorem certify {k T : ℕ} (hk : 2≤k) (ek : Even k) (_hT : k<T)
    (a : ℕ → ℕ) (back : ℕ → ℕ) (values : List ℕ) (row : ℕ → List ℕ)
    (base : ∀ i : Fin (k+1), a i = if i.val+2≤k then 0 else 1)
    (recur : ∀ i : Fin (T+1), a (i.val+k+1)=2*a (i.val+1)+a i)
    (record : ∀ i : Fin T, a i<a T)
    (win : ∀ i : Fin (k+1), a (T+i.val)<a (T+i.val+1))
    (checked : ∀ i : Fin T, 0 < i.val →
      if a i∈values then i.val∈row (a i) else back (a i)=i.val)
    (checkRows : ∀ v ∈ values, ∀ i ∈ row v, i<T ∧ a i=v)
    {F : ℤ → ℤ} (H : Normalized k F) {i j : ℕ} (hi : 0 < i) (ord : i < j) :
    |F (-(i:ℤ))| = |F (-(j:ℤ))| ↔
      ∃ v∈values, i∈row v ∧ j∈row v ∧ |F (-(i:ℤ))|=(v:ℤ) := by
  let B (n : ℕ) := |F (-(n:ℤ))|
  obtain ⟨initial,recurs⟩ := magnitude hk ek H
  have agree (t : ℕ) (ht : t≤T+k+1) : B t=(a t:ℤ) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases sm : t≤k
      · rw [show B t= _ from initial t sm,base ⟨t,by omega⟩]
        split <;> simp
      · let d := t-k-1
        have eq : t=d+k+1 := by dsimp [d]; omega
        have A := recur ⟨d,by omega⟩
        change a (d+k+1)=2*a (d+1)+a d at A
        have E : B (d+k+1)=2*B (d+1)+B d := recurs d
        rw [eq,E,ih (d+1) (by omega) (by omega),ih d (by omega) (by omega),A]
        norm_num
  have w (d : ℕ) (hd : d≤k) : B (T+d)<B (T+d+1) := by
    rw [agree _ (by omega),agree _ (by omega)]
    exact_mod_cast win ⟨d,by omega⟩
  have all := propagate hk (a:=B) recurs w
  have late (u v : ℕ) (uv : u<v) (hv : T≤v) : B u<B v := by
    have mono (x y : ℕ) (hx : T≤x) (xy : x<y) : B x<B y := by
      obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le hx
      have mono' : StrictMono (fun i => B (T+i)) := strictMono_nat_of_lt_succ
        (fun i => by simpa [Nat.add_assoc] using all (T+i) (by omega))
      have add : y=T+(y-T) := by omega
      rw [eq,add]
      exact mono' (by omega)
    by_cases hu : T≤u
    · exact mono u v hu uv
    · have small : B u<B T := by
        rw [agree _ (by omega),agree _ (by omega)]
        exact_mod_cast record ⟨u,by omega⟩
      rcases eq_or_lt_of_le hv with rfl|lt
      · exact small
      · exact small.trans (mono T v (by omega) lt)
  change B i=B j ↔ _
  constructor
  · intro eq
    have hj : j<T := by by_contra! bad; exact (late i j ord bad).ne eq
    rw [agree _ (by omega),agree _ (by omega)] at eq
    have equal : a i=a j := by exact_mod_cast eq
    have ci := checked ⟨i,by omega⟩ hi
    have cj := checked ⟨j,hj⟩ (show 0 < j by omega)
    change (if a i ∈ values then i∈row (a i) else back (a i)=i) at ci
    change (if a j ∈ values then j∈row (a j) else back (a j)=j) at cj
    rw [←equal] at cj
    by_cases ex : a i∈values
    · simp only [if_pos ex] at ci cj
      exact ⟨a i,ex,ci,cj,agree i (by omega)⟩
    · simp only [if_neg ex] at ci cj
      omega
  · rintro ⟨v,vs,iv,jv,_⟩
    obtain ⟨it,ia⟩ := checkRows v vs i iv
    obtain ⟨jt,ja⟩ := checkRows v vs j jv
    rw [agree _ (by omega),agree _ (by omega),ia,ja]

end OMA.MultinacciNegative

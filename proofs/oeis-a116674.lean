import OMAStatements.S_oeis_a116674
import Mathlib

/-!
# Sylvester's refinement of Euler's partition theorem

The recursive construction is due to Doron Zeilberger, *A Recursive Formulation of
Sylvester's Bijection Between Odd and Distinct Partitions* (written circa 1984).
We use one common code for his two inverse constructions. An odd part `2*a+1`
is stored as `a`, so zero is a genuine part of the encoding.
-/

namespace OMA.Sylvester116674

inductive Shape
  | single (ones : ℕ)
  | pair (ones gap : ℕ) (tail : Shape)

namespace Shape

def oddList : Shape → List ℕ
  | .single n => List.replicate n 0
  | .pair m g s =>
    let l := s.oddList
    (l.headD 0 + g + 1) :: (l.map Nat.succ ++ List.replicate m 0)

def strictList : Shape → List ℕ
  | .single 0 => []
  | .single (n+1) => [n+1]
  | .pair m g s =>
    let l := s.strictList
    let b := l.headD 0 + g + 1
    (b+m+1) :: b :: l

private theorem top_bound {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    ∀ x ∈ l, x ≤ l.headD 0 := by
  cases l with
  | nil => simp
  | cons a as =>
    obtain ⟨h, _⟩ := List.pairwise_cons.mp h
    simp only [List.mem_cons, List.headD_cons]
    rintro x (rfl | hx)
    · exact le_rfl
    · exact h x hx

theorem sortedOdd (s : Shape) : s.oddList.Pairwise (· ≥ ·) := by
  induction s with
  | single n => exact List.pairwise_replicate_of_refl
  | pair m g s ih =>
    simp only [oddList, List.pairwise_cons, List.pairwise_append, List.pairwise_map]
    refine ⟨?_, ⟨ih.imp (fun hab => Nat.succ_le_succ hab), List.pairwise_replicate_of_refl, ?_⟩⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        have := top_bound ih a ha
        omega
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
        omega
    · intro a ha b hb
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hb
      exact Nat.zero_le _

theorem sortedStrict (s : Shape) : s.strictList.Pairwise (· > ·) := by
  induction s with
  | single n => cases n <;> simp [strictList]
  | pair m g s ih =>
    have top := top_bound (ih.imp fun h => h.le)
    simp only [strictList, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨by omega, fun x hx => by specialize top x hx; omega⟩,
      fun x hx => by specialize top x hx; omega, ih⟩

theorem strictPos (s : Shape) : ∀ x ∈ s.strictList, 0 < x := by
  induction s with
  | single n => cases n <;> simp [strictList]
  | pair m g s ih =>
    simpa [strictList, forall_eq_or_imp] using ih

theorem tops (s : Shape) :
    s.strictList.headD 0 = s.oddList.headD 0 + s.oddList.length := by
  induction s with
  | single n => cases n <;> simp [strictList, oddList, List.replicate_succ]
  | pair m g s ih =>
    simp only [oddList, strictList, List.headD_cons, List.length_cons, List.length_append,
      List.length_map, List.length_replicate]
    omega

private theorem sum_succ (l : List ℕ) : (l.map Nat.succ).sum = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]; omega

theorem weight (s : Shape) : s.strictList.sum = 2*s.oddList.sum + s.oddList.length := by
  induction s with
  | single n => cases n <;> simp [oddList, strictList]
  | pair m g s ih =>
    simp only [strictList, oddList, List.sum_cons, List.sum_append, sum_succ,
      List.sum_replicate, nsmul_eq_mul, mul_zero, add_zero, List.length_cons,
      List.length_append, List.length_replicate, List.length_map]
    have := tops s
    omega

def readStrict : List ℕ → Shape
  | [] => .single 0
  | [a] => .single a
  | a::b::l => .pair (a-b-1) (b-l.headD 0-1) (readStrict l)

@[simp] theorem readStrict_write (s : Shape) : readStrict s.strictList = s := by
  induction s with
  | single n => cases n <;> rfl
  | pair m g s ih =>
    simp only [strictList, readStrict, ih, pair.injEq, and_true]
    omega

theorem write_readStrict (l : List ℕ) (hs : l.Pairwise (· > ·))
    (hp : ∀ x ∈ l, 0 < x) : (readStrict l).strictList = l := by
  induction l using readStrict.induct with
  | case1 => rfl
  | case2 a => cases a with
    | zero => simp at hp
    | succ a => rfl
  | case3 a b l ih =>
    obtain ⟨high, low, tail⟩ := (by simpa only [List.pairwise_cons] using hs)
    have ab : b<a := high _ (by simp)
    have bt : l.headD 0 < b := by
      cases l with
      | nil => exact hp _ (by simp)
      | cons x xs => exact low _ (by simp)
    have hin : ∀ x ∈ l, 0 < x := fun x hx => hp _ (by simp [hx])
    simp only [readStrict, strictList, ih tail hin, List.cons.injEq, and_true]
    omega

/-- Remove one from each positive part, stopping at the trailing zero parts. -/
def trim : List ℕ → List ℕ
  | [] | 0::_ => []
  | (a+1)::l => a::trim l

theorem length_trim (l : List ℕ) : (trim l).length ≤ l.length := by
  induction l using trim.induct <;> simp_all [trim]

private theorem zero_tail (l : List ℕ) (h : ∀ a ∈ l, 0 ≥ a) :
    l = List.replicate l.length 0 :=
  List.eq_replicate_iff.mpr ⟨rfl, fun a ha => Nat.eq_zero_of_le_zero (h a ha)⟩

theorem write_trim (l : List ℕ) (h : l.Pairwise (· ≥ ·)) :
    (trim l).map Nat.succ ++ List.replicate (l.length - (trim l).length) 0 = l := by
  induction l using trim.induct with
  | case1 => rfl
  | case2 l =>
    simpa [trim, List.replicate_succ] using (zero_tail l (List.pairwise_cons.mp h).1).symm
  | case3 a l ih =>
    simpa [trim] using ih (List.pairwise_cons.mp h).2

theorem trim_sorted (l : List ℕ) (h : l.Pairwise (· ≥ ·)) :
    (trim l).Pairwise (· ≥ ·) := by
  have h' := h
  rw [← write_trim l h, List.pairwise_append] at h'
  have hh := List.pairwise_map.mp h'.1
  exact hh.imp (fun h => Nat.le_of_succ_le_succ h)

@[simp] theorem trim_write (l : List ℕ) (m : ℕ) :
    trim (l.map Nat.succ ++ List.replicate m 0) = l := by
  induction l with
  | nil => cases m <;> rfl
  | cons a l ih => simp [trim, ih]

/-- The fuel is the part count, which drops at each recursive call. -/
def readOdd : ℕ → List ℕ → Shape
  | 0, l => .single l.length
  | _+1, [] => .single 0
  | _+1, 0::l => .single (l.length+1)
  | fuel+1, (a+1)::l =>
    let t := trim l
    .pair (l.length-t.length) (a-t.headD 0) (readOdd fuel t)

theorem readOdd_write (s : Shape) (f : ℕ) (hf : s.oddList.length ≤ f) :
    readOdd f s.oddList = s := by
  induction s generalizing f with
  | single n =>
    cases n <;> cases f <;> simp_all [oddList, readOdd, List.replicate_succ]
  | pair m g s ih =>
    simp only [oddList, List.length_cons, List.length_append, List.length_map,
      List.length_replicate] at hf
    cases f with
    | zero => omega
    | succ f =>
      simp [oddList, readOdd, ih f (by omega)]

theorem write_readOdd (l : List ℕ) (h : l.Pairwise (· ≥ ·)) (f : ℕ) (hf : l.length ≤ f) :
    (readOdd f l).oddList = l := by
  induction f generalizing l with
  | zero =>
    have : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l; rfl
  | succ f ih =>
    cases l with
    | nil => rfl
    | cons a l =>
      obtain ⟨top, sort⟩ := List.pairwise_cons.mp h
      cases a with
      | zero =>
        simpa [readOdd, oddList, List.replicate_succ] using (zero_tail l top).symm
      | succ a =>
        have cut := length_trim l
        have tail := ih (trim l) (trim_sorted l sort) (by simp only [List.length_cons] at hf; omega)
        have cap : (trim l).headD 0 ≤ a := by
          cases l with
          | nil => exact Nat.zero_le _
          | cons x xs =>
            cases x with
            | zero => exact Nat.zero_le _
            | succ x => exact Nat.le_of_succ_le_succ (top (x+1) (by simp))
        simp only [readOdd, oddList, tail, write_trim _ sort, List.cons.injEq, and_true]
        omega

def ends (l : List ℕ) : Finset ℕ :=
  l.toFinset.filter fun x => x+1 ∉ l

private theorem ends_cons {l : List ℕ} {a : ℕ} (above : ∀ x ∈ l, x<a) :
    ends (a::l) = insert a ((ends l).filter fun x => x+1 ≠ a) := by
  ext x
  simp [ends]
  constructor
  · rintro ⟨hx, nothi, hx'⟩
    rcases hx with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨h, hx'⟩, nothi⟩
  · rintro (rfl | ⟨⟨hx,hn⟩,hne⟩)
    · exact ⟨Or.inl rfl, by omega, fun hit => by have := above _ hit; omega⟩
    · exact ⟨Or.inr hx, hne, hn⟩

private theorem ends_gap (l : List ℕ) (sort : l.Pairwise (· ≥ ·)) (g : ℕ) :
    (ends ((l.headD 0+g+1)::l)).card =
      (ends l).card + if l=[] ∨ 0<g then 1 else 0 := by
  have cap := top_bound sort
  let a := l.headD 0+g+1
  have above : ∀ x ∈ l, x<a := fun x hx => by specialize cap x hx; dsimp [a]; omega
  rw [ends_cons above]
  have fresh : a ∉ (ends l).filter (fun x => x+1 ≠ a) := by
    intro ha
    have hin := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
    exact lt_irrefl _ (above _ (List.mem_toFinset.mp hin))
  rw [Finset.card_insert_of_notMem fresh]
  split_ifs with h
  · have keep : ((ends l).filter fun x => x+1 ≠ a) = ends l := by
      apply Finset.filter_true_of_mem
      intro x hx
      have xm := List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
      have xc := cap _ xm
      rcases h with rfl | hg
      · simp at xm
      · dsimp [a]; omega
    rw [keep]
  · obtain ⟨ne, eq⟩ : l ≠ [] ∧ g=0 := by simpa using h
    subst g
    have ht : l.headD 0 ∈ ends l := by
      apply Finset.mem_filter.mpr
      refine ⟨List.mem_toFinset.mpr (by cases l <;> simp_all), ?_⟩
      intro hx; have := cap _ hx; omega
    have rem : ((ends l).filter fun x => x+1 ≠ a) = (ends l).erase (l.headD 0) := by
      ext x; simp [a, and_comm]
    rw [rem, Finset.card_erase_add_one ht, Nat.add_zero]

private theorem finset_map (f : ℕ → ℕ) (l : List ℕ) :
    (l.map f).toFinset = l.toFinset.image f := by ext; simp

private theorem odd_gap (l : List ℕ) (sort : l.Pairwise (· ≥ ·)) (m g : ℕ) :
    (((l.headD 0 + g + 1) :: (l.map Nat.succ ++ List.replicate m 0)).toFinset).card =
      l.toFinset.card + (if l=[] ∨ 0<g then 1 else 0) + (if 0 < m then 1 else 0) := by
  let x := l.headD 0+g+1
  let F := l.toFinset.image Nat.succ
  have hc : F.card = l.toFinset.card := Finset.card_image_of_injective _ Nat.succ_injective
  have hz : 0 ∉ insert x F := by simp [x, F]
  have mem : x ∉ F ↔ l=[] ∨ 0<g := by
    cases l with
    | nil => simp [F]
    | cons b l =>
      simp only [List.cons_ne_nil, false_or, x, List.headD_cons]
      refine ⟨fun h => ?_, fun h hm => ?_⟩
      · by_contra! hzero
        have : g=0 := by omega
        apply h
        exact Finset.mem_image.mpr ⟨b, by simp, by simp [this]⟩
      · obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hm
        have := top_bound sort z (List.mem_toFinset.mp hz)
        simp only [List.headD_cons] at this
        omega
  have ins : (insert x F).card = l.toFinset.card + if l=[] ∨ 0<g then 1 else 0 := by
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (mem.mpr h), hc]
    · rw [Finset.insert_eq_of_mem (not_not.mp (fun hn => h (mem.mp hn))), hc, Nat.add_zero]
  cases m with
  | zero =>
    simpa [F, x, finset_map] using ins
  | succ m =>
    have seteq : (((l.headD 0 + g + 1) :: (l.map Nat.succ ++
        List.replicate (m+1) 0)).toFinset) = insert 0 (insert x F) := by
      ext y
      simp [F, x, List.mem_replicate, or_comm, or_left_comm]
    rw [seteq, Finset.card_insert_of_notMem hz, ins]
    simp

theorem statistics (s : Shape) : (ends s.strictList).card = s.oddList.toFinset.card := by
  induction s with
  | single n =>
    cases n with
    | zero => simp [strictList, oddList, ends]
    | succ n =>
      have one : (List.replicate (n+1) 0).toFinset = {0} := by
        ext y; simp [List.mem_replicate]
      simp [strictList, oddList, ends, one, Finset.filter_singleton]
  | pair m g s ih =>
    let l := s.strictList
    let b := l.headD 0+g+1
    have sort := (sortedStrict s).imp (fun h => h.le)
    have extSort : (b::l).Pairwise (· ≥ ·) := by
      refine List.pairwise_cons.mpr ⟨?_, sort⟩
      intro x hx; have := top_bound sort x hx; dsimp [b, l]; omega
    have a := ends_gap (b::l) extSort m
    have bcnt := ends_gap l sort g
    have niliff : s.strictList=[] ↔ s.oddList=[] := by
      cases s with
      | single n => cases n <;> simp [strictList, oddList, List.replicate_succ]
      | pair m g s => simp [strictList, oddList]
    change (ends ((b+m+1)::b::l)).card = _
    rw [show (ends ((b+m+1)::b::l)).card = _ from a,
      show (ends (b::l)).card = _ from bcnt]
    simpa only [l, niliff, ih, List.cons_ne_nil, false_or, oddList] using
      (odd_gap s.oddList (sortedOdd s) m g).symm

end Shape

private def oddVal (a : ℕ) : ℕ := 2*a+1

private theorem oddVal_inj : Function.Injective oddVal := by
  intro a b h; dsimp [oddVal] at h; omega

private theorem oddVal_sum (l : List ℕ) :
    (l.map oddVal).sum = 2*l.sum+l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [oddVal, ih]; omega

private theorem oddVal_card (l : List ℕ) : (l.map oddVal).toFinset.card = l.toFinset.card := by
  rw [Shape.finset_map, Finset.card_image_of_injective _ oddVal_inj]

private def oddSide (n k : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p => (∀ x ∈ p.parts, Odd x) ∧ p.parts.toFinset.card=k

private def strictSide (n k : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p => p.parts.Nodup ∧ (p.parts.toFinset.filter fun x => x+1 ∉ p.parts).card=k

private abbrev Row (n k : ℕ) :=
  {s : Shape // s.strictList.sum=n ∧ (Shape.ends s.strictList).card=k}

private def strictPart {n k} (x : Row n k) : ↥(strictSide n k) := by
  let s := x.val
  let p : Nat.Partition n :=
    ⟨s.strictList, fun hx => s.strictPos _ (Multiset.mem_coe.mp hx), by simpa using x.prop.1⟩
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · exact Multiset.coe_nodup.mpr (s.sortedStrict.imp fun h => h.ne')
  · exact x.prop.2

private def oddPart {n k} (x : Row n k) : ↥(oddSide n k) := by
  let s := x.val
  let l := s.oddList.map oddVal
  have hw : l.sum=n := (oddVal_sum _).trans (s.weight.symm.trans x.prop.1)
  let p : Nat.Partition n :=
    ⟨l, fun hx => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hx)
      exact Nat.succ_pos _, by simpa using hw⟩
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · intro z hz
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hz)
    exact ⟨a, rfl⟩
  · exact (oddVal_card _).trans (s.statistics.symm.trans x.prop.2)

private theorem strict_bij (n k) : Function.Bijective (@strictPart n k) := by
  constructor
  · intro x y h
    have hh := congrArg (fun z : ↥(strictSide n k) => z.val.parts) h
    have hs := List.Perm.eq_of_pairwise' (x.val.sortedStrict.imp fun h => h.le)
      (y.val.sortedStrict.imp fun h => h.le) (Multiset.coe_eq_coe.mp hh)
    exact Subtype.ext (by simpa using congrArg Shape.readStrict hs)
  · rintro ⟨p, hp⟩
    obtain ⟨hn, hk⟩ := (Finset.mem_filter.mp hp).2
    let l := p.parts.sort (· ≥ ·)
    have hm : (l : Multiset ℕ) = p.parts := Multiset.sort_eq ..
    have weak : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort ..
    have nd : l.Nodup := Multiset.coe_nodup.mp (hm ▸ hn)
    have strong : l.Pairwise (· > ·) := (weak.and nd).imp fun h => by omega
    have pos : ∀ z ∈ l, 0<z := fun z hz => p.parts_pos (hm ▸ Multiset.mem_coe.mpr hz)
    let c := Shape.readStrict l
    have hc : c.strictList=l := Shape.write_readStrict l strong pos
    have ws : c.strictList.sum=n := by rw [hc, ← Multiset.sum_coe, hm, p.parts_sum]
    have stat : (Shape.ends c.strictList).card=k := by
      rw [hc]
      change (((l : Multiset ℕ).toFinset).filter fun z => z+1 ∉ (l : Multiset ℕ)).card=k
      rwa [hm]
    refine ⟨⟨c, ws, stat⟩, Subtype.ext (Nat.Partition.ext ?_)⟩
    exact (congrArg (fun t : List ℕ => (t : Multiset ℕ)) hc).trans hm

private theorem odd_bij (n k) : Function.Bijective (@oddPart n k) := by
  constructor
  · intro x y h
    have hh := congrArg (fun z : ↥(oddSide n k) => z.val.parts) h
    have sorted (s : Shape) : (s.oddList.map oddVal).Pairwise (· ≥ ·) :=
      List.pairwise_map.mpr (s.sortedOdd.imp fun h => by dsimp [oddVal]; omega)
    have ls := List.Perm.eq_of_pairwise' (sorted x.val) (sorted y.val) (Multiset.coe_eq_coe.mp hh)
    have flat : x.val.oddList = y.val.oddList := (List.map_injective_iff.mpr oddVal_inj) ls
    have back := congrArg (fun l : List ℕ => Shape.readOdd l.length l) flat
    apply Subtype.ext
    simpa only [Shape.readOdd_write _ _ le_rfl] using back
  · rintro ⟨p,hp⟩
    obtain ⟨ho, hk⟩ := (Finset.mem_filter.mp hp).2
    let l := p.parts.sort (· ≥ ·)
    have hm : (l : Multiset ℕ) = p.parts := Multiset.sort_eq ..
    let a := l.map (fun z => z/2)
    have sort : a.Pairwise (· ≥ ·) := List.pairwise_map.mpr
      ((Multiset.pairwise_sort p.parts (· ≥ ·)).imp fun h => Nat.div_le_div_right h)
    have op : a.map oddVal=l := by
      rw [show a.map oddVal=l.map (fun z => oddVal (z/2)) by simp [a, Function.comp_def]]
      conv_rhs => rw [← List.map_id l]
      apply List.map_congr_left; intro z hz
      obtain ⟨u,hu⟩ := ho z (hm ▸ Multiset.mem_coe.mpr hz)
      dsimp [oddVal]; omega
    let c := Shape.readOdd a.length a
    have hc : c.oddList=a := Shape.write_readOdd a sort _ le_rfl
    have val : c.oddList.map oddVal=l := by rw [hc,op]
    have ws : c.strictList.sum=n := by
      rw [c.weight, ← oddVal_sum, val, ← Multiset.sum_coe, hm, p.parts_sum]
    have stat : (Shape.ends c.strictList).card=k := by
      rw [c.statistics, ← oddVal_card, val, ← List.toFinset_coe, hm, hk]
    refine ⟨⟨c,ws,stat⟩, Subtype.ext (Nat.Partition.ext ?_)⟩
    exact (congrArg (fun t : List ℕ => (t : Multiset ℕ)) val).trans hm

/-- Sylvester's refined partition theorem, in the exact two finset counts of A116674. -/
theorem sylvester (n k : ℕ) :
    (Finset.univ.filter fun p : Nat.Partition n =>
      (∀ i ∈ p.parts, Odd i) ∧ p.parts.toFinset.card=k).card =
    (Finset.univ.filter fun p : Nat.Partition n =>
      p.parts.Nodup ∧ (p.parts.toFinset.filter fun x => x+1 ∉ p.parts).card=k).card := by
  let e := (Equiv.ofBijective _ (odd_bij n k)).symm.trans (Equiv.ofBijective _ (strict_bij n k))
  change (oddSide n k).card = (strictSide n k).card
  simpa only [Fintype.card_coe] using Fintype.card_congr e

end OMA.Sylvester116674

theorem OMA.solution : type_of% @OMA.S_oeis_a116674.main := by
  intro n k _ _
  exact OMA.Sylvester116674.sylvester n k

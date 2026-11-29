import Mathlib

/-! The long-first-period part of the Guibas–Odlyzko gap characterization
(as presented by Rivals, Theorem 5, arXiv:2410.12077v2). The equivalence is
for the gap language itself: it does not assume a proof of the binary-word
characterization, and does not settle Rowland's difference conjecture. -/

namespace OMA.AutocorrelationGapCount

/-- Positive successive gaps, including the final gap to the word length.
A gap that fits in the remaining tail must be one of its prefix sums; a
multiple of the next gap may occur there only when equal. -/
def Valid : List ℕ → Prop
  | [] => True
  | g :: tail => Valid tail ∧ 0 < g ∧
    (tail.sum < g ∨
      g ∈ tail.scanl (· + ·) 0 ∧ (g = tail.headD 0 ∨ ¬ tail.headD 0 ∣ g))

def Family (n : ℕ) := {gaps : List ℕ // Valid gaps ∧ gaps.sum = n}

def Long (n : ℕ) :=
  {gaps : Family n // gaps.val.tail.sum < gaps.val.headD 0}

def Short (n : ℕ) :=
  {gaps : Family n // ¬ gaps.val.tail.sum < gaps.val.headD 0}

private theorem length_le_sum {gaps : List ℕ} (h : Valid gaps) :
    gaps.length ≤ gaps.sum := by
  induction gaps with
  | nil => simp
  | cons g tail next =>
    rcases h with ⟨tail_valid, positive, _⟩
    simpa only [List.length_cons, List.sum_cons] using
      Nat.add_le_add (next tail_valid) positive |>.trans_eq (Nat.add_comm ..)

private theorem entry_le_sum {gaps : List ℕ} {g : ℕ} (h : g ∈ gaps) :
    g ≤ gaps.sum := by
  induction gaps with
  | nil => simp at h
  | cons a tail next =>
    rw [List.mem_cons] at h
    rw [List.sum_cons]
    rcases h with rfl | member
    · exact Nat.le_add_right _ _
    · exact (next member).trans (Nat.le_add_left _ _)

instance familyFinite (n : ℕ) : Finite (Family n) := by
  let Code := Σ k : Fin (n+1), List.Vector (Fin (n+1)) k.val
  let encode (x : Family n) : Code :=
    ⟨⟨x.val.length, Nat.lt_succ_of_le ((length_le_sum x.property.1).trans_eq x.property.2)⟩,
      ⟨x.val.attach.map (fun g =>
        ⟨g.val, Nat.lt_succ_of_le ((entry_le_sum g.property).trans_eq x.property.2)⟩),
        by simp⟩⟩
  let decode (x : Code) : List ℕ := x.2.val.map Fin.val
  have recover (x : Family n) : decode (encode x) = x.val := by
    simp [decode, encode, List.map_map]
  exact Finite.of_injective encode fun x y eq =>
    Subtype.ext ((recover x).symm.trans ((congrArg decode eq).trans (recover y)))

/-- A unique tail of total length strictly below half the original length
specifies every long-first-period gap list. -/
def longEquiv (n : ℕ) : Long n ≃ (Σ s : Fin ((n+1)/2), Family s.val) where
  toFun x := by
    rcases x with ⟨⟨gaps, valid, total⟩, long⟩
    cases gaps with
    | nil => simp at long
    | cons g tail =>
      change Valid tail ∧ _ at valid
      change tail.sum < g at long
      simp only [List.sum_cons] at total
      exact ⟨⟨tail.sum, by omega⟩, ⟨tail, valid.1, rfl⟩⟩
  invFun x := by
    rcases x with ⟨s, tail, valid, total⟩
    have small := s.isLt
    rw [← total] at small
    let g := n-tail.sum
    have long : tail.sum < g := by dsimp [g]; omega
    exact ⟨⟨g :: tail, ⟨valid, by omega, Or.inl long⟩, by simp [g]; omega⟩, long⟩
  left_inv x := by
    rcases x with ⟨⟨gaps, valid, total⟩, long⟩
    cases gaps with
    | nil => simp at long
    | cons g tail =>
      apply Subtype.ext
      apply Subtype.ext
      change (n-tail.sum) :: tail = g :: tail
      simp only [List.sum_cons] at total
      congr 1
      omega
  right_inv x := by
    rcases x with ⟨⟨s, small⟩, tail, valid, total⟩
    change tail.sum = s at total
    subst s
    rfl

theorem long_count (n : ℕ) :
    Nat.card (Long n) = ∑ s : Fin ((n+1)/2), Nat.card (Family s.val) := by
  rw [Nat.card_congr (longEquiv n), Nat.card_sigma]

theorem total_count (n : ℕ) :
    Nat.card (Family n) = Nat.card (Short n) + ∑ s ∈ Finset.range ((n+1)/2), Nat.card (Family s) := by
  have partition : Nat.card (Family n) = Nat.card (Long n) + Nat.card (Short n) :=
    (Nat.card_congr (Equiv.sumCompl
      (fun gaps : Family n => gaps.val.tail.sum < gaps.val.headD 0)).symm).trans Nat.card_sum
  rw [partition, long_count, Fin.sum_univ_eq_sum_range (fun s => Nat.card (Family s)), add_comm]

/-- The long contribution to the first difference vanishes at odd indices
and is exactly one new tail family at even indices. -/
theorem long_difference (a : ℕ → ℤ) (n : ℕ) :
    (∑ s ∈ Finset.range ((n+2)/2), a s) - (∑ s ∈ Finset.range ((n+1)/2), a s) =
      if n % 2 = 0 then a (n/2) else 0 := by
  split
  · rename_i even
    have smaller : (n+1)/2 = n/2 := by omega
    have bigger : (n+2)/2 = n/2+1 := by omega
    rw [smaller, bigger, Finset.sum_range_succ]
    ring
  · rename_i odd
    rw [show (n+2)/2 = (n+1)/2 by omega, sub_self]

/-- The length-shift problem is entirely a question about short first
periods at odd indices. At even indices there is a separate tail term. -/
theorem difference (n : ℕ) :
    (Nat.card (Family (n+1)) : ℤ) - Nat.card (Family n) =
      ((Nat.card (Short (n+1)) : ℤ) - Nat.card (Short n)) +
      (if n % 2 = 0 then (Nat.card (Family (n/2)) : ℤ) else 0) := by
  rw [total_count (n+1), total_count n]
  push_cast
  have long := long_difference (fun s => (Nat.card (Family s) : ℤ)) n
  linarith

#print axioms longEquiv
#print axioms long_count
#print axioms long_difference
#print axioms difference

end OMA.AutocorrelationGapCount

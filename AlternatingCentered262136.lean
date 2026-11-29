import AlternatingProgression262136

/-! Odd alternating blocks at a fixed midpoint grow strictly with their
radius if the underlying sequence has strictly decreasing first drops. -/
namespace OMA.AlternatingCentered262136

open Finset
open AlternatingProgression262136 (alt)

def centered (f : ℕ → ℚ) (l n a : ℕ) : ℚ :=
  alt (fun i => f (l+(n-a)+i)) (2*a+1)

private def rim (f : ℕ → ℚ) (l n a : ℕ) : ℚ :=
  f (l+(n-a)) + f (l+n+a)

private theorem before (f : ℕ → ℚ) (l n : ℕ) : 2*centered f l n 0 = rim f l n 0 := by
  simp [centered, alt, rim, two_mul]

private theorem recurrence (f : ℕ → ℚ) (l n a : ℕ) (h : a<n) :
    centered f l n (a+1) + centered f l n a = rim f l n (a+1) := by
  have en : Even (2*a+2) := ⟨a+1,by omega⟩
  have hs : ∀ i, l+(n-(a+1))+(i+1)=l+(n-a)+i := fun _ => by omega
  have he : l+(n-(a+1))+(2*a+2)=l+n+(a+1) := by omega
  have head : (∑ i∈range (2*a+2), (-1:ℚ)^i*f (l+(n-(a+1))+i)) =
      f (l+(n-(a+1)))-(∑ i∈range (2*a+1), (-1:ℚ)^i*f (l+(n-a)+i)) := by
    rw [show 2*a+2=(2*a+1)+1 by omega,sum_range_succ']
    simp only [pow_succ,pow_zero,one_mul,mul_neg,mul_one,neg_mul,sum_neg_distrib,hs,Nat.add_zero]
    ring
  have evenEnd : (-1:ℚ)^(2*a+2)=1 := by rw [en.neg_pow,one_pow]
  unfold centered alt
  rw [show 2*(a+1)+1 = (2*a+2)+1 by omega, sum_range_succ, head, evenEnd, one_mul]
  dsimp only
  rw [he]
  unfold rim
  ring

private theorem rim_drop (f : ℕ → ℚ) (l n a : ℕ) (h : a<n) :
    rim f l n (a+1) - rim f l n a =
      (f (l+(n-(a+1)))-f (l+(n-(a+1))+1)) - (f (l+n+a)-f (l+n+a+1)) := by
  unfold rim
  rw [show l+(n-(a+1))+1=l+(n-a) by omega,show l+n+(a+1)=l+n+a+1 by omega]
  ring

private theorem rim_pos (f : ℕ → ℚ) (drop : StrictAnti (fun i => f i-f (i+1)))
    (l n a : ℕ) (h : a<n) : 0 < rim f l n (a+1)-rim f l n a := by
  rw [rim_drop f l n a h]
  exact sub_pos.mpr (drop (by omega))

private theorem rim_grows (f : ℕ → ℚ) (drop : StrictAnti (fun i => f i-f (i+1)))
    (l n a : ℕ) (h : a+1<n) :
    rim f l n (a+1)-rim f l n a < rim f l n (a+2)-rim f l n (a+1) := by
  rw [rim_drop f l n a (by omega), show a+2=a+1+1 by omega, rim_drop f l n (a+1) h]
  have left := drop (show l+(n-(a+1+1)) < l+(n-(a+1)) by omega)
  have right := drop (show l+n+a < l+n+(a+1) by omega)
  linarith only [left,right]

private theorem step (f : ℕ → ℚ) (drop : StrictAnti (fun i => f i-f (i+1)))
    (l n a : ℕ) (h : a<n) :
    0 < centered f l n (a+1)-centered f l n a ∧
    centered f l n (a+1)-centered f l n a ≤ rim f l n (a+1)-rim f l n a := by
  induction a with
  | zero =>
    have identity := before f l n
    have edge := recurrence f l n 0 h
    have positive := rim_pos f drop l n 0 h
    constructor <;> linarith only [identity,edge,positive]
  | succ a ih =>
    obtain ⟨pos,cap⟩ := ih (by omega)
    have b := recurrence f l n (a+1) h
    have c := recurrence f l n a (by omega)
    have rising := rim_grows f drop l n a h
    constructor <;> linarith only [pos,cap,b,c,rising]

theorem strict (f : ℕ → ℚ) (drop : StrictAnti (fun i => f i-f (i+1)))
    (l n : ℕ) {a b : ℕ} (ab : a<b) (bn : b≤n) : centered f l n a < centered f l n b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have rising := sub_pos.mp (step f drop l n b (by omega)).1
    by_cases h : a=b
    · simpa [h] using rising
    · exact (ih (by omega) (by omega)).trans rising

#print axioms strict

end OMA.AlternatingCentered262136

import RankThreePowerCut245212
import RankThreeEightMoving245212

/-! The high-side Euler cutoff makes the long suffix of a line certificate
automatic. Existing callers can keep requesting their older bounds. -/
namespace OMA.HighLineCutoff245212
open Nat OMA.Smooth245212
open OMA.Large245212 (wt tax)
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeEightMoving245212 (line)
open OMA.RankThreeEightSweep245212 (sweep)
open OMA.RankThreePowerCut245212 (cutoff bounded)
open private OMA.Large245212.moments from LargeExact245212

private theorem beyond_cutoff {A S T p R b : ℕ} (pp : p.Prime)
    (excess : 2*T*(p-1)<A*p) (late : cutoff A (2*T) p<b) : line A S T p R b=true := by
  have scale : X p (some b)*(tax p b:ℚ)=(wt p b:ℚ) := by
    simpa only [tax,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
      (OMA.Large245212.moments pp b).2] using x_factor pp b
  have mass : 2*(T*tax p b)≤A*wt p b := by
    by_contra! short
    have inequality : (2:ℚ)*T*tax p b>(A:ℚ)*wt p b := by
      exact_mod_cast (by rw [mul_assoc]; omega : A*wt p b<2*T*tax p b)
    have positive : (0:ℚ)<tax p b := by
      unfold tax
      exact_mod_cast Nat.mul_pos (Nat.succ_pos b) (pow_pos pp.pos b)
    have just : (A:ℚ)*X p (some b)<2*T := by
      apply (mul_lt_mul_iff_of_pos_right positive).mp
      calc
        (A:ℚ)*X p (some b)*tax p b = (A:ℚ)*wt p b := by rw [mul_assoc,scale]
        _ < 2*T*tax p b := inequality
    have one : X 2 (some 0)=1 := by decide +kernel
    have full : (A:ℚ)*(X p (some b)*X 2 (some 0))<(2*T:ℕ) := by
      simpa only [one,mul_one,Nat.cast_mul,Nat.cast_ofNat] using just
    exact late.not_ge (bounded pp prime_two excess full)
  simp only [line,sweep,Nat.sub_eq_zero_of_le mass,if_true]

/-- The same line checker is identically true past the sharper exponent
cutoff. An unchanged caller may still ask for the older, wider interval. -/
theorem cover {A S T p R lo hi : ℕ} (pp : p.Prime) (excess : 2*T*(p-1)<A*p)
    (short : every lo (min hi (cutoff A (2*T) p)) (line A S T p R)=true) :
    every lo hi (line A S T p R)=true := by
  apply List.all_eq_true.mpr
  intro b bm
  by_cases late : cutoff A (2*T) p<b
  · exact beyond_cutoff pp excess late
  · obtain ⟨left,right⟩ := List.mem_range'_1.mp bm
    exact List.all_eq_true.mp short b (List.mem_range'_1.mpr ⟨left,by omega⟩)

#print axioms cover
end OMA.HighLineCutoff245212

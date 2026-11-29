import BernoulliDiskFinite284849
import BernoulliDiskCount284849

namespace OMA.BernoulliDiskTable284849

open Finset Polynomial OMA.BernoulliDiskFinite284849 OMA.BernoulliDisk284849

def table : List ℚ := [1,-1/2,1/6,0,-1/30,0,1/42,0,-1/30,0,5/66,0,-691/2730,
  0,7/6,0,-3617/510,0,43867/798,0,-174611/330,0,854513/138,0,
  -236364091/2730,0,8553103/6,0,-23749461029/870]
def B (n : ℕ) : ℚ := table[n]?.getD 0

private theorem rec_valid (j : Fin 28) :
    (∑ i∈range (j.val+2), ((j.val+2).choose i:ℚ)*B i)=0 := by
  revert j
  decide +kernel

theorem correct (n : ℕ) (hn : n≤28) : _root_.bernoulli n=B n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => norm_num [B,table]
    | succ j =>
      have a := _root_.sum_bernoulli (j+2)
      have b := rec_valid ⟨j,by omega⟩
      change (∑ i∈range (j+2), ((j+2).choose i:ℚ)*B i)=0 at b
      rw [sum_range_succ] at a b
      have eqn : (∑ i∈range (j+1), ((j+2).choose i:ℚ)*_root_.bernoulli i)=
          ∑ i∈range (j+1), ((j+2).choose i:ℚ)*B i := by
        apply sum_congr rfl;intro i hi
        rw [ih i (mem_range.mp hi) (by have := mem_range.mp hi;omega)]
      rw [eqn,if_neg (by omega)] at a
      have pos : 0<((j+2).choose (j+1):ℚ) := by exact_mod_cast Nat.choose_pos (by omega : j+1≤j+2)
      nlinarith

def terms (n : ℕ) : List ℚ := (List.range (n+1)).map (fun j => B (n-j)*n.choose j)

private theorem polynomial_coeff (s : List ℚ) (i : ℕ) : (polynomial s).coeff i=s[i]?.getD 0 := by
  induction s generalizing i with
  | nil => simp [polynomial]
  | cons a s ih =>
    cases i with
    | zero => simp [polynomial]
    | succ i => simp [polynomial,Polynomial.coeff_X_mul,ih]

theorem real_polynomial {n : ℕ} (hn : n≤28) : P (terms n)=poly n := by
  apply congrArg (Polynomial.map (algebraMap ℚ ℂ))
  ext i
  rw [polynomial_coeff,Polynomial.coeff_bernoulli]
  by_cases hi : i≤n
  · rw [if_pos hi,correct _ (by omega)]
    simp [terms,hi]
  · rw [if_neg hi]
    have outside : (List.range (n+1)).length ≤ i := by simp;omega
    simp [terms,List.getElem?_eq_none outside]

theorem finite_count {n v : ℕ} {cs : Finset Point} {M r : ℚ} (hn : n≤28)
    (rp : 0<r) (rs : r<1) (pass : checked M r (terms n) cs) (card : n≤cs.card)
    (expected : (cs.filter (inside r)).card=v) : count n=v := by
  have id := real_polynomial hn
  have non : poly n≠0 := by
    intro h
    have bad := congrArg (fun p : Polynomial ℂ => p.coeff n) h
    simp [poly,Polynomial.coeff_bernoulli] at bad
  have deg : (poly n).natDegree≤n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    simp [poly,Polynomial.coeff_bernoulli,not_le.mpr hj]
  have nzero : P (terms n) ≠ 0 := by simpa only [id] using non
  have dsize : (P (terms n)).natDegree ≤ cs.card := by simpa only [id] using deg.trans card
  have result := count_certificate rp rs pass nzero dsize
  simpa only [id,count,expected] using result

end OMA.BernoulliDiskTable284849

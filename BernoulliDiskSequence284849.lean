import BernoulliDiskRows284849
import Mathlib.RingTheory.PowerSeries.Basic

/-! Exact values, the sharp periodic tail, and Barker's rational generating function. -/
namespace OMA.BernoulliDiskSequence284849

open OMA.BernoulliDisk284849 OMA.BernoulliDiskRows284849

def model (n : ℕ) : ℕ :=
  if n<18 then [0,1,2,2,3,3,4,4,5,5,6,6,7,5,6,6,5,5][n]?.getD 0
  else if n%4=1 then 3 else 4

theorem exact_count (n : ℕ) : count n=model n := by
  by_cases large : 29≤n
  · simpa [model,show ¬n<18 by omega] using large_count large
  · interval_cases n
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · exact c9
    · exact c10
    · exact c11
    · exact c12
    · exact c13
    · exact c14
    · exact c15
    · exact c16
    · exact c17
    · exact c18
    · exact c19
    · exact c20
    · exact c21
    · exact c22
    · exact c23
    · exact c24
    · exact c25
    · exact c26
    · exact c27
    · exact c28

theorem periodic_formula {n : ℕ} (hn : 18≤n) :
    count n=if n%4=1 then 3 else 4 := by simp [exact_count,model,hn.not_gt]

theorem period_four {n : ℕ} (hn : 22≤n) : count n=count (n-4) := by
  rw [periodic_formula (by omega),periodic_formula (by omega)]
  rw [show n%4=(n-4)%4 by omega]

theorem sharp : count 17=5 ∧ count 21≠count 17 := by rw [c17,c21]; decide

/-- Ascending integer coefficients of Barker's numerator, including its zero constant. -/
def numerator : List ℤ := [0,1,2,2,3,2,2,2,2,2,2,2,2,0,0,0,-2,0,-2,-2,-1,-2]

theorem generating_function :
    (1-PowerSeries.X^4) * (PowerSeries.mk fun n => (count n:ℤ)) =
      PowerSeries.mk (fun n => numerator[n]?.getD 0) := by
  ext n
  simp only [sub_mul,one_mul,map_sub,PowerSeries.coeff_mk,PowerSeries.coeff_X_pow_mul']
  by_cases hn : 22≤n
  · rw [if_pos (by omega),period_four hn,sub_self]
    have past : numerator.length≤n := by simpa [numerator] using hn
    rw [List.getElem?_eq_none past];rfl
  · simp only [exact_count]
    interval_cases n <;> decide

end OMA.BernoulliDiskSequence284849

import OMAStatements.S_mo_91183
import Mathlib

open OMA.S_mo_91183

/-!
Points (1,0), (2,0), (2,1) give the column m = (1, 2, 2) with compact SVD u = (1/3, 2/3, 2/3), s = 3, v = 1. The exact fit z = (1, 2, 2) has loss 0, while the proposed factor u·√s has loss 4.
-/

theorem OMA.solution : type_of% @OMA.S_mo_91183.main := by
  refine ⟨![(1, 0), (2, 0), (2, 1)], ![1 / 3, 2 / 3, 2 / 3], ![1, 2, 2], 3, 1,
    ?_, by norm_num, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Prod.ext_iff] <;> norm_num at h
  · simp [Fin.sum_univ_three]
    norm_num
  · intro i
    fin_cases i <;> simp [column] <;> norm_num
  · simp [loss, column, Fin.sum_univ_three]
  · simp only [loss, column, Fin.sum_univ_three]
    simp
    ring_nf
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, h3]
    norm_num

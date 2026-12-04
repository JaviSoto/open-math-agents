import OMAStatements.S_mo_352808
import Mathlib

open OMA.S_mo_352808

/-!
The magnitude of the ADR Cartan matrix is 1.
Subtracting each row from the next turns `cartan m h` into the upper unitriangular matrix
`D i j = [i ≤ j] h (j - i)` (diagonal `h 0 = 1`), so `det = 1` and the matrix is invertible.
Column 0 is all ones (`h 0 = 1`), so `C⁻¹ 1 = e₀`, and the sum of all entries of `C⁻¹` is
`Σ_k (C⁻¹ 1)_k = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_352808.main := by
  intro m hm h h0
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set C := cartan (n + 1) h with hC
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    fun i j => if i.val ≤ j.val then (h (j.val - i.val) : ℚ) else 0
  have hdet : C.det = 1 := by
    rw [Matrix.det_eq_of_forall_row_eq_smul_add_pred (B := D) (fun _ => 1)]
    · rw [Matrix.det_of_isUpperTriangular]
      · simp [D, h0]
      · intro i j hij
        have hij' : j.val < i.val := hij
        simp only [D]
        rw [if_neg (by omega)]
    · intro j
      simp [C, D, cartan]
    · intro i j
      simp only [C, D, cartan, Fin.val_succ, Fin.val_castSucc, one_mul]
      by_cases hij : i.val + 1 ≤ j.val
      · rw [if_pos hij, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
        have e : j.val - (i.val + 1) + 1 = j.val - i.val := by omega
        rw [e]
      · rw [if_neg hij, zero_add]
        have e1 : j.val - (i.val + 1) = 0 := by omega
        have e2 : j.val - i.val = 0 := by omega
        rw [e1, e2]
  have hu : IsUnit C.det := by rw [hdet]; exact isUnit_one
  have hinv := Matrix.nonsing_inv_mul C hu
  let e0 : Fin (n + 1) → ℚ := Pi.single 0 1
  have hCe : C.mulVec e0 = fun _ => 1 := by
    funext k
    simp [e0, C, cartan, Matrix.mulVec, dotProduct, Pi.single_apply, h0]
  have hv : C⁻¹.mulVec (fun _ => (1 : ℚ)) = e0 := by
    rw [← hCe, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  unfold magnitude
  calc ∑ k, ∑ t, C⁻¹ k t = ∑ k, (C⁻¹.mulVec (fun _ => (1 : ℚ))) k := by
        simp [Matrix.mulVec, dotProduct]
    _ = ∑ k, e0 k := by rw [hv]
    _ = 1 := by simp [e0]

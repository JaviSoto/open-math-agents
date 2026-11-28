import Mathlib

/-! A positive linear perturbation of an integer cannot be arbitrarily
small when its exponent grows. Handle the zero integer separately. -/
namespace OMA.OnePrimeLinearGap245212

theorem separation {C E : ℤ} {L Y : ℚ} {B M : ℕ}
    (positive : 0<L) (unitLower : 1≤(B:ℚ)*Y) (upper : (B:ℚ)*Y≤2)
    (magnitude : E.natAbs≤M) (size : 4*(M+1)≤B)
    (identity : L=(C:ℚ)+(E:ℚ)*Y) :
    (C=0 → 1≤(B:ℚ)*L) ∧ (C≠0 → 1≤2*L) := by
  have bp : (0:ℚ)<B:=by exact_mod_cast (show 0<B by omega)
  have yp : 0<Y:=by by_contra! no; have := mul_nonpos_of_nonneg_of_nonpos bp.le no; linarith
  have eh : (E:ℚ)≤M := by exact_mod_cast (show E≤(M:ℤ) by omega)
  have el : -(M:ℚ)≤E := by exact_mod_cast (show -(M:ℤ)≤E by omega)
  have bm : (4:ℚ)*M≤B := by exact_mod_cast (show 4*M≤B by omega)
  have delta : 2*(M:ℚ)*Y≤1 := by
    apply (mul_le_mul_iff_of_pos_right bp).mp
    nlinarith only [mul_le_mul_of_nonneg_left upper (by positivity : 0≤2*(M:ℚ)),bm]
  constructor
  · intro zero
    have ep : 0<E := by
      by_contra! non; have ee : (E:ℚ)≤0 := by exact_mod_cast non
      have := mul_nonpos_of_nonpos_of_nonneg ee yp.le
      simp only [zero,Int.cast_zero,zero_add] at identity; linarith
    have e1 : (1:ℚ)≤E := by exact_mod_cast (show (1:ℤ)≤E by omega)
    have le := mul_le_mul_of_nonneg_right e1 yp.le
    simp only [zero,Int.cast_zero,zero_add] at identity
    rw [identity]; exact unitLower.trans (mul_le_mul_of_nonneg_left (by simpa using le) bp.le)
  · intro non
    have cpos : 0<C := by
      by_contra! neg
      have le : (C:ℚ)≤-1 := by exact_mod_cast (show C≤(-1:ℤ) by omega)
      have bound:=mul_le_mul_of_nonneg_right eh yp.le
      linarith
    have c1 : (1:ℚ)≤C := by exact_mod_cast (show (1:ℤ)≤C by omega)
    have bound:=mul_le_mul_of_nonneg_right el yp.le
    nlinarith only [identity,c1,bound,delta]

#print axioms separation
end OMA.OnePrimeLinearGap245212

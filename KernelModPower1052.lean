import Mathlib

/-! Exact modular powers in logarithmically many squarings, with a kernel
proof. Avoid constructing the enormous integer power just to reduce it. -/
namespace OMA.KernelModPower1052

def residue (m b : ℕ) (e : ℕ) : ℕ :=
  if h : e=0 then 1%m else
    let r:=residue m b (e/2)
    (r*r*(if e%2=0 then 1 else b))%m
termination_by e
decreasing_by omega

theorem correct (m b e : ℕ) : residue m b e=b^e%m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases z : e=0
    · subst e; simp [residue]
    have half:=ih (e/2) (by omega)
    have bit : (if e%2=0 then 1 else b)=b^(e%2) := by
      by_cases zero:e%2=0
      · simp [zero]
      · simp [show e%2=1 by omega]
    rw [residue,dif_neg z,bit,half]
    conv_rhs => rw [show e=e/2+e/2+e%2 by omega,pow_add,pow_add]
    have congr : b^(e/2)%m ≡ b^(e/2) [MOD m] := Nat.mod_modEq ..
    exact (congr.mul congr).mul (Nat.ModEq.refl _)

#print axioms correct
end OMA.KernelModPower1052

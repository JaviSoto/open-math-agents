import AlternatingMidpoint262136
import AlternatingExponent262136

/-! A collision through a fixed index imposes finite bounds on the
progression and exponent parameters in the registered statement. -/
namespace OMA.AlternatingParameters262136

open OMA.S_oeis_a262136

theorem bounds {u v m r n j k s t : ℕ} (vu : v < u) (cop : u.Coprime v)
    (mp : 0 < m) (r1 : r ≤ 1) (ja : Adm2 u v j k) (sa : Adm2 u v s t)
    (order : j ≤ s) (diff : (j,k)≠(s,t)) (kn : k ≤ n) (tn : t ≤ n)
    (hit : Int.fract (T u v m r j k) = Int.fract (T u v m r s t)) :
    j < s ∧ u/u.gcd m ≤ n-j ∧ (m=1 ∨ m<j) ∧ u ≤ m*(n-j) := by
  have js : j < s := by
    by_contra! no
    have eq : s=j := by omega
    subst s
    have kt : k≠t := fun h => diff (h ▸ rfl)
    exact AlternatingMidpoint262136.same_start_intervals vu mp r1 ja.1 ja.2.1 sa.2.1 kt hit
  have step : u/u.gcd m ≤ n-j := by
    by_contra! wide
    exact AlternatingMidpoint262136.bounded_progression vu cop mp r1 ja sa order diff kn tn wide hit
  have power : m=1 ∨ m<j := by
    by_cases one : m=1
    · exact Or.inl one
    · exact Or.inr (AlternatingExponent262136.original vu (by omega) r1 ja sa js hit).2.2
  have large : u ≤ m*(n-j) := by
    have g := Nat.le_of_dvd mp (Nat.gcd_dvd_right u m)
    have h := Nat.mul_le_mul g step
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left u m)] at h
    exact h
  exact ⟨js,step,power,large⟩

#print axioms bounds

end OMA.AlternatingParameters262136

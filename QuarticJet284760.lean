import Mathlib

/-! The first-order local congruence for restricted integral power series over ℤ_p. -/
namespace OMA.QuarticJet284760
open Filter Finset
variable {p : ℕ} [Fact p.Prime]

noncomputable def value (c : ℕ → ℤ_[p]) (x : ℤ_[p]) := ∑' i, c i * x^i
noncomputable def slope (c : ℕ → ℤ_[p]) (x : ℤ_[p]) := ∑' i, c i * (x^(i-1) * i)

private theorem bounded (c f : ℕ → ℤ_[p]) (hc : Summable fun i => ‖c i‖) :
    Summable (fun i => c i*f i) :=
  Summable.of_norm_bounded hc fun i => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

/-- Translation by a multiple of p^a is exactly linear to precision p^(2a). -/
theorem jet (c : ℕ → ℤ_[p]) (hc : Summable fun i => ‖c i‖) (x h : ℤ_[p]) (a : ℕ)
    (dv : (p : ℤ_[p])^a ∣ h) :
    (p : ℤ_[p])^(2*a) ∣ value c (x+h) - slope c x*h - value c x := by
  let I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p])^(2*a)}
  have closed : IsClosed (I : Set ℤ_[p]) := by
    have eq : (I : Set ℤ_[p]) = {z : ℤ_[p] | ‖z‖ ≤ (p:ℝ)^(-(2*a):ℤ)} :=
      Set.ext fun z => (PadicInt.norm_le_pow_iff_mem_span_pow z (2*a)).symm
    rw [eq]
    exact isClosed_le continuous_norm continuous_const
  have big : (p:ℤ_[p])^(2*a) ∣ h^2 := by
    rw [mul_comm 2 a,pow_mul]
    exact pow_dvd_pow_of_dvd dv 2
  have term (i : ℕ) : c i*(x+h)^i - (c i*(x^(i-1)*i))*h - c i*x^i ∈ I := by
    apply Ideal.mem_span_singleton.mpr
    convert! dvd_mul_of_dvd_right (big.trans (sq_dvd_add_pow_sub_sub h x i)) (c i) using 1
    ring
  have lim := (((bounded c (fun i => (x+h)^i) hc).hasSum.sub
    ((bounded c (fun i => x^(i-1)*i) hc).hasSum.mul_right h)).sub
    (bounded c (fun i => x^i) hc).hasSum)
  apply Ideal.mem_span_singleton.mp
  exact closed.mem_of_tendsto lim (Eventually.of_forall (fun J => I.sum_mem (fun i _ => term i)))

/-- The quadratic divisibility condition on the full series is exactly the condition
on its value and slope at the center. -/
theorem linear_test (c : ℕ → ℤ_[p]) (hc : Summable fun i => ‖c i‖) (x h : ℤ_[p]) (a : ℕ)
    (dv : (p : ℤ_[p])^a ∣ h) :
    (p : ℤ_[p])^(2*a) ∣ value c (x+h) ↔
    (p : ℤ_[p])^(2*a) ∣ value c x + slope c x*h := by
  have j := jet c hc x h a dv
  have k : (p : ℤ_[p])^(2*a) ∣ value c (x+h) - (value c x+slope c x*h) := by
    convert! j using 1
    ring
  exact dvd_iff_dvd_of_dvd_sub k

#print axioms linear_test

private theorem power_unit {j m : ℕ} (u : ℤ_[p]ˣ) :
    (p:ℤ_[p])^m ∣ (p:ℤ_[p])^j * u ↔ m ≤ j := by
  rw [u.isUnit.dvd_mul_right, ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation _ (pow_ne_zero _ (NeZero.ne _))]
  simp

/-- Compare the valuations of two nonzero terms. When the individual terms would
fail, cancellation is possible on only one sphere, at a single unit residue. -/
theorem annuli (A B a : ℕ) (u v w : ℤ_[p]ˣ) :
    (p:ℤ_[p])^(2*a) ∣ (p:ℤ_[p])^A * u + (p:ℤ_[p])^(B+a) * (v*w : ℤ_[p]ˣ) ↔
    (2*a ≤ A ∧ a ≤ B) ∨ (A = B+a ∧ B < a ∧
      (p:ℤ_[p])^(2*a-A) ∣ (u:ℤ_[p]) + (v*w : ℤ_[p]ˣ)) := by
  let x : ℤ_[p] := (p:ℤ_[p])^A * u
  let y : ℤ_[p] := (p:ℤ_[p])^(B+a) * (v*w : ℤ_[p]ˣ)
  have xlaw (i : ℕ) : (p:ℤ_[p])^i ∣ x ↔ i≤A := power_unit u
  have ylaw (i : ℕ) : (p:ℤ_[p])^i ∣ y ↔ i≤B+a := power_unit (v*w)
  have eqcase (e : A=B+a) (small : B<a) :
      (p:ℤ_[p])^(2*a) ∣ x+y ↔ (p:ℤ_[p])^(2*a-A) ∣ (u:ℤ_[p]) + (v*w : ℤ_[p]ˣ) := by
    have cut : A+(2*a-A)=2*a := by omega
    have fac : x+y = (p:ℤ_[p])^A * ((u:ℤ_[p]) + (v*w : ℤ_[p]ˣ)) := by
      dsimp [x,y];rw [← e,mul_add]
    rw [fac,show (p:ℤ_[p])^(2*a)=(p:ℤ_[p])^A*p^(2*a-A) by rw [← pow_add,cut]]
    exact mul_dvd_mul_iff_left (pow_ne_zero A (NeZero.ne (p:ℤ_[p])))
  change (p:ℤ_[p])^(2*a) ∣ x+y ↔ _
  constructor
  · intro test
    by_cases good : 2*a≤A ∧ a≤B
    · exact Or.inl good
    · have eq : A=B+a := by
        by_contra ne
        rcases lt_or_gt_of_ne ne with lt|gt
        · have lo : A+1≤2*a := by omega
          have d := (pow_dvd_pow (p:ℤ_[p]) lo).trans test
          have last := (dvd_add_left ((ylaw (A+1)).mpr (by omega))).mp d
          have := (xlaw (A+1)).mp last
          omega
        · have lo : B+a+1≤2*a := by omega
          have d := (pow_dvd_pow (p:ℤ_[p]) lo).trans test
          have last := (dvd_add_right ((xlaw (B+a+1)).mpr (by omega))).mp d
          have := (ylaw (B+a+1)).mp last
          omega
      have small : B<a := by omega
      exact Or.inr ⟨eq,small,(eqcase eq small).mp test⟩
  · rintro (⟨lhs,rhs⟩|⟨eq,small,last⟩)
    · exact dvd_add ((xlaw _).mpr lhs) ((ylaw _).mpr (by omega))
    · exact (eqcase eq small).mpr last

#print axioms annuli

/-- A single modulus detects the inequality at all nonzero inputs, even when the
first two Taylor coefficients both vanish. The modulus need not be known effectively. -/
theorem finite_modulus (U V : ℤ_[p]) : ∃ N : ℕ, ∀ (a b : ℕ) (w z : ℤ_[p]ˣ),
    (p:ℤ_[p])^N ∣ (p:ℤ_[p])^a*w - (p:ℤ_[p])^b*z →
    ((p:ℤ_[p])^(2*a) ∣ U+V*((p:ℤ_[p])^a*w) ↔
      (p:ℤ_[p])^(2*b) ∣ U+V*((p:ℤ_[p])^b*z)) := by
  classical
  by_cases zero : U=0 ∧ V=0
  · obtain ⟨rfl,rfl⟩ := zero
    exact ⟨0,by simp⟩
  let T := if U=0 then V.valuation else U.valuation
  have bound (a : ℕ) (w : ℤ_[p]ˣ) (hit : (p:ℤ_[p])^(2*a) ∣ U+V*((p:ℤ_[p])^a*w)) :
      a ≤ T := by
    by_cases u0 : U=0
    · have v0 : V ≠ 0 := fun h => zero ⟨u0,h⟩
      let v := PadicInt.unitCoeff v0
      have fac : U+V*((p:ℤ_[p])^a*w) = (p:ℤ_[p])^(V.valuation+a)*(v*w : ℤ_[p]ˣ) := by
        simp only [u0,zero_add,pow_add,Units.val_mul]
        calc V * _ = ((v:ℤ_[p])*p^V.valuation)*((p:ℤ_[p])^a*w) := by
              nth_rw 1 [PadicInt.unitCoeff_spec v0]
             _ = _ := by ring
      have val := (power_unit (v*w)).mp (fac ▸ hit)
      simp [T,u0];omega
    · simp [T,u0]
      by_contra! le
      have dv : (p:ℤ_[p])^(U.valuation+1) ∣ V*((p:ℤ_[p])^a*w) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
      have both := (pow_dvd_pow (p:ℤ_[p]) (by omega : U.valuation+1 ≤ 2*a)).trans hit
      have only := (dvd_add_left dv).mp both
      rw [← Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ u0] at only
      omega
  refine ⟨2*(T+1),?_⟩
  have send (a b : ℕ) (w z : ℤ_[p]ˣ)
      (eq : (p:ℤ_[p])^(2*(T+1)) ∣ (p:ℤ_[p])^a*w - (p:ℤ_[p])^b*z)
      (hit : (p:ℤ_[p])^(2*a) ∣ U+V*((p:ℤ_[p])^a*w)) :
      (p:ℤ_[p])^(2*b) ∣ U+V*((p:ℤ_[p])^b*z) := by
    have small := bound a w hit
    have same (j : ℕ) (le : j ≤ 2*(T+1)) : j ≤ a ↔ j ≤ b :=
      (power_unit w).symm.trans ((dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow _ le).trans eq)).trans
        (power_unit z))
    have ab := (same a (by omega)).mp le_rfl
    have ba := (same (a+1) (by omega)).mpr.mt (by omega)
    obtain rfl : a=b := by omega
    have de := (pow_dvd_pow (p:ℤ_[p]) (by omega : 2*a≤2*(T+1))).trans eq
    apply (dvd_iff_dvd_of_dvd_sub _).mp hit
    convert! dvd_mul_of_dvd_right de V using 1
    ring
  intro a b w z eq
  exact ⟨send a b w z eq,send b a z w ((dvd_neg.mpr eq) |> (by simpa only [neg_sub] using ·))⟩

#print axioms finite_modulus
end OMA.QuarticJet284760

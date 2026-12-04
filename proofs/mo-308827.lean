import OMAStatements.S_mo_308827
import Mathlib

open OMA.S_mo_308827

/-!
Probabilistic heuristics vs. squares of the form n² + 1.
For `n > 0`, `n² < n² + 1 < (n + 1)²`, so `n² + 1` is never a square. The heuristic
probabilities `n / (n² + 1)` dominate `1 / (2 (n + 1))` after a shift and so are not summable.
Hence for independent events with these probabilities the second Borel–Cantelli lemma
(`measure_limsup_eq_one`) gives infinitely many occurrences almost surely.
-/

theorem OMA.solution : type_of% @OMA.S_mo_308827.main := by
  have hns : ¬ Summable (fun n : ℕ => (n : ℝ) / ((n : ℝ) ^ 2 + 1)) := by
    intro hs
    have hs1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1)) :=
      (summable_nat_add_iff 1).mpr hs
    have hle : ∀ n : ℕ, (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) ≤
        ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1) := by
      intro n
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      rw [show (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) = 1 / (2 * ((n + 1 : ℕ) : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hh : Summable (fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hle hs1
    have hh2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := by
      have := hh.mul_left 2
      simpa [← mul_assoc] using this
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hh2)
  refine ⟨fun n hn => ?_, hns, fun Ω _ μ _ s hsm hind hμ => ?_⟩
  · rintro ⟨k, hk⟩
    have h1 : n < k := by nlinarith
    have h2 : k < n + 1 := by nlinarith
    omega
  · apply ProbabilityTheory.measure_limsup_eq_one hsm hind
    simp only [hμ]
    by_contra htop
    have hsum := ENNReal.summable_toReal htop
    apply hns
    refine hsum.congr fun n => ?_
    rw [ENNReal.toReal_ofReal (by positivity)]

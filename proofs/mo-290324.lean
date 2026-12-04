import OMAStatements.S_mo_290324
import Mathlib

open scoped BigOperators
open OMA.S_mo_290324

/-!
Expansion of the trigonometric integral as a double series.
The cosine moments satisfy the reduction `M (n+2) = (n+1)/(n+2) * M n` (from `integral_cos_pow`,
boundary terms vanish on [0, 2π]), which matches `cosineMoment`. Pointwise, the integrand is the
Cauchy product of the sine series and the geometric series in `-b cos φ`; every term is bounded by
`|c i| * |b|^j`, which is summable, so dominated convergence exchanges sum and integral.
-/

theorem OMA.solution : type_of% @OMA.S_mo_290324.main := by
  intro a b hb1 hb0
  have hmom : ∀ d : ℕ, ∫ φ in (0 : ℝ)..2 * Real.pi, Real.cos φ ^ d = cosineMoment d := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      match d, ih with
      | 0, _ => simp [cosineMoment]
      | 1, _ => simp [cosineMoment]
      | n + 2, ih =>
        rw [integral_cos_pow, ih n (by omega)]
        simp only [Real.sin_zero, Real.sin_two_pi, mul_zero, sub_zero, zero_div, zero_add]
        unfold cosineMoment
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have h1 : (m + m + 2) % 2 = 0 := by omega
          have h2 : (m + m) % 2 = 0 := by omega
          have h3 : (m + m + 2) / 2 = m + 1 := by omega
          have h4 : (m + m) / 2 = m := by omega
          rw [if_pos h1, if_pos h2, h3, h4, Finset.prod_range_succ]
          push_cast
          ring
        · have h1 : ¬ (2 * m + 1 + 2) % 2 = 0 := by omega
          have h2 : ¬ (2 * m + 1) % 2 = 0 := by omega
          rw [if_neg h1, if_neg h2]
          simp
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ,
      c = fun i => (-1) ^ i * a ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ) := ⟨_, rfl⟩
  have hbabs : |b| < 1 := abs_lt.mpr ⟨hb1, by linarith⟩
  let F : ℕ × ℕ → ℝ → ℝ := fun ij φ =>
    (c ij.1 * Real.cos φ ^ (2 * ij.1 + 1)) * ((-b) ^ ij.2 * Real.cos φ ^ ij.2)
  have hterm : ∀ ij : ℕ × ℕ, ∫ φ in (0 : ℝ)..2 * Real.pi, F ij φ =
      c ij.1 * (-b) ^ ij.2 * cosineMoment (2 * ij.1 + 1 + ij.2) := by
    intro ij
    rw [← hmom, ← intervalIntegral.integral_const_mul]
    congr 1
    ext φ
    simp only [F]
    ring
  have hsumc : Summable fun i => |c i| := by
    have hinj : Function.Injective (fun i : ℕ => 2 * i + 1) := fun x y h => by simpa using h
    refine ((Real.summable_pow_div_factorial |a|).comp_injective hinj).congr fun i => ?_
    simp [hc, abs_div, abs_mul, abs_pow]
  have hsum : Summable fun ij : ℕ × ℕ => |c ij.1| * |b| ^ ij.2 :=
    hsumc.mul_of_nonneg (summable_geometric_of_lt_one (abs_nonneg b) hbabs)
      (fun _ => abs_nonneg _) (fun _ => pow_nonneg (abs_nonneg _) _)
  have hbound : ∀ ij φ, ‖F ij φ‖ ≤ |c ij.1| * |b| ^ ij.2 := by
    intro ij φ
    simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg]
    have hc1 : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
    have p1 : |Real.cos φ| ^ (2 * ij.1 + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hc1
    have p2 : |Real.cos φ| ^ ij.2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hc1
    calc |c ij.1| * |Real.cos φ| ^ (2 * ij.1 + 1) * (|b| ^ ij.2 * |Real.cos φ| ^ ij.2)
        ≤ |c ij.1| * 1 * (|b| ^ ij.2 * 1) := by gcongr
      _ = |c ij.1| * |b| ^ ij.2 := by ring
  have hpt : ∀ φ : ℝ, HasSum (fun ij => F ij φ)
      (Real.sin (a * Real.cos φ) / (1 + b * Real.cos φ)) := by
    intro φ
    have h1 := Real.hasSum_sin (a * Real.cos φ)
    have hr : |(-b) * Real.cos φ| < 1 := by
      rw [abs_mul, abs_neg]
      calc |b| * |Real.cos φ| ≤ |b| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (abs_nonneg b)
        _ < 1 := by linarith
    have h2 := hasSum_geometric_of_abs_lt_one hr
    have hfeq : (fun ij : ℕ × ℕ => F ij φ) = fun ij =>
        ((-1) ^ ij.1 * (a * Real.cos φ) ^ (2 * ij.1 + 1) / ((2 * ij.1 + 1).factorial : ℝ)) *
          ((-b) * Real.cos φ) ^ ij.2 := by
      funext ij
      simp only [F, hc, mul_pow]
      ring
    have hs : Summable fun ij : ℕ × ℕ =>
        ((-1) ^ ij.1 * (a * Real.cos φ) ^ (2 * ij.1 + 1) / ((2 * ij.1 + 1).factorial : ℝ)) *
          ((-b) * Real.cos φ) ^ ij.2 := by
      rw [← hfeq]
      exact Summable.of_norm_bounded hsum (fun ij => hbound ij φ)
    have := h1.mul h2 hs
    have e : Real.sin (a * Real.cos φ) / (1 + b * Real.cos φ) =
        Real.sin (a * Real.cos φ) * (1 - -b * Real.cos φ)⁻¹ := by
      rw [div_eq_mul_inv]
      congr 2
      ring
    rw [hfeq, e]
    exact this
  have key : HasSum (fun ij => ∫ φ in (0 : ℝ)..2 * Real.pi, F ij φ)
      (∫ φ in (0 : ℝ)..2 * Real.pi, Real.sin (a * Real.cos φ) / (1 + b * Real.cos φ)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun ij _ => |c ij.1| * |b| ^ ij.2)
    · intro ij
      exact (show Continuous (F ij) by simp only [F]; fun_prop).aestronglyMeasurable
    · intro ij
      exact Filter.Eventually.of_forall fun φ _ => hbound ij φ
    · exact Filter.Eventually.of_forall fun φ _ => hsum
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun φ _ => hpt φ
  convert key using 1
  funext ij
  rw [hterm ij, hc]

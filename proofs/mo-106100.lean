import OMAStatements.S_mo_106100
import Mathlib

/-!
The proposed inclusion fails in this rank-one instance. The orbit consists of the real slopes
`g₁₀ / g₀₀`, so every curve in it near `0` is real-valued. Its velocity `v` is therefore real
(the imaginary part has derivative `0`), and `(v, conj v) = (v, v)`. All velocities lie in the
diagonal `{p | p.1 = p.2}`, a `ℂ`-submodule, so their span does too. But the holomorphic direction
`(1, 0)` is not diagonal.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106100.main) := by
  intro h
  simp only at h
  let D : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (LinearMap.fst ℂ ℂ ℂ - LinearMap.snd ℂ ℂ ℂ)
  have hD : ∀ p : ℂ × ℂ, p ∈ D ↔ p.1 = p.2 := by
    intro p; simp [D, sub_eq_zero]
  have hsub : Submodule.span ℂ {p : ℂ × ℂ | ∃ c : ℝ → ℂ, ∃ v : ℂ,
      c 0 = 0 ∧ (∀ᶠ t in nhds (0 : ℝ), c t ∈ {z | ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 ∧
        z = ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) /
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ)}) ∧
      HasDerivAt c v 0 ∧ p = (v, star v)} ≤ D := by
    rw [Submodule.span_le]
    rintro p ⟨c, v, -, hev, hc, rfl⟩
    rw [SetLike.mem_coe, hD]
    have him : ∀ᶠ t in nhds (0 : ℝ), (c t).im = 0 := by
      filter_upwards [hev] with t ht
      obtain ⟨g, -, hz⟩ := ht
      rw [hz, ← Complex.ofReal_div, Complex.ofReal_im]
    have hd : HasDerivAt (fun t => (c t).im) v.im 0 := by
      have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
      exact this
    have h0 : HasDerivAt (fun t => (c t).im) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq him
    have hvim : v.im = 0 := hd.unique h0
    apply Complex.ext <;> simp [hvim]
  have h10 := hsub (h (show ((1 : ℂ), (0 : ℂ)) ∈ {p : ℂ × ℂ | p.2 = 0} from rfl))
  rw [hD] at h10
  exact one_ne_zero h10

import OMAStatements.S_mo_235272
import Mathlib

/-!
Convergence at continuity points is preserved by addition at `(f, g)` exactly when every
continuity point of `f + g` is a continuity point of both `f` and `g`.

* If this holds and `t` is a continuity point of `f + g`, then `uₙ(t) → f(t)` and `vₙ(t) → g(t)`,
  so `(uₙ + vₙ)(t) → (f + g)(t)`.
* If `f + g` is continuous at `t` but `f` is not (then neither is `g`), let `uₙ = f + 1_{[t, t+1/(n+1))}`
  (càdlàg) and `vₙ = g`. At every continuity point `s ≠ t` of `f` the bump is eventually `0`, so
  `uₙ → f` and `vₙ → g` at continuity points, while `(uₙ + vₙ)(t) = f(t) + g(t) + 1` for all `n`,
  so the sums do not converge to `f + g` at the continuity point `t`.

In particular addition does not preserve this convergence in general: take `f = 1_{[1,2)}` and
`g = -f`, with `f + g = 0` continuous at `1` and `f` discontinuous there.
-/

namespace OMA.S_mo_235272.Aux

open OMA.S_mo_235272 Set Filter Topology

/-- The indicator of `[t, t + δ)`. -/
noncomputable def bump (t δ : NNReal) : Path := fun s => if t ≤ s ∧ s < t + δ then 1 else 0

theorem eventually_const_tendsto {F : Filter NNReal} {f : Path} {S : Set NNReal} (c : ℝ)
    (hS : S ∈ F) (hf : ∀ z ∈ S, f z = c) : Tendsto f F (𝓝 c) :=
  tendsto_const_nhds.congr' (Filter.eventually_of_mem hS (fun z hz => (hf z hz).symm))

theorem inJ_bump (t δ : NNReal) (hδ : 0 < δ) : InJ (bump t δ) := by
  constructor
  · intro s
    unfold ContinuousWithinAt
    by_cases h1 : s < t
    · have : bump t δ s = 0 := by simp [bump, not_le.2 h1]
      rw [this]
      exact eventually_const_tendsto 0 (Ico_mem_nhdsGE h1) (fun z hz => by
        simp [bump, not_le.2 hz.2])
    · push_neg at h1
      by_cases h2 : s < t + δ
      · have : bump t δ s = 1 := by simp [bump, h1, h2]
        rw [this]
        exact eventually_const_tendsto 1 (Ico_mem_nhdsGE h2) (fun z hz => by
          simp [bump, h1.trans hz.1, hz.2])
      · push_neg at h2
        have : bump t δ s = 0 := by simp [bump, not_lt.2 h2]
        rw [this]
        exact eventually_const_tendsto 0 self_mem_nhdsWithin (fun z hz => by
          have : t + δ ≤ z := h2.trans hz
          simp [bump, not_lt.2 this])
  · intro s _
    by_cases h1 : s ≤ t
    · exact ⟨0, eventually_const_tendsto 0 self_mem_nhdsWithin (fun z hz => by
        have : z < t := lt_of_lt_of_le hz h1
        simp [bump, not_le.2 this])⟩
    · push_neg at h1
      by_cases h2 : s ≤ t + δ
      · exact ⟨1, eventually_const_tendsto 1 (Ioo_mem_nhdsLT h1) (fun z hz => by
          simp [bump, hz.1.le, lt_of_lt_of_le hz.2 h2])⟩
      · push_neg at h2
        exact ⟨0, eventually_const_tendsto 0 (Ioo_mem_nhdsLT h2) (fun z hz => by
          simp [bump, not_lt.2 hz.1.le])⟩

theorem inJ_add {f g : Path} (hf : InJ f) (hg : InJ g) : InJ (f + g) := by
  refine ⟨fun t => (hf.1 t).add (hg.1 t), fun t ht => ?_⟩
  obtain ⟨l, hl⟩ := hf.2 t ht
  obtain ⟨m, hm⟩ := hg.2 t ht
  exact ⟨l + m, hl.add hm⟩

theorem inJ_neg {f : Path} (hf : InJ f) : InJ (-f) := by
  refine ⟨fun t => (hf.1 t).neg, fun t ht => ?_⟩
  obtain ⟨l, hl⟩ := hf.2 t ht
  exact ⟨-l, hl.neg⟩

theorem not_continuousAt_bump (t δ : NNReal) (ht : 0 < t) (hδ : 0 < δ) :
    ¬ ContinuousAt (bump t δ) t := by
  intro hc
  have hval : bump t δ t = 1 := by simp [bump, hδ]
  haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have h1 : Tendsto (bump t δ) (𝓝[<] t) (𝓝 1) := by
    rw [← hval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (bump t δ) (𝓝[<] t) (𝓝 0) :=
    eventually_const_tendsto 0 self_mem_nhdsWithin (fun z hz => by
      simp [bump, not_le.2 (show z < t from hz)])
  have := tendsto_nhds_unique h1 h0
  norm_num at this

/-- If `f + g` is continuous at `t` but `f` is not, adding a shrinking bump at `t` to `f`
breaks the preservation of convergence. -/
theorem not_preserves {f g : Path} (hf : InJ f) (hg : InJ g) (t : NNReal)
    (hc : ContinuousAt (f + g) t) (hft : ¬ ContinuousAt f t) : ¬ AdditionPreservesAt f g := by
  intro hpres
  let u : ℕ → Path := fun n => f + bump t (1 / ((n : NNReal) + 1))
  have hu : ∀ n, InJ (u n) := fun n => inJ_add hf (inJ_bump _ _ (by positivity))
  have huf : Converges u f := by
    intro s hs
    have hst : s ≠ t := by rintro rfl; exact hft hs
    have hb : Tendsto (fun n : ℕ => bump t (1 / ((n : NNReal) + 1)) s) atTop (𝓝 0) := by
      rcases lt_or_gt_of_ne hst with h | h
      · apply tendsto_const_nhds.congr'
        exact Filter.Eventually.of_forall (fun n => by simp [bump, not_le.2 h])
      · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ((s - t : NNReal) : ℝ) by
          rw [NNReal.coe_pos]; exact tsub_pos_of_lt h)
        apply tendsto_const_nhds.congr'
        rw [Filter.EventuallyEq, Filter.eventually_atTop]
        refine ⟨N, fun n hn => ?_⟩
        have hlt : (1 / ((n : NNReal) + 1) : NNReal) < s - t := by
          rw [← NNReal.coe_lt_coe]
          have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast Nat.add_le_add_right hn 1
          push_cast
          linarith
        have : t + 1 / ((n : NNReal) + 1) ≤ s := by
          exact (lt_tsub_iff_left.1 hlt).le
        simp only [bump]
        split_ifs with hh
        · exact absurd hh.2 (not_lt.2 this)
        · rfl
    have := (tendsto_const_nhds (x := f s)).add hb
    simpa [u] using this
  have hvg : Converges (fun _ => g) g := fun s _ => tendsto_const_nhds
  have hsum := hpres u (fun _ => g) hu (fun _ => hg) huf hvg t hc
  have hconst : ∀ n : ℕ, (u n + g) t = f t + g t + 1 := by
    intro n
    have : bump t (1 / ((n : NNReal) + 1)) t = 1 := by simp [bump]
    simp only [u, Pi.add_apply, this]; ring
  have h2 : Tendsto (fun n : ℕ => (u n + g) t) atTop (𝓝 (f t + g t + 1)) := by
    simp only [hconst]; exact tendsto_const_nhds
  have := tendsto_nhds_unique hsum h2
  simp only [Pi.add_apply] at this
  linarith

end OMA.S_mo_235272.Aux

open OMA.S_mo_235272.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_235272.main := by
  constructor
  · intro hall
    let f : OMA.S_mo_235272.Path := bump 1 1
    have hf : OMA.S_mo_235272.InJ f := inJ_bump 1 1 one_pos
    have hc : ContinuousAt (f + -f) 1 := by
      have : f + -f = fun _ => 0 := by funext s; simp
      rw [this]; exact continuousAt_const
    exact not_preserves hf (inJ_neg hf) 1 hc (not_continuousAt_bump 1 1 one_pos one_pos)
      (hall f (-f) hf (inJ_neg hf))
  · intro f g hf hg
    constructor
    · intro hpres t hc
      by_contra hnot
      have hft : ¬ ContinuousAt f t := by
        intro hf'
        apply hnot
        refine ⟨hf', ?_⟩
        have := hc.sub hf'
        have e : f + g - f = g := by funext s; simp
        rwa [e] at this
      exact not_preserves hf hg t hc hft hpres
    · intro h u v _ _ huf hvg t hc
      obtain ⟨h1, h2⟩ := h t hc
      exact (huf t h1).add (hvg t h2)

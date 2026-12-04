import OMAStatements.S_mo_76324
import Mathlib

open OMA.S_mo_76324 MeasureTheory

/-!
D(x) = |x - p|² - |x - q|² is affine, so D(2c - x) = 2D(c) - D(x). For the candidate p nearest the center, D(c) ≤ 0, so {D ≤ 0} and its reflection cover the plane and each has measure ≥ 1/2. If D(c) < 0, the strict half-planes also cover the plane and overlap in an open neighbourhood of c, of positive measure, so the strict share exceeds 1/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_76324.main := by
  intro μ _ _ c a hsym
  have hRc : Continuous (reflection c) := by unfold reflection; fun_prop
  have hRm : Measurable (reflection c) := hRc.measurable
  have hpre : ∀ s : Set (ℝ × ℝ), MeasurableSet s → μ (reflection c ⁻¹' s) = μ s := by
    intro s hs
    rw [← Measure.map_apply hRm hs, hsym]
  -- the comparison function is affine, so it transforms simply under the reflection
  have hD : ∀ (p q x : ℝ × ℝ),
      squaredDistance (reflection c x) p - squaredDistance (reflection c x) q =
        2 * (squaredDistance c p - squaredDistance c q) -
          (squaredDistance x p - squaredDistance x q) := by
    intro p q x; simp only [squaredDistance, reflection]; ring
  have hcont : ∀ p q : ℝ × ℝ, Continuous fun x => squaredDistance x p - squaredDistance x q := by
    intro p q; unfold squaredDistance; fun_prop
  refine ⟨?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
      (fun i => squaredDistance c (a i)) Finset.univ_nonempty
    refine ⟨i, fun j => ?_⟩
    set W := {x | squaredDistance x (a i) ≤ squaredDistance x (a j)} with hW
    have hWm : MeasurableSet W :=
      (isClosed_le (by unfold squaredDistance; fun_prop) (by unfold squaredDistance; fun_prop)).measurableSet
    have hci := hi j (Finset.mem_univ j)
    have hcov : W ∪ reflection c ⁻¹' W = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_univ, iff_true, hW]
      by_contra h
      push Not at h
      have := hD (a i) (a j) x
      linarith [h.1, h.2]
    have h1 : 1 ≤ μ W + μ W := by
      calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
        _ = μ (W ∪ reflection c ⁻¹' W) := by rw [hcov]
        _ ≤ μ W + μ (reflection c ⁻¹' W) := measure_union_le _ _
        _ = μ W + μ W := by rw [hpre W hWm]
    by_contra hlt
    push Not at hlt
    have : μ W + μ W < 1 / 2 + 1 / 2 := ENNReal.add_lt_add hlt hlt
    rw [ENNReal.add_halves] at this
    exact absurd h1 (not_le.mpr this)
  · intro i hi j hj
    set S := {x | squaredDistance x (a i) < squaredDistance x (a j)} with hS
    have hSo : IsOpen S :=
      isOpen_lt (by unfold squaredDistance; fun_prop) (by unfold squaredDistance; fun_prop)
    have hci := hi j hj
    have hcov : S ∪ reflection c ⁻¹' S = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_univ, iff_true, hS]
      by_contra h
      push Not at h
      have := hD (a i) (a j) x
      linarith [h.1, h.2]
    have hT : 0 < μ (S ∩ reflection c ⁻¹' S) := by
      apply (hSo.inter (hSo.preimage hRc)).measure_pos μ
      refine ⟨c, hci, ?_⟩
      show squaredDistance (reflection c c) (a i) < squaredDistance (reflection c c) (a j)
      have := hD (a i) (a j) c
      linarith
    have key : μ S + μ S = 1 + μ (S ∩ reflection c ⁻¹' S) := by
      have := measure_union_add_inter S (hSo.preimage hRc).measurableSet (μ := μ)
      rw [hcov, measure_univ, hpre S hSo.measurableSet] at this
      exact this.symm
    by_contra hle
    push Not at hle
    have h2 : μ S + μ S ≤ 1 / 2 + 1 / 2 := add_le_add hle hle
    rw [ENNReal.add_halves, key] at h2
    have h3 : 1 + μ (S ∩ reflection c ⁻¹' S) ≤ 1 + 0 := by simpa using h2
    have : μ (S ∩ reflection c ⁻¹' S) ≤ 0 :=
      (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp h3
    exact absurd hT (not_lt.mpr this)

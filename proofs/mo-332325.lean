import OMAStatements.S_mo_332325
import Mathlib

open OMA.S_mo_332325 MeasureTheory ProbabilityTheory

/-!
Var(max X) = Var(max X - max μ) ≤ E[(max X - max μ)²] ≤ E[Σᵢ (Xᵢ - μᵢ)²] = Σᵢ Sᵢᵢ, using |max x - max μ| ≤ maxᵢ |xᵢ - μᵢ| and that each coordinate is N(μᵢ, Sᵢᵢ).
-/

theorem OMA.solution : type_of% @OMA.S_mo_332325.main := by
  intro d μ S hS
  set ν := multivariateGaussian μ S with hν
  -- one-dimensional facts
  have hmp : ∀ i, MeasurePreserving (fun x : EuclideanSpace ℝ (Fin (d + 1)) => x i) ν
      (gaussianReal (μ i) (S i i).toNNReal) :=
    fun i => measurePreserving_eval_multivariateGaussian hS
  have hint : ∀ i, Integrable (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (x i - μ i) ^ 2) ν := by
    intro i
    have hg : Integrable (fun y : ℝ => (y - μ i) ^ 2) (gaussianReal (μ i) (S i i).toNNReal) := by
      have := ((memLp_id_gaussianReal (μ := μ i) (v := (S i i).toNNReal) 2).sub
        (memLp_const (μ i))).integrable_sq
      simpa using this
    have := (integrable_map_measure (by fun_prop) (hmp i).measurable.aemeasurable).mp
      ((hmp i).map_eq ▸ hg)
    simpa [Function.comp_def] using this
  have key1D : ∀ i, ∫ x, (x i - μ i) ^ 2 ∂ν = S i i := by
    intro i
    have h := integral_map (μ := ν) (hmp i).measurable.aemeasurable
      (f := fun y : ℝ => (y - μ i) ^ 2) (by fun_prop)
    rw [(hmp i).map_eq] at h
    rw [← h]
    have hv := variance_id_gaussianReal (μ := μ i) (v := (S i i).toNNReal)
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simp only [id] at hv
    rw [integral_id_gaussianReal] at hv
    have hSi : 0 ≤ S i i := hS.diag_nonneg
    rw [hv, Real.coe_toNNReal _ hSi]
  -- the maximum
  have hMc : Continuous (coordinateMax (d := d)) := by
    unfold coordinateMax
    exact Continuous.finset_sup'_apply _ (fun i _ => by fun_prop)
  set c := coordinateMax μ with hc
  have pointwise : ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      (coordinateMax x - c) ^ 2 ≤ ∑ i, (x i - μ i) ^ 2 := by
    intro x
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => x i)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => μ i)
    have h1 : μ i ≤ c := Finset.le_sup' (fun i => μ i) (Finset.mem_univ i)
    have h2 : x j ≤ coordinateMax x := Finset.le_sup' (fun i => x i) (Finset.mem_univ j)
    have hMx : coordinateMax x = x i := hi
    have hcj : c = μ j := hj
    have hsi := Finset.single_le_sum (f := fun k => (x k - μ k) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have hsj := Finset.single_le_sum (f := fun k => (x k - μ k) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    simp only at hsi hsj
    by_cases ha : 0 ≤ coordinateMax x - c
    · have hle : coordinateMax x - c ≤ x i - μ i := by linarith
      nlinarith
    · have hge : x j - μ j ≤ coordinateMax x - c := by linarith
      nlinarith
  calc Var[coordinateMax (d := d); ν]
      = Var[fun x => coordinateMax x - c; ν] :=
        (variance_sub_const hMc.aestronglyMeasurable c).symm
    _ ≤ ν[(fun x => coordinateMax x - c) ^ 2] :=
        variance_le_expectation_sq (hMc.sub continuous_const).aestronglyMeasurable
    _ ≤ ∫ x, ∑ i, (x i - μ i) ^ 2 ∂ν := by
        refine integral_mono_of_nonneg (ae_of_all _ (fun x => ?_))
          (integrable_finsetSum _ (fun i _ => hint i)) (ae_of_all _ (fun x => ?_))
        · simp only [Pi.pow_apply, Pi.zero_apply]; positivity
        · simpa only [Pi.pow_apply] using pointwise x
    _ = ∑ i, ∫ x, (x i - μ i) ^ 2 ∂ν := integral_finsetSum _ (fun i _ => hint i)
    _ = ∑ i, S i i := Finset.sum_congr rfl (fun i _ => key1D i)
    _ = Matrix.trace S := rfl

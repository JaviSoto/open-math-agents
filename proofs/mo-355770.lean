import OMAStatements.S_mo_355770
import Mathlib

/-!
Counterexample: the disk automorphism f z = (z + 1/2)/(1 + z/2). If h·f is a diffeomorphism of D, injectivity forces h ≠ 0 on the convex region R = D ∩ {Re z > -2/5} (which avoids f⁻¹(0) = -1/2), so h has constant sign there. On R we have Re f > 0, so R lies in the preimage of the right half-disk (h > 0) or of the left half-disk (h < 0). But R strictly contains the right half-disk together with a ball of positive measure, and the left half-disk has the same area as the right one, so h·f cannot be area preserving.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355770.main) := by
  intro hmain
  have memD : ∀ z : ℂ, z ∈ OMA.S_mo_355770.D ↔ z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    intro z
    simp only [OMA.S_mo_355770.D, Metric.mem_closedBall, dist_zero_right]
    rw [← sq_le_one_iff₀ (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
    constructor <;> intro h <;> nlinarith
  -- the disk automorphism and its inverse
  set f : ℂ → ℂ := fun z => (z + 1 / 2) / (1 + z / 2) with hf
  set g : ℂ → ℂ := fun z => (z - 1 / 2) / (1 - z / 2) with hg
  have dpos : ∀ z ∈ OMA.S_mo_355770.D, 1 + z / 2 ≠ 0 := by
    intro z hz h
    have h2 : z = -2 := by linear_combination 2 * h
    rw [memD, h2] at hz; norm_num at hz
  have dneg : ∀ z ∈ OMA.S_mo_355770.D, 1 - z / 2 ≠ 0 := by
    intro z hz h
    have h2 : z = 2 := by linear_combination -2 * h
    rw [memD, h2] at hz; norm_num at hz
  have normsq_le : ∀ a b : ℂ, a.re ^ 2 + a.im ^ 2 ≤ b.re ^ 2 + b.im ^ 2 → b ≠ 0 →
      (a / b).re ^ 2 + (a / b).im ^ 2 ≤ 1 := by
    intro a b hab hb
    have hb' : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb
    have key : Complex.normSq (a / b) ≤ 1 := by
      rw [Complex.normSq_div, div_le_one hb', Complex.normSq_apply, Complex.normSq_apply]
      nlinarith [hab]
    rw [Complex.normSq_apply] at key
    nlinarith [key]
  have fmaps : Set.MapsTo f OMA.S_mo_355770.D OMA.S_mo_355770.D := by
    intro z hz
    have hz' := (memD z).mp hz
    rw [memD]
    refine normsq_le _ _ ?_ (dpos z hz)
    simp
    nlinarith
  have gmaps : Set.MapsTo g OMA.S_mo_355770.D OMA.S_mo_355770.D := by
    intro z hz
    have hz' := (memD z).mp hz
    rw [memD]
    refine normsq_le _ _ ?_ (dneg z hz)
    simp
    nlinarith
  have gf : ∀ z ∈ OMA.S_mo_355770.D, g (f z) = z := by
    intro z hz
    have h1 := dpos z hz
    have h1' : 2 + z ≠ 0 := fun h => h1 (by linear_combination h / 2)
    have h2 : 1 - (z + 1 / 2) / (1 + z / 2) / 2 = 3 / 4 / (1 + z / 2) := by
      field_simp; ring
    have h3 : (z + 1 / 2) / (1 + z / 2) - 1 / 2 = 3 / 4 * z / (1 + z / 2) := by
      field_simp; ring
    simp only [hf, hg]
    rw [h2, h3, div_div_div_cancel_right₀ h1]
    field_simp
  have fg : ∀ z ∈ OMA.S_mo_355770.D, f (g z) = z := by
    intro z hz
    have h1 := dneg z hz
    have h1' : 2 - z ≠ 0 := fun h => h1 (by linear_combination h / 2)
    have h2 : 1 + (z - 1 / 2) / (1 - z / 2) / 2 = 3 / 4 / (1 - z / 2) := by
      field_simp; ring
    have h3 : (z - 1 / 2) / (1 - z / 2) + 1 / 2 = 3 / 4 * z / (1 - z / 2) := by
      field_simp; ring
    simp only [hf, hg]
    rw [h2, h3, div_div_div_cancel_right₀ h1]
    field_simp
  have fsmooth : ContDiffOn ℝ ⊤ f OMA.S_mo_355770.D := by
    have : ContDiffOn ℂ ⊤ (fun z : ℂ => (z + 1 / 2) / (1 + z / 2)) OMA.S_mo_355770.D :=
      (contDiffOn_id.add contDiffOn_const).div
        (contDiffOn_const.add (contDiffOn_id.div_const _)) dpos
    exact this.restrict_scalars ℝ
  have gsmooth : ContDiffOn ℝ ⊤ g OMA.S_mo_355770.D := by
    have : ContDiffOn ℂ ⊤ (fun z : ℂ => (z - 1 / 2) / (1 - z / 2)) OMA.S_mo_355770.D :=
      (contDiffOn_id.sub contDiffOn_const).div
        (contDiffOn_const.sub (contDiffOn_id.div_const _)) dneg
    exact this.restrict_scalars ℝ
  have hfd : OMA.S_mo_355770.IsDiffeoDisk f := by
    refine ⟨fmaps, fun x hx y hy hxy => ?_, fun y hy => ⟨g y, gmaps hy, fg y hy⟩, fsmooth,
      g, gmaps, gf, fg, gsmooth⟩
    rw [← gf x hx, ← gf y hy, hxy]
  obtain ⟨H, hH, hgd, hap⟩ := hmain f hfd
  -- the region R where Re f > 0
  set R : Set ℂ := OMA.S_mo_355770.D ∩ {z | -(2 / 5 : ℝ) < z.re} with hR
  have fre : ∀ z ∈ R, 0 < (f z).re := by
    rintro z ⟨hz, hzr⟩
    have hz' := (memD z).mp hz
    simp only [Set.mem_setOf_eq] at hzr
    have hb : 0 < Complex.normSq (1 + z / 2) := Complex.normSq_pos.mpr (dpos z hz)
    simp only [hf]
    rw [Complex.div_re, ← add_div]
    apply div_pos _ hb
    simp
    nlinarith
  have x0D : (-1 / 2 : ℂ) ∈ OMA.S_mo_355770.D := by rw [memD]; norm_num
  have fx0 : f (-1 / 2) = 0 := by simp only [hf]; norm_num
  have nz : ∀ x ∈ R, H x ≠ 0 := by
    intro x hx h0
    have := hgd.2.1 hx.1 x0D (by simp only [h0, zero_smul, fx0, smul_zero])
    have hre := hx.2
    rw [this] at hre
    simp at hre
    norm_num at hre
  have Rconv : Convex ℝ R :=
    (convex_closedBall (0 : ℂ) 1).inter (convex_halfSpace_re_gt _)
  have Hcont : ContinuousOn H R := hH.continuousOn.mono Set.inter_subset_left
  have pR : (1 / 2 : ℂ) ∈ R := ⟨by rw [memD]; norm_num, by simp; norm_num⟩
  -- a ball inside R and left of the imaginary axis
  set B : Set ℂ := Metric.ball (-1 / 5 : ℂ) (1 / 10) with hB
  have Bsub : ∀ z ∈ B, z.re < 0 ∧ z ∈ R := by
    intro z hz
    rw [hB, Metric.mem_ball, Complex.dist_eq] at hz
    have h1 := Complex.abs_re_le_norm (z - (-1 / 5))
    have h2 := Complex.abs_im_le_norm (z - (-1 / 5))
    simp at h1 h2
    have hre1 := (abs_lt.mp (lt_of_le_of_lt h1 hz))
    have him1 := (abs_lt.mp (lt_of_le_of_lt h2 hz))
    refine ⟨by linarith [hre1.2], ?_, ?_⟩
    · rw [memD]; nlinarith [hre1.1, hre1.2, him1.1, him1.2]
    · simp only [Set.mem_setOf_eq]; linarith [hre1.1]
  set T : Set ℂ := OMA.S_mo_355770.D ∩ {z | 0 < z.re} with hT
  have Tmeas : MeasurableSet T :=
    measurableSet_closedBall.inter (isOpen_lt continuous_const Complex.continuous_re).measurableSet
  have Tfin : MeasureTheory.volume T ≠ ⊤ :=
    (MeasureTheory.measure_mono Set.inter_subset_left).trans_lt MeasureTheory.measure_closedBall_lt_top |>.ne
  have TB : MeasureTheory.volume T < MeasureTheory.volume R := by
    have hdisj : Disjoint T B := by
      rw [Set.disjoint_left]
      intro z hzT hzB
      have := (Bsub z hzB).1
      have := hzT.2
      simp only [Set.mem_setOf_eq] at this
      linarith
    have hsub : T ∪ B ⊆ R := by
      rintro z (hz | hz)
      · exact ⟨hz.1, by have := hz.2; simp only [Set.mem_setOf_eq] at this ⊢; linarith⟩
      · exact (Bsub z hz).2
    have hBpos : 0 < MeasureTheory.volume B := Metric.measure_ball_pos _ _ (by norm_num)
    calc MeasureTheory.volume T < MeasureTheory.volume T + MeasureTheory.volume B :=
          ENNReal.lt_add_right Tfin hBpos.ne'
      _ = MeasureTheory.volume (T ∪ B) :=
          (MeasureTheory.measure_union hdisj measurableSet_ball).symm
      _ ≤ MeasureTheory.volume R := MeasureTheory.measure_mono hsub
  have gmapsD : ∀ x ∈ OMA.S_mo_355770.D, H x • f x ∈ OMA.S_mo_355770.D :=
    fun x hx => hgd.1 hx
  rcases lt_or_gt_of_ne (nz _ pR) with hneg | hpos
  · -- H < 0 on R: R ⊆ D ∩ g⁻¹(left half)
    have allneg : ∀ x ∈ R, H x < 0 := by
      intro x hx
      by_contra hc
      push Not at hc
      have hx0 : 0 < H x := lt_of_le_of_ne hc (nz x hx).symm
      obtain ⟨c, hc, hc0⟩ := Rconv.isPreconnected.intermediate_value pR hx Hcont
        ⟨hneg.le, hx0.le⟩
      exact nz c hc hc0
    set T' : Set ℂ := OMA.S_mo_355770.D ∩ {z | z.re < 0} with hT'
    have T'eq : T' = -T := by
      ext z
      simp only [hT', hT, Set.mem_inter_iff, Set.mem_neg, memD, Set.mem_setOf_eq,
        Complex.neg_re, Complex.neg_im]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by nlinarith, by linarith⟩
    have T'meas : MeasurableSet T' :=
      measurableSet_closedBall.inter (isOpen_lt Complex.continuous_re continuous_const).measurableSet
    have hsub : R ⊆ OMA.S_mo_355770.D ∩ (fun x => H x • f x) ⁻¹' T' := by
      intro x hx
      refine ⟨hx.1, gmapsD x hx.1, ?_⟩
      simp only [Set.mem_setOf_eq, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_neg_of_neg_of_pos (allneg x hx) (fre x hx)
    have := hap T' T'meas Set.inter_subset_left
    have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
    rw [this, T'eq, MeasureTheory.Measure.measure_neg] at hle
    exact absurd TB (not_lt.mpr hle)
  · -- H > 0 on R: R ⊆ D ∩ g⁻¹(right half)
    have allpos : ∀ x ∈ R, 0 < H x := by
      intro x hx
      by_contra hc
      push Not at hc
      have hx0 : H x < 0 := lt_of_le_of_ne hc (nz x hx)
      obtain ⟨c, hc, hc0⟩ := Rconv.isPreconnected.intermediate_value hx pR Hcont
        ⟨hx0.le, hpos.le⟩
      exact nz c hc hc0
    have hsub : R ⊆ OMA.S_mo_355770.D ∩ (fun x => H x • f x) ⁻¹' T := by
      intro x hx
      refine ⟨hx.1, gmapsD x hx.1, ?_⟩
      simp only [Set.mem_setOf_eq, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos (allpos x hx) (fre x hx)
    have := hap T Tmeas Set.inter_subset_left
    have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
    rw [this] at hle
    exact absurd TB (not_lt.mpr hle)

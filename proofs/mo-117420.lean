import OMAStatements.S_mo_117420
import Mathlib

/-!
Counterexample (the cylinder): U = ℂ \ {0}, ω = |z|⁻² dx ∧ dy, the rotation action ρ t z = exp(i t) z, and the proper moment map μ z = -(1/2) log |z|². The orbit of 1 is the unit circle, which is not contractible in ℂ \ {0}: a null-homotopy rel endpoints would lift through the covering map exp : ℂ → ℂ \ {0} (`Complex.isCoveringMap_exp`), but the orbit lifts to s ↦ 2πis, ending at 2πi, while the constant loop lifts to 0.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117420.main) := by
  intro h
  set U : Set ℂ := {z : ℂ | z ≠ 0} with hU
  set f : ℂ → ℝ := fun z => (‖z‖ ^ 2)⁻¹ with hf
  set ρ : ℝ → ℂ → ℂ := fun t z => Complex.exp (Complex.I * t) * z with hρ
  set μ : ℂ → ℝ := fun z => -(1 / 2) * Real.log (‖z‖ ^ 2) with hμ
  have hUo : IsOpen U := isOpen_ne
  have hn : ∀ z ∈ U, ‖z‖ ^ 2 ≠ 0 := fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hfs : ContDiffOn ℝ ⊤ f U := (contDiff_norm_sq ℝ).contDiffOn.inv hn
  have hfp : ∀ z ∈ U, 0 < f z := fun z hz => by
    simp only [hf]; exact inv_pos.mpr (by positivity [norm_pos_iff.mpr hz])
  have hact : OMA.S_mo_117420.IsCircleAction U ρ := by
    refine ⟨fun z _ => by simp [hρ], fun s t z _ => ?_, fun z _ => ?_, fun t z hz => ?_, ?_⟩
    · simp only [hρ]; push_cast
      rw [mul_add, Complex.exp_add]; ring
    · simp only [hρ]
      rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, one_mul]
    · exact mul_ne_zero (Complex.exp_ne_zero _) hz
    · have h1 : ContDiff ℝ ⊤ (fun q : ℝ × ℂ => ((q.1 : ℂ))) := by
        have := (Complex.ofRealCLM.contDiff (n := ⊤)).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ) (n := ⊤))
        simpa [Function.comp_def] using this
      have h2 : ContDiff ℝ ⊤ (fun q : ℝ × ℂ => Complex.exp (Complex.I * (q.1 : ℂ))) :=
        (Complex.contDiff_exp (𝕜 := ℝ) (n := ⊤)).comp (contDiff_const.mul h1)
      exact (h2.mul contDiff_snd).contDiffOn
  have hderivX : ∀ z : ℂ, deriv (fun t : ℝ => ρ t z) 0 = Complex.I * z := by
    intro z
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) (Complex.I * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I
    have h2 := (h1.cexp).mul_const z
    simp only [hρ]
    rw [h2.deriv]
    simp
  have hham : OMA.S_mo_117420.IsHamiltonianProper U f ρ μ := by
    refine ⟨contDiffOn_const.mul ((contDiff_norm_sq ℝ).contDiffOn.log hn), fun z hz v => ?_, fun K hK => ?_⟩
    · have hd : HasFDerivAt μ ((-(1 / 2) : ℝ) • ((‖z‖ ^ 2)⁻¹ • (2 • innerSL ℝ z))) z :=
        (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).log (hn z hz)).const_mul _
      rw [hd.fderiv, hderivX]
      simp only [smul_eq_mul, nsmul_eq_mul,
        Complex.inner, hf]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    · obtain ⟨a, ha⟩ := hK.bddBelow
      obtain ⟨b, hb⟩ := hK.bddAbove
      set A : Set ℂ := {z | Real.exp (-2 * b) ≤ ‖z‖ ^ 2} with hA
      have hAU : A ⊆ U := by
        intro z hz h0
        have h' : Real.exp (-2 * b) ≤ ‖z‖ ^ 2 := hz
        rw [h0, norm_zero] at h'
        nlinarith [Real.exp_pos (-2 * b)]
      have hAc : IsClosed A := isClosed_le continuous_const (by fun_prop)
      have hμc : ContinuousOn μ A := by
        refine ContinuousOn.mul continuousOn_const ?_
        exact ((continuous_norm.pow 2).continuousOn).log fun z hz => hn z (hAU hz)
      have hcl : IsClosed (A ∩ μ ⁻¹' K) := hμc.preimage_isClosed_of_isClosed hAc hK.isClosed
      have hsub : {z | z ∈ U ∧ μ z ∈ K} ⊆ A ∩ μ ⁻¹' K := by
        rintro z ⟨hz, hzK⟩
        refine ⟨?_, hzK⟩
        have hb' := hb hzK
        simp only [hμ] at hb'
        have hpos : 0 < ‖z‖ ^ 2 := by positivity [norm_pos_iff.mpr hz]
        have : -2 * b ≤ Real.log (‖z‖ ^ 2) := by linarith
        calc Real.exp (-2 * b) ≤ Real.exp (Real.log (‖z‖ ^ 2)) := Real.exp_le_exp.mpr this
          _ = ‖z‖ ^ 2 := Real.exp_log hpos
      have hsup : A ∩ μ ⁻¹' K ⊆ {z | z ∈ U ∧ μ z ∈ K} := fun z hz => ⟨hAU hz.1, hz.2⟩
      have hbdd : A ∩ μ ⁻¹' K ⊆ Metric.closedBall 0 (Real.exp (-a)) := by
        rintro z ⟨hzA, hzK⟩
        have ha' := ha hzK
        have hz : z ≠ 0 := hAU hzA
        simp only [hμ, Set.mem_preimage] at ha'
        have hpos : 0 < ‖z‖ ^ 2 := by positivity [norm_pos_iff.mpr hz]
        have hlog : Real.log (‖z‖ ^ 2) ≤ -2 * a := by linarith
        have h2 : ‖z‖ ^ 2 ≤ Real.exp (-2 * a) := by
          calc ‖z‖ ^ 2 = Real.exp (Real.log (‖z‖ ^ 2)) := (Real.exp_log hpos).symm
            _ ≤ Real.exp (-2 * a) := Real.exp_le_exp.mpr hlog
        rw [Metric.mem_closedBall, dist_zero_right]
        have h3 : Real.exp (-2 * a) = Real.exp (-a) ^ 2 := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [h3] at h2
        by_contra hgt
        push Not at hgt
        nlinarith [Real.exp_pos (-a), norm_nonneg z]
      have hcomp : IsCompact (A ∩ μ ⁻¹' K) :=
        (isCompact_closedBall 0 (Real.exp (-a))).of_isClosed_subset hcl hbdd
      rw [Set.Subset.antisymm hsub hsup]
      exact hcomp
  obtain ⟨H, hHc, hHm, hH0, hH1, hHe⟩ := h U hUo f hfs hfp ρ hact μ hham 1 one_ne_zero
  -- the orbit loop and the constant loop in ℂ \ {0}
  let X := {z : ℂ // z ≠ 0}
  let γ₀ : C(unitInterval, X) :=
    ⟨fun s => ⟨Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)), Complex.exp_ne_zero _⟩,
      by fun_prop⟩
  let γ₁ : C(unitInterval, X) := ContinuousMap.const _ ⟨1, one_ne_zero⟩
  have hsq : ∀ p : unitInterval × unitInterval,
      ((p.1 : ℝ), (p.2 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    fun p => ⟨p.1.2, p.2.2⟩
  have hρ1 : ∀ s : ℝ, ρ (2 * Real.pi * s) 1 = Complex.exp (2 * Real.pi * Complex.I * s) := by
    intro s; simp only [hρ]; push_cast; ring_nf
  let F : ContinuousMap.HomotopyRel γ₀ γ₁ {0, 1} :=
    { toFun := fun p => ⟨H ((p.1 : ℝ), (p.2 : ℝ)), hHm (hsq p)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact hHc.comp_continuous (by fun_prop) hsq
      map_zero_left := fun s => by
        apply Subtype.ext
        show H (0, (s : ℝ)) = _
        rw [hH0 s s.2, hρ1]; rfl
      map_one_left := fun s => by
        apply Subtype.ext
        show H (1, (s : ℝ)) = 1
        exact hH1 s s.2
      prop' := fun t x hx => by
        apply Subtype.ext
        show H ((t : ℝ), (x : ℝ)) = Complex.exp (2 * Real.pi * Complex.I * ((x : ℝ) : ℂ))
        rcases hx with rfl | rfl
        · simp [(hHe t t.2).1]
        · simp only [Set.Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I]
          exact (hHe t t.2).2 }
  have cov := Complex.isCoveringMap_exp
  have h₀ : γ₀ 0 = (⟨Complex.exp 0, Complex.exp_ne_zero 0⟩ : X) := by
    apply Subtype.ext; simp [γ₀]
  have h₁ : γ₁ 0 = (⟨Complex.exp 0, Complex.exp_ne_zero 0⟩ : X) := by
    apply Subtype.ext; simp [γ₁]
  have key := cov.liftPath_apply_one_eq_of_homotopicRel ⟨F⟩ 0 h₀ h₁
  have L0 : (fun s : unitInterval => 2 * Real.pi * Complex.I * ((s : ℝ) : ℂ)) =
      ⇑(cov.liftPath γ₀ 0 h₀) := by
    rw [cov.eq_liftPath_iff]
    refine ⟨by fun_prop, ?_, by simp⟩
    funext s; apply Subtype.ext; rfl
  have L1 : (fun _ : unitInterval => (0 : ℂ)) = ⇑(cov.liftPath γ₁ 0 h₁) := by
    rw [cov.eq_liftPath_iff]
    refine ⟨continuous_const, ?_, rfl⟩
    funext s; apply Subtype.ext; simp [γ₁]
  have e0 := congrFun L0 1
  have e1 := congrFun L1 1
  rw [← e0, ← e1] at key
  simp at key

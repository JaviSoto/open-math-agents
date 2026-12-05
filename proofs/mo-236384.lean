import OMAStatements.S_mo_236384
import Mathlib

/-!
The stated assumptions do not suffice, already for a two-dimensional commutative Banach
algebra. Take `A = ℂ × ℂ` with the isometric conjugate-linear anti-involution
`s (x, y) = (conj y, conj x)`. The element `a = (i, -i)` is `s`-fixed, but its real spectrum
is empty: `(r - i, r + i)` is a unit for every real `r`. So `C(σ_ℝ(a), ℂ)` is the zero
algebra, and no unital algebra homomorphism from it into the nonzero algebra `A` exists.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236384.main) := by
  intro h
  let s : ℂ × ℂ → ℂ × ℂ := fun x => (star x.2, star x.1)
  have hspec : spectrum ℝ ((Complex.I, -Complex.I) : ℂ × ℂ) = ∅ := by
    ext r
    simp only [Set.mem_empty_iff_false, iff_false, spectrum.mem_iff, not_not]
    rw [Algebra.algebraMap_eq_smul_one, Prod.isUnit_iff]
    constructor
    · refine isUnit_iff_ne_zero.mpr fun h0 => ?_
      have := congrArg Complex.im h0
      simp at this
    · refine isUnit_iff_ne_zero.mpr fun h0 => ?_
      have := congrArg Complex.im h0
      simp at this
  obtain ⟨φ, -, -⟩ := h (ℂ × ℂ) s
    (fun x => by simp [s])
    (fun x y => by simp [s])
    (fun x y => by simp [s, mul_comm])
    (fun c x => by simp [s])
    (fun x => by simp [s, Prod.norm_def, max_comm])
    ((Complex.I, -Complex.I)) (by simp [s])
  have : IsEmpty (spectrum ℝ ((Complex.I, -Complex.I) : ℂ × ℂ)) := by
    rw [hspec]; exact Set.isEmpty_coe_sort.mpr rfl
  have h10 : (1 : C(spectrum ℝ ((Complex.I, -Complex.I) : ℂ × ℂ), ℂ)) = 0 :=
    ContinuousMap.ext fun x => isEmptyElim x
  have := congrArg φ h10
  have h1 : (1 : ℂ × ℂ) = 0 := by
    have e1 := φ.map_one
    have e0 := φ.map_zero
    rw [← e1, ← e0]; exact this
  simp at h1

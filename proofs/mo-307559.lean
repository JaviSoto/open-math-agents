import OMAStatements.S_mo_307559
import Mathlib

open scoped Topology

/-!
Since `p α` is irrational, the multiples of `p α` are dense in `ℝ/ℤ`
(`AddCircle.denseRange_zsmul_coe_iff`). So there are integers `k n` with `k n · pα → -α`,
and then `a n = 1 + p k n` satisfies `a n · α → 0`. By the free-action hypothesis,
`a n +ᵥ x → x`. A continuous map to a discrete space is locally constant, so eventually
`f (a n +ᵥ x) = f x`. But equivariance gives `f (a n +ᵥ x) = 1 +ᵥ f x`, since `a n ≡ 1 (mod p)`,
which contradicts freeness of the `ℤ/p`-action.
-/

theorem OMA.solution : type_of% @OMA.S_mo_307559.main := by
  intro α hα p hp X _ _ hX hfree Y _ _ _ hY ⟨f, hf, hfe⟩
  obtain ⟨x⟩ := hX
  have hirr : Irrational ((p : ℝ) * α / 1) := by
    rw [div_one]
    exact hα.natCast_mul (by omega)
  have hD := AddCircle.denseRange_zsmul_coe_iff.mpr hirr
  have hmem : ((-α : ℝ) : AddCircle (1:ℝ)) ∈
      closure (Set.range (fun k : ℤ => k • ((((p : ℝ) * α : ℝ)) : AddCircle (1:ℝ)))) := by
    rw [hD.closure_eq]; trivial
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose k hk using hu
  let a : ℕ → ℤ := fun n => 1 + (p : ℤ) * k n
  have hcoe : ∀ (z : ℤ) (r : ℝ), ((z • r : ℝ) : AddCircle (1:ℝ)) = z • (r : AddCircle (1:ℝ)) :=
    fun z r => rfl
  have hau : ∀ n, a n • (α : AddCircle (1:ℝ)) = (α : AddCircle (1:ℝ)) + u n := by
    intro n
    rw [← hk n]
    have h1 : ((p : ℝ) * α) = ((p : ℤ) • α : ℝ) := by simp
    rw [h1, hcoe]
    show (1 + (p : ℤ) * k n) • (α : AddCircle (1:ℝ)) = _ + k n • ((p : ℤ) • (α : AddCircle (1:ℝ)))
    rw [smul_smul, add_smul, one_smul, mul_comm]
  have ha : Filter.Tendsto (fun n => a n • (α : AddCircle (1:ℝ))) Filter.atTop (𝓝 0) := by
    simp_rw [hau]
    have : (α : AddCircle (1:ℝ)) + ((-α : ℝ) : AddCircle (1:ℝ)) = 0 := by
      rw [← AddCircle.coe_add, add_neg_cancel]; rfl
    rw [← this]
    exact tendsto_const_nhds.add hlim
  have hx := (hfree x a).mpr ha
  have hopen : IsOpen (f ⁻¹' {f x}) := (isOpen_discrete _).preimage hf
  have hev := hx.eventually (hopen.mem_nhds rfl)
  obtain ⟨n, hn⟩ := hev.exists
  have hfn : f (a n +ᵥ x) = f x := hn
  rw [hfe] at hfn
  have hcast : ((a n : ℤ) : ZMod p) = 1 := by
    simp [a]
  rw [hcast] at hfn
  exact hY _ hfn

import OMAStatements.S_mo_141868
import Mathlib

open OMA.S_mo_141868

/-!
Pullback derivatives, the chain-rule identity, and a translation example.
(1) The pullback `(push t).symm (push t (v t))` is `v t`, so it has derivative `dv` with `deriv = dv`
continuous. (2) Differentiating `u (s, D s x) = v s x` along `s ↦ (s, D s x)` gives
`du (1, V) = dv`, and `du (1, V) = du (1, 0) + du (0, V)` by linearity; continuity transfers.
(3) For `D t x = x + d t`, `u t x = x - d t` the derivatives are `w` and `-w`; `-w` is
discontinuous with `w`, while `-w + w = 0` is continuous.
-/

theorem OMA.solution : type_of% @OMA.S_mo_141868.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ K push v dv hv hdv
    intro u pullback
    have hpb : pullback = v := by
      funext t
      exact (push t).symm_apply_apply (v t)
    rw [hpb]
    refine ⟨hv, ?_⟩
    have : deriv v = dv := funext fun t => (hv t).deriv
    rw [this]
    exact hdv
  · intro X E _ _ D V u v du dv huD hD hu hv hdvc
    have key : ∀ t x, du t x (1, 0) + du t x (0, V t x) = dv t x := by
      intro t x
      have hpath : HasDerivAt (fun s => (s, D s x)) ((1 : ℝ), V t x) t :=
        (hasDerivAt_id t).prodMk (hD t x)
      have hcomp := (hu t x).comp_hasDerivAt t hpath
      have hfun : (u ∘ fun s => (s, D s x)) = fun s => v s x := by
        funext s
        exact huD s x
      rw [hfun] at hcomp
      have huniq := (hv t x).unique hcomp
      rw [huniq, ← map_add]
      simp
    refine ⟨key, fun x => ?_⟩
    simp_rw [key]
    exact hdvc x
  · intro d w hd0 hd hw
    intro D u
    refine ⟨fun x => by simp [D, hd0], fun t x => by simp [D, u], fun t x => ?_, fun t x => ?_,
      fun t x => ?_, ?_, ?_⟩
    · exact (hd t).const_add x
    · exact (hd t).const_sub x
    · exact (hasDerivAt_id x).sub_const (d t)
    · intro hc
      exact hw (continuous_neg_iff.mp hc)
    · simp only [neg_add_cancel]
      exact continuous_const

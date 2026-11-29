import BernoulliDiskExceptional284849
import BernoulliDiskSequence284849

/-! The exact real-root count on (-1,1), OEIS A287271. -/
noncomputable section
namespace OMA.BernoulliReal287271

open Complex Polynomial OMA.BernoulliDisk284849 OMA.BernoulliDiskShape284849
open OMA.BernoulliDiskExceptional284849
open scoped ComplexConjugate

/-- Count distinct points, as in the original real-interval question. -/
def interval (n : ℕ) : ℕ := {x : ℝ | -1<x ∧ x<1 ∧ bernoulliFun n x=0}.ncard

private def diskRoots (n : ℕ) : Multiset ℂ := (poly n).roots.filter (fun z => ‖z‖<1)
private def realRoots (n : ℕ) := (diskRoots n).filter (fun z => z.im=0)

private theorem nonzero (n : ℕ) : poly n≠0 := by
  intro eq
  have bad := congrArg (fun p : Polynomial ℂ => p.coeff n) eq
  simp [poly,Polynomial.coeff_bernoulli] at bad

private theorem evaluation (n : ℕ) (x : ℝ) : (poly n).eval (x:ℂ)=(bernoulliFun n x : ℝ) := by
  let p := (Polynomial.bernoulli n).map (algebraMap ℚ ℝ)
  have eq : poly n=p.map ofRealHom := by rw [poly,Polynomial.map_map];congr 1
  rw [eq]
  exact Polynomial.eval_map_apply (p:=p) Complex.ofRealHom x

private theorem real_count (n : ℕ) : interval n=(realRoots n).card := by
  classical
  let S := (realRoots n).toFinset
  have membership (z : ℂ) : z∈S ↔ z.im=0 ∧ ‖z‖<1 ∧ (poly n).eval z=0 := by
    simp only [S,realRoots,diskRoots,Multiset.mem_toFinset,Multiset.mem_filter,
      Polynomial.mem_roots (nonzero n),Polynomial.IsRoot]
    tauto
  have equal : {x : ℝ | -1<x ∧ x<1 ∧ bernoulliFun n x=0} = (S.image Complex.re : Finset ℝ) := by
    ext x
    constructor
    · rintro ⟨lo,hi,zero⟩
      apply Finset.mem_image.mpr
      refine ⟨(x:ℂ),(membership _).2 ⟨by simp,by simpa using abs_lt.mpr ⟨lo,hi⟩,?_⟩,rfl⟩
      rw [evaluation,zero,Complex.ofReal_zero]
    · intro mem
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp mem
      obtain ⟨unit,inside,zero⟩ := (membership z).1 hz
      have eq : (z.re:ℂ)=z := by apply Complex.ext <;> simp [unit]
      have abslt : |z.re|<1 := by
        have inside' : ‖(z.re:ℂ)‖<1 := eq ▸ inside
        simpa only [Complex.norm_real,Real.norm_eq_abs] using inside'
      have val := evaluation n z.re
      rw [eq,zero] at val
      exact ⟨(abs_lt.mp abslt).1,(abs_lt.mp abslt).2,by exact_mod_cast val.symm⟩
  have inj : Set.InjOn Complex.re (S : Set ℂ) := by
    intro z hz w hw same
    exact Complex.ext same (((membership _).mp hz).1.trans ((membership _).mp hw).1.symm)
  rw [interval,equal,Set.ncard_coe_finset,Finset.card_image_of_injOn inj]
  exact Multiset.toFinset_card_of_nodup ((simple_disk n).filter _)

private theorem complement (n : ℕ) :
    ((diskRoots n).filter (fun z => 0<z.im)).card=((diskRoots n).filter (fun z => z.im<0)).card := by
  classical
  have fix : (poly n).map (conj : ℂ →+* ℂ)=poly n := by
    rw [poly,Polynomial.map_map,show (conj : ℂ →+* ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ from Subsingleton.elim _ _]
  have same : (poly n).roots.map conj=(poly n).roots := by
    apply Multiset.eq_of_le_of_card_le
    · simpa only [fix] using Polynomial.map_roots_le_of_injective (poly n) (starRingEnd ℂ).injective
    · simp
  have disk : (diskRoots n).map conj=diskRoots n := by
    unfold diskRoots
    conv_rhs => rw [←same,Multiset.filter_map]
    simp
  conv_lhs => rw [←disk,Multiset.filter_map,Multiset.card_map]
  simp

private theorem partition (s : Multiset ℂ) :
    s.card=(s.filter (fun z => z.im=0)).card+(s.filter (fun z => 0<z.im)).card+
      (s.filter (fun z => z.im<0)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rcases lt_trichotomy z.im 0 with lo|eq|hi
    · simp [lo,lo.ne,lo.not_gt,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · simp [eq,ih,Nat.add_assoc,Nat.add_comm]
    · simp [hi,hi.ne',hi.not_gt,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Exact difference between the complex-disk and real-interval conjectures. -/
theorem difference (n : ℕ) : count n=interval n+2*pairs n := by
  have h := partition (diskRoots n)
  rw [←complement n] at h
  have up : ((diskRoots n).filter (fun z => 0<z.im)).card=upperCount n := by
    simp [diskRoots,upperCount,and_comm]
  rw [up,inside_pairs,←show (realRoots n).card=((diskRoots n).filter (fun z => z.im=0)).card from rfl,
    ←real_count] at h
  change (diskRoots n).card=_
  omega

def model (n : ℕ) : ℕ :=
  if n<17 then [0,1,2,2,3,3,2,2,3,3,4,4,3,3,4,4,5][n]?.getD 0
  else if n%4=1 then 3 else 4

theorem exact_count (n : ℕ) : interval n=model n := by
  have h := difference n
  rw [OMA.BernoulliDiskSequence284849.exact_count] at h
  by_cases big : 18≤n
  · simpa [model,OMA.BernoulliDiskSequence284849.model,pairs,show ¬n<18 by omega,
      show ¬n<17 by omega,show ¬n≤17 by omega,show n≠12 by omega] using h.symm
  · interval_cases n <;> norm_num [model,OMA.BernoulliDiskSequence284849.model,pairs] at h ⊢ <;> omega

theorem periodic_formula {n : ℕ} (hn : 17≤n) : interval n=if n%4=1 then 3 else 4 := by
  simp [exact_count,model,hn.not_gt]

theorem period_four {n : ℕ} (hn : 21≤n) : interval n=interval (n-4) := by
  rw [periodic_formula (by omega),periodic_formula (by omega),show n%4=(n-4)%4 by omega]

/-- Lagneau's odd/even guess fails at 35. Israel's suggested start 13 fails
at 16. Barker's suggested recurrence start 17 fails at 20. -/
theorem exceptions : interval 35=4 ∧ interval 16=5 ∧ interval 20=4 := by
  norm_num [exact_count,model]

theorem positive_difference (n : ℕ) :
    interval n<count n ↔ (6≤n ∧ n≤15) ∨ n=17 := by
  rw [difference]
  unfold pairs
  split_ifs <;> omega

private def numerator : List ℤ := [0,1,2,2,3,2,0,0,0,0,2,2,0,0,0,0,2,0,0,0,-1]

/-- The rational generating function proposed by Barker (denominator cleared). -/
theorem generating_function :
    (1-PowerSeries.X)*(1+PowerSeries.X)*(1+PowerSeries.X^2) *
      (PowerSeries.mk fun n => (interval n:ℤ)) =
    PowerSeries.mk (fun n => numerator[n]?.getD 0) := by
  have factor : (1-PowerSeries.X)*(1+PowerSeries.X)*(1+PowerSeries.X^2) =
      1-(PowerSeries.X : PowerSeries ℤ)^4 := by ring
  rw [factor]
  ext n
  simp only [sub_mul,one_mul,map_sub,PowerSeries.coeff_mk,PowerSeries.coeff_X_pow_mul']
  by_cases hn : 21≤n
  · rw [if_pos (by omega),period_four hn,sub_self]
    have past : numerator.length≤n := by simpa [numerator] using hn
    rw [List.getElem?_eq_none past];rfl
  · simp only [exact_count]
    interval_cases n <;> decide

end OMA.BernoulliReal287271

import BernoulliDiskGrid284849
import BernoulliDiskBoundary284849

noncomputable section
namespace OMA.BernoulliDisk284849

open Complex Metric Set
open scoped Real

/-- OEIS A284849, with zeros counted with multiplicity and the boundary excluded. -/
def count (n : ℕ) : ℕ :=
  ((poly n).roots.filter fun z => ‖z‖<1).card

private def active (n : ℕ) : Finset ℝ := if Even n then grid n else
  if n%4=3 then {-1,-1/2,0,1/2} else {-1/2,0,1/2}

private theorem interior_centers {n : ℕ} {c : ℝ} (hc : c∈grid n)
    (pos : c≠1) (neg : c≠ -1) : |c|≤3/4 := by
  classical
  unfold grid at hc
  split at hc <;> simp at hc <;> rcases hc with h|h|h|h <;> rcases h with h|h <;> subst_vars <;> norm_num at *

private theorem separate {n : ℕ} {a b : ℝ} (ha : a∈grid n) (hb : b∈grid n) (ne : a≠b) :
    1/4≤dist (a:ℂ) (b:ℂ) := by
  classical
  rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq]
  unfold grid at ha hb
  split at ha <;> rename_i h <;> simp [h] at ha hb <;>
    (rcases ha with h|h|h|h <;> rcases h with h|h <;> subst_vars) <;>
    (rcases hb with h|h|h|h <;> rcases h with h|h <;> subst_vars) <;> norm_num at *

private theorem classify {n : ℕ} (large : 28≤n) (c : ℝ) (hc : c∈grid (n+1)) (z : ℂ)
    (hz : z∈closedBall (c:ℂ) (1/16)) (zero : scaled (n+1) z=0) :
    ‖z‖<1 ↔ c∈active (n+1) := by
  by_cases even : Even (n+1)
  · have cs : |c|≤3/4 := by
      simp [grid,even] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> norm_num
    have d := mem_closedBall.mp hz
    rw [dist_eq_norm] at d
    have t := norm_sub_norm_le z (c:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at t
    simp [active,even,hc,show ‖z‖<1 by linarith]
  have odd := Nat.not_even_iff_odd.mp even
  obtain ⟨plus,x,hx,zx,rule⟩ := odd_boundary (by omega : 28≤n+1) odd
  have oneUnique := (local_root large (grid_small hc) (grid_center hc)).1
  by_cases c1 : c=1
  · subst c
    have eq : z=1 := oneUnique.unique ⟨hz,zero⟩ ⟨by simp,plus⟩
    rw [eq]
    simp [active,even]
    split <;> norm_num
  by_cases neg : c= -1
  · subst c
    have eq : z=(x:ℂ) := oneUnique.unique ⟨hz,zero⟩ ⟨by simpa using hx,zx⟩
    rw [eq,Complex.norm_real,Real.norm_eq_abs,rule]
    unfold active
    rw [if_neg even]
    split <;> norm_num [*]
  have bound := interior_centers hc c1 neg
  have d := mem_closedBall.mp hz
  rw [dist_eq_norm] at d
  have t := norm_sub_norm_le z (c:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at t
  rw [iff_true_intro (by linarith : ‖z‖<1)]
  simp [grid,even] at hc
  unfold active
  rw [if_neg even]
  split <;> simp <;> tauto

theorem large_count {k : ℕ} (large : 29≤k) : count k=if k%4=1 then 3 else 4 := by
  classical
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have hn : 28≤n := by omega
  let Q := poly (n+1)
  let R := Q.roots.filter fun z => ‖z‖<1
  have exists' (c : ℝ) (hc:c∈grid (n+1)) :=
    (local_root hn (grid_small hc) (grid_center hc)).1
  let root (c : ℝ) : ℂ := if h:c∈grid (n+1) then (exists' c h).exists.choose else 0
  have chosen (c : ℝ) (h:c∈grid (n+1)) :
      root c∈closedBall (c:ℂ) (1/16) ∧ scaled (n+1) (root c)=0 := by
    simpa [root,h] using (exists' c h).exists.choose_spec
  have member (c : ℝ) (h:c∈active (n+1)) : c∈grid (n+1) := by
    unfold active at h
    split at h
    · exact h
    · rename_i no
      simp [grid,no]
      split at h <;> simp at h <;> tauto
  have agree : Set.InjOn root (active (n+1) : Set ℝ) := by
    intro a ha b hb same
    by_contra ne
    have ga := member a ha
    have gb := member b hb
    have da := mem_closedBall.mp (chosen a ga).1
    have db := mem_closedBall.mp (chosen b gb).1
    have tr := dist_triangle (a:ℂ) (root a) (b:ℂ)
    rw [dist_comm (a:ℂ) (root a),same] at tr
    rw [same] at da
    linarith [separate ga gb ne]
  have nonzero : Q≠0 := by
    intro eq
    have h := congrArg (fun p : Polynomial ℂ => p.coeff (n+1)) eq
    simp [Q,poly,Polynomial.coeff_bernoulli] at h
  have root_iff (z : ℂ) : z∈Q.roots ↔ scaled (n+1) z=0 :=
    (Polynomial.mem_roots nonzero).trans (scaled_zero _ _).symm
  have distinct : R.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    by_cases occurs : z∈R
    · obtain ⟨hz,inside⟩ := Multiset.mem_filter.mp occurs
      have zero := (root_iff z).mp hz
      obtain ⟨c,hc,hzc⟩ := confines (by omega : 28≤n+1) inside.le zero
      have der := (local_root hn (grid_small hc) (grid_center hc)).2 z hzc
      apply (Multiset.count_le_of_le z (Multiset.filter_le _ _)).trans
      rw [Polynomial.count_roots]
      by_contra! many
      have bad := ((Polynomial.one_lt_rootMultiplicity_iff_isRoot nonzero).1 many).2
      have pz : (poly n).eval z=0 := by
        have id : Q.derivative.eval z=0 := bad
        simpa [Q,poly,Polynomial.derivative_map,Polynomial.derivative_bernoulli_add_one,
          Nat.cast_add_one_ne_zero] using id
      exact der (by rw [(scaled_zero n z).2 pz,mul_zero])
    · rw [Multiset.count_eq_zero.mpr occurs];omega
  have roots_eq : R.toFinset=(active (n+1)).image root := by
    ext z
    simp only [Multiset.mem_toFinset,Finset.mem_image]
    constructor
    · intro h
      obtain ⟨hz,inside⟩ := Multiset.mem_filter.mp h
      have zero := (root_iff z).mp hz
      obtain ⟨c,hc,close⟩ := confines (by omega : 28≤n+1) inside.le zero
      exact ⟨c,(classify hn c hc z close zero).1 inside,(exists' c hc).unique (chosen c hc) ⟨close,zero⟩⟩
    · rintro ⟨c,hc,rfl⟩
      have gc := member c hc
      obtain ⟨close,zero⟩ := chosen c gc
      exact Multiset.mem_filter.mpr ⟨(root_iff _).2 zero,(classify hn c gc _ close zero).2 hc⟩
  change R.card=_
  rw [← distinct.dedup,←Multiset.card_toFinset,roots_eq,Finset.card_image_of_injOn agree]
  by_cases par : Even (n+1)
  · have h := Nat.even_iff.mp par
    simp [active,par,grid,show (n+1)%4≠1 by omega]
    norm_num [Finset.card_insert_of_notMem]
  · have h := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp par)
    rcases (show (n+1)%4=1 ∨ (n+1)%4=3 by omega) with a|a <;>
      norm_num [active,par,a,Finset.card_insert_of_notMem]

end OMA.BernoulliDisk284849

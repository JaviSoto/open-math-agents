import Mathlib

/-! The finite monoid step behind fixed-support power-sum classifications. -/
namespace OMA.MestrovicSupportShapes
open Finset
open Filter Topology

/-- On a punctured neighbourhood the norm of an analytic p-adic germ is a
single monomial, unless the germ is identically zero. -/
theorem norm_germ {p : ℕ} [Fact p.Prime] {f : ℚ_[p]→ℚ_[p]}
    (hf : AnalyticAt ℚ_[p] f 0) (non : ¬ ∀ᶠ x in 𝓝 0, f x=0) :
    ∃ m : ℕ, ∃ C : ℝ, 0<C ∧ ∀ᶠ x in 𝓝 0, ‖f x‖=‖x‖^m*C := by
  obtain ⟨m,g,hg,gn,eq⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr non
  have pos := norm_pos_iff.mpr gn
  have nearby := hg.continuousAt (Metric.ball_mem_nhds (g 0) pos)
  refine ⟨m,‖g 0‖,pos,?_⟩
  filter_upwards [eq,nearby] with x ex gx
  have same : ‖g x‖=‖g 0‖ := Padic.norm_eq_of_norm_sub_lt_right (by
    simpa only [Set.mem_preimage,Metric.mem_ball,dist_eq_norm] using gx)
  simp only [ex,sub_zero,smul_eq_mul,norm_mul,norm_pow,same]

/-- Any comparison with a fixed power of the distance to the center is
eventually constant, uniformly over unit directions. -/
theorem analytic_tail {p : ℕ} [Fact p.Prime] {f : ℚ_[p]→ℚ_[p]}
    (hf : AnalyticAt ℚ_[p] f 0) (r : ℕ) :
    ∃ flag : Prop, ∀ᶠ x in 𝓝 0, x≠0 → (‖f x‖≤‖x‖^r ↔ flag) := by
  by_cases zero : ∀ᶠ x in 𝓝 0, f x=0
  · refine ⟨True,?_⟩
    filter_upwards [zero] with x hx _
    simp [hx]
  obtain ⟨m,C,pos,eq⟩ := norm_germ hf zero
  obtain lt|same|gt := lt_trichotomy m r
  · refine ⟨False,?_⟩
    have close := Metric.ball_mem_nhds (0 : ℚ_[p]) (lt_min (by norm_num : (0:ℝ)<1) pos)
    filter_upwards [eq,close] with x ex small nz
    simp only [Metric.mem_ball,dist_zero_right,lt_min_iff] at small
    have bnd : ‖x‖^(r-m-1)≤1 := pow_le_one₀ (norm_nonneg x) small.1.le
    have factor : ‖x‖^(r-m-1)*‖x‖ < C :=
      (mul_le_of_le_one_left (norm_nonneg x) bnd).trans_lt small.2
    rw [ex,show r=m+((r-m-1)+1) by omega,pow_add,pow_succ]
    simp only [iff_false, not_le]
    exact mul_lt_mul_of_pos_left factor (pow_pos (norm_pos_iff.mpr nz) _)
  · refine ⟨C≤1,?_⟩
    filter_upwards [eq] with x ex nz
    rw [ex,same]
    exact (mul_le_iff_le_one_right (pow_pos (norm_pos_iff.mpr nz) r))
  · refine ⟨True,?_⟩
    have close := Metric.ball_mem_nhds (0 : ℚ_[p])
      (lt_min (by norm_num : (0:ℝ)<1) (inv_pos.mpr pos))
    filter_upwards [eq,close] with x ex small _
    simp only [Metric.mem_ball,dist_zero_right,lt_min_iff] at small
    have bnd : ‖x‖^(m-r-1)≤1 := pow_le_one₀ (norm_nonneg x) small.1.le
    have factor : ‖x‖^(m-r-1)*‖x‖ ≤ C⁻¹ :=
      (mul_le_of_le_one_left (norm_nonneg x) bnd).trans small.2.le
    rw [ex,show m=r+((m-r-1)+1) by omega,pow_add,pow_succ,mul_assoc,iff_true]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_mul_of_nonneg_right factor pos.le).trans_eq (inv_mul_cancel₀ pos.ne'))

#print axioms analytic_tail

def reduce (threshold period exponent : ℕ) : ℕ :=
  if exponent < threshold then exponent else threshold + (exponent-threshold)%period

theorem reduce_lt {t h : ℕ} (hh : 0<h) (e : ℕ) : reduce t h e < t+h := by
  unfold reduce
  split_ifs with lt
  · omega
  · have := Nat.mod_lt (e-t) hh
    omega

/-- A tuple of bases in a finite commutative monoid has a single
eventual exponent period, including bases that are not units. The reduction
also preserves any preassigned clipping of the input exponents. -/
theorem classify {ι A : Type*} [Fintype ι] [CommMonoid A] [Finite A]
    (q : ι→A) (bound : ℕ) :
    ∃ t h : ℕ, bound≤t ∧ 0<h ∧ ∀ e : ι→ℕ,
      (∏i,q i^(reduce t h (e i)))=(∏i,q i^(e i)) ∧
      (∀i,min bound (reduce t h (e i))=min bound (e i)) := by
  classical
  obtain ⟨u,v,lt,eqv⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f:=fun n : ℕ => q^n) (fun _ => Set.mem_univ _)
  let t:=max bound u
  let h:=v-u
  refine ⟨t,h,le_max_left ..,by dsimp [h];omega,?_⟩
  have add (j : ℕ) : q^(v+j)=q^(u+j) := by
    simp only [pow_add,eqv]
  have periodic : Function.Periodic (fun j : ℕ=>q^(t+j)) h := by
    intro j
    change q^(t+(j+h))=q^(t+j)
    have ut : u≤t := le_max_right .. 
    have := add (t-u+j)
    simpa only [show t+(j+h)=v+(t-u+j) by dsimp [h];omega,
      show t+j=u+(t-u+j) by omega] using this
  have same (a : ℕ) : q^(reduce t h a)=q^a := by
    unfold reduce
    split_ifs with lt
    · rfl
    · have eq := periodic.nsmul ((a-t)/h) ((a-t)%h)
      have rem := Nat.mod_add_div (a-t) h
      change q^(t+((a-t)%h+((a-t)/h)*h))=q^(t+(a-t)%h) at eq
      rw [mul_comm ((a-t)/h) h,rem] at eq
      change q^(t+(a-t))=q^(t+(a-t)%h) at eq
      simpa [Nat.add_sub_of_le (by omega : t≤a)] using eq.symm
  intro e
  refine ⟨prod_congr rfl (fun i _ => ?_),fun i => ?_⟩
  · exact congrFun (same (e i)) i
  · unfold reduce
    split_ifs with lt
    · rfl
    · have bt : bound≤t := le_max_left .. 
      omega

#print axioms classify

/-- An infinite union of exponent boxes of a common period contains an
entire coordinate ray, with each of the other exponents held fixed. -/
theorem axis {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Set (ι→ℕ))
    (t h : ℕ) (_hh : 0<h)
    (recognizes : ∀ e f : ι→ℕ, (∀i,reduce t h (e i)=reduce t h (f i)) →
      (e∈Z ↔ f∈Z)) (inf : Z.Infinite) :
    ∃ e∈Z, ∃ i, t≤e i ∧ ∀ j : ℕ, Function.update e i (e i+j*h) ∈ Z := by
  classical
  let : Infinite Z := inf.to_subtype
  have large : ∃ e : Z, ∃ i, t≤e.1 i := by
    by_contra! small
    let f (e : Z) (i : ι) : Fin t := ⟨e.1 i,small e i⟩
    obtain ⟨u,v,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
    exact ne (Subtype.ext (funext (fun i => congrArg Fin.val (congrFun eq i))))
  obtain ⟨e,i,hi⟩ := large
  refine ⟨e.1,e.2,i,hi,fun j => (recognizes _ _ ?_).mp e.2⟩
  intro k
  by_cases eq : k=i
  · subst k; rw [Function.update_self]
    have larger := hi.trans (Nat.le_add_right (e.1 i) (j*h))
    simp only [reduce,if_neg (not_lt.mpr hi),if_neg (not_lt.mpr larger)]
    rw [show e.1 i+j*h-t=(e.1 i-t)+j*h by omega, Nat.add_mul_mod_self_right]
  · rw [Function.update_of_ne eq]

#print axioms axis
end OMA.MestrovicSupportShapes

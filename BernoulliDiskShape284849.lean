import BernoulliDiskTable284849

/-! Classifying the positions of the individual roots certified by rational disks. -/
noncomputable section
namespace OMA.BernoulliDiskShape284849
open Complex Metric Set Polynomial
open scoped ComplexConjugate
open OMA.BernoulliDisk284849 OMA.BernoulliDiskFinite284849 OMA.BernoulliDiskTable284849

private theorem eval_conjugate (p : ℚ[X]) (z : ℂ) :
    (p.map (algebraMap ℚ ℂ)).eval (conj z) = conj ((p.map (algebraMap ℚ ℂ)).eval z) := by
  have h := Polynomial.eval_map_apply (p:=p.map (algebraMap ℚ ℂ)) (conj : ℂ →+* ℂ) z
  rwa [Polynomial.map_map,show (conj : ℂ →+* ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ from Subsingleton.elim _ _] at h

private theorem conjugate_ball {x z : ℂ} {r : ℝ} (hx : x.im=0) (hz : z∈closedBall x r) :
    conj z∈closedBall x r := by
  rw [mem_closedBall,Complex.dist_conj_comm,Complex.conj_eq_iff_im.mpr hx]
  exact hz

private theorem degree_bounds (n : ℕ) : poly n≠0 ∧ (poly n).natDegree≤n := by
  constructor
  · intro h
    have bad := congrArg (fun p : Polynomial ℂ => p.coeff n) h
    simp [poly,Polynomial.coeff_bernoulli] at bad
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp [poly,Polynomial.coeff_bernoulli,not_le.mpr hj]

private theorem exhaust {M r : ℚ} {s : List ℚ} {cs : Finset Point}
    (rp : 0<r) (pass : checked M r s cs) (non : P s≠0) (enough : (P s).natDegree≤cs.card) :
    ∃ f : Point → ℂ, (∀ c∈cs, f c∈closedBall (toC c) (r:ℝ) ∧ (P s).eval (f c)=0) ∧
      Set.InjOn f (cs:Set Point) ∧ (cs.image f).val=(P s).roots := by
  classical
  have choice (c : Point) (hc : c∈cs) := (disk rp (pass.1 c hc)).exists
  let f (c : Point) : ℂ := if hc:c∈cs then (choice c hc).choose else 0
  have cert (c : Point) (hc : c∈cs) :
      f c∈closedBall (toC c) (r:ℝ) ∧ (P s).eval (f c)=0 := by
    simpa [f,hc] using (choice c hc).choose_spec
  have inj : Set.InjOn f (cs:Set Point) := by
    intro c hc d hd eq
    by_contra ne
    have dist' := dist_triangle (toC c) (f c) (toC d)
    rw [dist_comm (toC c) (f c),eq] at dist'
    have cclose := mem_closedBall.mp (cert c hc).1
    rw [eq] at cclose
    have dclose := mem_closedBall.mp (cert d hd).1
    have dmax : max |(c.1:ℝ)-d.1| |(c.2:ℝ)-d.2| ≤ dist (toC c) (toC d) := by
      simpa [toC,dist_eq_norm] using max_le (Complex.abs_re_le_norm (toC c-toC d)) (Complex.abs_im_le_norm (toC c-toC d))
    have sep := pass.2.2 c hc d hd ne
    have sep' : 2*(r:ℝ) < max |(c.1:ℝ)-d.1| |(c.2:ℝ)-d.2| := by unfold apart at sep;exact_mod_cast sep
    linarith
  refine ⟨f,cert,inj,Multiset.eq_of_le_of_card_le ?_ ?_⟩
  · apply Finset.val_le_iff_val_subset.mpr
    intro x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    exact (Polynomial.mem_roots non).2 (cert c hc).2
  · change (P s).roots.card ≤ (cs.image f).card
    rw [Finset.card_image_of_injOn inj]
    exact (P s).card_roots'.trans enough

/-- Upper nonreal roots strictly inside the unit disk (with multiplicity). -/
def upperCount (n : ℕ) := ((poly n).roots.filter (fun z => ‖z‖<1 ∧ 0<z.im)).card

def upperCenter (r : ℚ) (c : Point) : Prop := inside r c ∧ 0<c.2
deriving instance Decidable for upperCenter

/-- Certificate for a finite row: it counts the upper-half roots and identifies any unit root. -/
theorem finite_shape {n val : ℕ} {M r : ℚ} {cs : Finset Point}
    (small : n≤28) (rp : 0<r) (rs : r<1) (size : n≤cs.card)
    (pass : checked M r (terms n) cs)
    (axis : ∀ c∈cs,c.2=0 ∨ r < |c.2|)
    (one : (1,0)∈cs → Odd n ∧ 1<n)
    (answer : (cs.filter (upperCenter r)).card=val) :
    upperCount n=val ∧ ∀ z∈(poly n).roots, ‖z‖=1 → z=1 ∧ Odd n ∧ 1<n := by
  classical
  have ident := real_polynomial small
  have nz : P (terms n)≠0 := by rw [ident];exact (degree_bounds n).1
  have deg : (P (terms n)).natDegree≤cs.card := by rw [ident];exact (degree_bounds n).2.trans size
  obtain ⟨f,hf,inj,roots⟩ := exhaust rp pass nz deg
  have rpos : 0<(r:ℝ) := by exact_mod_cast rp
  have rlt : (r:ℝ)<1 := by exact_mod_cast rs
  have classify (c : Point) (hc : c∈cs) :
      (‖f c‖<1 ↔ inside r c) ∧ (‖f c‖=1 → f c=1 ∧ Odd n ∧ 1<n) := by
    have h := hf c hc
    have close := mem_closedBall.mp h.1
    rw [dist_eq_norm] at close
    have n1 := norm_sub_norm_le (f c) (toC c)
    have n2 := norm_sub_norm_le (toC c) (f c)
    rw [norm_sub_rev] at n2
    have sq : ‖toC c‖^2=(mag2 c:ℝ) := by rw [Complex.sq_norm];simp [toC,mag2,Complex.normSq_apply];ring
    rcases pass.2.1 c hc with inner|outer|⟨pt,van⟩
    · have bound : (mag2 c:ℝ)<(1-(r:ℝ))^2 := by unfold inside at inner;exact_mod_cast inner
      have normlt : ‖toC c‖<1-(r:ℝ) := by
        by_contra! ge
        nlinarith [mul_self_le_mul_self (by linarith : 0≤1-(r:ℝ)) ge]
      have yes : ‖f c‖<1 := by linarith
      exact ⟨iff_of_true yes inner,fun eq => (yes.ne eq).elim⟩
    · have bound : (1+(r:ℝ))^2<(mag2 c:ℝ) := by exact_mod_cast outer
      have large : 1+(r:ℝ)<‖toC c‖ := by
        by_contra! le
        nlinarith [mul_self_le_mul_self (norm_nonneg (toC c)) le]
      have out : 1<‖f c‖ := by linarith
      have no : ¬inside r c := by unfold inside;nlinarith
      exact ⟨iff_of_false (not_lt.mpr out.le) no,fun eq => (out.ne' eq).elim⟩
    · have z0 : (P (terms n)).eval (toC c)=0 := by
        rw [(jet_spec c _).1,van]
        apply Complex.ext <;> norm_num [toC]
      have eq := (disk rp (pass.1 c hc)).unique h ⟨mem_closedBall_self rpos.le,z0⟩
      have loc : toC c=1 := by rw [pt];apply Complex.ext <;> norm_num [toC]
      have no : ¬inside r c := by
        rw [pt];unfold inside mag2;norm_num
        rw [abs_of_nonneg (by linarith : 0≤1-r)];linarith
      rw [eq,loc]
      simp [no,one (pt ▸ hc)]
  have upper (c : Point) (hc : c∈cs) : 0<(f c).im ↔ 0<c.2 := by
    have h := hf c hc
    rcases axis c hc with ax|off
    · have center : (toC c).im=0 := by simp [toC,ax]
      have conjZero : (P (terms n)).eval (conj (f c))=0 := by
        rw [P,eval_conjugate,show ((polynomial (terms n)).map (algebraMap ℚ ℂ)).eval (f c)=0 from h.2,map_zero]
      have eq := (disk rp (pass.1 c hc)).unique ⟨conjugate_ball center h.1,conjZero⟩ h
      simp [Complex.conj_eq_iff_im.mp eq,ax]
    · have dev := Complex.abs_im_le_norm (f c-toC c)
      have close := mem_closedBall.mp h.1
      rw [dist_eq_norm] at close
      have diff : |(f c).im-(c.2:ℝ)|≤(r:ℝ) := by simpa [toC] using dev.trans close
      have sep : (r:ℝ) < |(c.2:ℝ)| := by exact_mod_cast off
      have ed := abs_le.mp diff
      rw [lt_abs] at sep
      constructor
      · intro pos;exact_mod_cast (by rcases sep with lt|lt <;> linarith : (0:ℝ)<c.2)
      · intro pos;have pos' : (0:ℝ)<c.2 := by exact_mod_cast pos
        rcases sep with lt|lt <;> linarith
  have zones : (cs.image f).filter (fun z => ‖z‖<1 ∧ 0<z.im) = (cs.filter (upperCenter r)).image f := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_image,upperCenter]
    constructor
    · rintro ⟨⟨c,hc,rfl⟩,inner,up⟩
      exact ⟨c,⟨hc,((classify c hc).1).1 inner,(upper c hc).1 up⟩,rfl⟩
    · rintro ⟨c,⟨hc,inner,up⟩,rfl⟩
      exact ⟨⟨c,hc,rfl⟩,((classify c hc).1).2 inner,(upper c hc).2 up⟩
  rw [ident] at roots
  constructor
  · unfold upperCount
    rw [←roots]
    change ((cs.image f).filter _).card=val
    rw [zones,Finset.card_image_of_injOn (inj.mono (Finset.filter_subset _ _)),answer]
  · rw [←roots]
    intro z hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    exact (classify c hc).2

/-- All closed-disk zeros are real from degree 29 on; the only possible
boundary point is 1, in odd degree. -/
theorem large_shape {k : ℕ} (hk : 29≤k) :
    upperCount k=0 ∧ ∀ z∈(poly k).roots, ‖z‖=1 → z=1 ∧ Odd k ∧ 1<k := by
  classical
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have real (z : ℂ) (hz : z∈(poly (n+1)).roots) (hn : ‖z‖≤1) : z.im=0 := by
    have zero := (Polynomial.mem_roots (degree_bounds _).1).1 hz
    have van := (scaled_zero _ _).2 zero
    obtain ⟨c,hc,hz'⟩ := confines (by omega : 28≤n+1) hn van
    apply Complex.conj_eq_iff_im.mp
    apply (local_root (by omega : 28≤n) (grid_small hc) (grid_center hc)).1.unique _ ⟨hz',van⟩
    refine ⟨conjugate_ball (Complex.ofReal_im _) hz',(scaled_zero _ _).2 ?_⟩
    rw [poly,eval_conjugate,show ((Polynomial.bernoulli (n+1)).map (algebraMap ℚ ℂ)).eval z=0 from zero,map_zero]
  constructor
  · apply Multiset.card_eq_zero.mpr
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨mem,inner,up⟩ := Multiset.mem_filter.mp hz
    exact up.ne' (real z mem inner.le)
  · intro z mem unit
    have zero := (Polynomial.mem_roots (degree_bounds _).1).1 mem
    have van := (scaled_zero _ _).2 zero
    obtain ⟨c,hc,near⟩ := confines (by omega : 28≤n+1) unit.le van
    have odd : Odd (n+1) := by
      by_contra no
      have even : Even (n+1) := (Nat.not_odd_iff_even).1 no
      have cb : |c|≤3/4 := by
        simp [grid,even] at hc
        rcases hc with rfl|rfl|rfl|rfl <;> norm_num
      have close := mem_closedBall.mp near
      rw [dist_eq_norm] at close
      have cmp := norm_sub_norm_le z (c:ℂ)
      rw [Complex.norm_real,Real.norm_eq_abs,unit] at cmp
      linarith
    refine ⟨?_,odd,by omega⟩
    have re := real z mem unit.le
    have eqz : (z.re:ℂ)=z := by apply Complex.ext <;> simp [re]
    have normre : |z.re|=1 := by rwa [←eqz,Complex.norm_real,Real.norm_eq_abs] at unit
    rcases eq_or_eq_neg_of_abs_eq normre with same|same
    ·
      simpa [same] using eqz.symm
    · have zm : z = -1 := by simpa [same] using eqz.symm
      have b0 := bernoulli_eq_zero_of_odd odd (by omega : 1<n+1)
      have prev : Even n := Nat.even_iff.mpr (by have := Nat.odd_iff.mp odd;omega)
      have val := Polynomial.bernoulli_eval_one_add (n+1) (-1)
      simp [Polynomial.bernoulli_eval_zero,b0,prev.neg_one_pow] at val
      have eval : (Polynomial.bernoulli (n+1)).eval (-1) = -((n+1:ℕ):ℚ) := by push_cast;linarith
      have mapped := Polynomial.eval_map_apply (p:=Polynomial.bernoulli (n+1)) (algebraMap ℚ ℂ) (-1)
      rw [eval] at mapped
      rw [zm] at zero
      change ((Polynomial.bernoulli (n+1)).map (algebraMap ℚ ℂ)).eval (-1)=0 at zero
      simp only [map_neg,map_one,map_natCast] at mapped
      rw [zero] at mapped
      exfalso
      exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega : n+1≠0)) : -((n+1:ℕ):ℂ)≠0) mapped.symm

theorem one_root {n : ℕ} (odd : Odd n) (hn : 1<n) : (1:ℂ)∈(poly n).roots := by
  apply (Polynomial.mem_roots (degree_bounds _).1).2
  change (poly n).eval 1=0
  rw [poly,Polynomial.eval_one_map,Polynomial.bernoulli_eval_one,
    bernoulli'_eq_zero_of_odd odd hn,map_zero]

theorem finite_simple {n : ℕ} {M r : ℚ} {cs : Finset Point} (small : n≤28)
    (rp : 0<r) (size : n≤cs.card) (pass : checked M r (terms n) cs) :
    (poly n).roots.Nodup := by
  have ident := real_polynomial small
  have nz : P (terms n)≠0 := by rw [ident];exact (degree_bounds n).1
  have deg : (P (terms n)).natDegree≤cs.card := by rw [ident];exact (degree_bounds n).2.trans size
  obtain ⟨f,_,_,roots⟩ := exhaust rp pass nz deg
  rw [←ident,←roots]
  exact (cs.image f).nodup

theorem large_simple {k : ℕ} (hk : 29≤k) :
    ((poly k).roots.filter (fun z => ‖z‖<1)).Nodup := by
  classical
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  by_cases occurs : z∈(poly (n+1)).roots.filter (fun w => ‖w‖<1)
  · obtain ⟨mem,inside⟩ := Multiset.mem_filter.mp occurs
    have van := (scaled_zero _ _).2 ((Polynomial.mem_roots (degree_bounds _).1).mp mem)
    obtain ⟨c,hc,close⟩ := confines (by omega : 28≤n+1) inside.le van
    have der := (local_root (by omega : 28≤n) (grid_small hc) (grid_center hc)).2 z close
    apply (Multiset.count_le_of_le z (Multiset.filter_le _ _)).trans
    rw [Polynomial.count_roots]
    by_contra! multiple
    have bad := ((Polynomial.one_lt_rootMultiplicity_iff_isRoot (degree_bounds _).1).1 multiple).2
    have pz : (poly n).eval z=0 := by
      have id : (poly (n+1)).derivative.eval z=0 := bad
      simpa [poly,Polynomial.derivative_map,Polynomial.derivative_bernoulli_add_one,
        Nat.cast_add_one_ne_zero] using id
    exact der (by rw [(scaled_zero n z).2 pz,mul_zero])
  · rw [Multiset.count_eq_zero.mpr occurs];omega

end OMA.BernoulliDiskShape284849

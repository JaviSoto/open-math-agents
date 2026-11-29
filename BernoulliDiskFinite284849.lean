import BernoulliDiskLocal284849

/-! Rational certificates for a complete set of disjoint polynomial-root disks. -/
namespace OMA.BernoulliDiskFinite284849

open Complex Metric Set Polynomial
open OMA.BernoulliDisk284849 (local_zero)

abbrev Point := ℚ × ℚ

def plus (x y : Point) : Point := (x.1+y.1,x.2+y.2)
def times (x y : Point) : Point := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def upper (x : Point) : ℚ := |x.1|+|x.2|
def lower (x : Point) : ℚ := max |x.1| |x.2|
def mag2 (x : Point) : ℚ := x.1^2+x.2^2
noncomputable def toC (x : Point) : ℂ := ⟨(x.1:ℝ),(x.2:ℝ)⟩

private theorem plusC (x y : Point) : toC (plus x y)=toC x+toC y := by apply Complex.ext <;> simp [toC,plus]
private theorem timesC (x y : Point) : toC (times x y)=toC x*toC y := by
  apply Complex.ext <;> simp [toC,times,Complex.mul_re,Complex.mul_im]
private theorem upperC (x : Point) : ‖toC x‖ ≤ (upper x:ℝ) := by
  simpa [toC,upper] using Complex.norm_le_abs_re_add_abs_im (toC x)
private theorem lowerC (x : Point) : (lower x:ℝ) ≤ ‖toC x‖ := by
  simpa [toC,lower] using max_le (Complex.abs_re_le_norm (toC x)) (Complex.abs_im_le_norm (toC x))
private theorem sqC (x : Point) : ‖toC x‖^2=(mag2 x:ℝ) := by
  rw [Complex.sq_norm]
  simp [toC,mag2,Complex.normSq_apply]
  ring

noncomputable def polynomial : List ℚ → ℚ[X]
  | [] => 0
  | a::s => C a + X * polynomial s

/-- Horner evaluation of P and P' simultaneously, ascending coefficient order. -/
def jet (x : Point) : List ℚ → Point × Point
  | [] => ((0,0),(0,0))
  | a::s => let (u,v) := jet x s
            (plus (a,0) (times x u),plus u (times x v))

/-- Uniform bounds for P, its first and its second derivative on the radius-M disk. -/
def major (M : ℚ) : List ℚ → ℚ × ℚ × ℚ
  | [] => (0,0,0)
  | a::s => let (u,v,w) := major M s
            (|a|+M*u,u+M*v,2*v+M*w)

noncomputable def P (a : List ℚ) := (polynomial a).map (algebraMap ℚ ℂ)

private lemma consP (a : ℚ) (s : List ℚ) : P (a::s)=C (a:ℂ)+X*P s := by simp [P,polynomial]
private lemma firstP (a : ℚ) (s : List ℚ) : (P (a::s)).derivative=P s+X*(P s).derivative := by
  simp [consP,Polynomial.derivative_mul]
private lemma secondP (a : ℚ) (s : List ℚ) :
    (P (a::s)).derivative.derivative=(P s).derivative+(P s).derivative + X*(P s).derivative.derivative := by
  simp [firstP,Polynomial.derivative_mul,add_assoc]

theorem jet_spec (x : Point) (s : List ℚ) :
    (P s).eval (toC x)=toC (jet x s).1 ∧ (P s).derivative.eval (toC x)=toC (jet x s).2 := by
  induction s with
  | nil => simp [P,polynomial,jet,toC]; rfl
  | cons a s ih =>
      rw [firstP,consP]
      simp only [jet,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_X,plusC,timesC,ih.1,ih.2]
      have ratpoint : toC (a,0)=(a:ℂ) := by apply Complex.ext <;> simp [toC]
      simp [ratpoint]

theorem major_spec (M : ℚ) (hM : 0≤M) (s : List ℚ) (z : ℂ) (hz : ‖z‖≤(M:ℝ)) :
    ‖(P s).eval z‖≤((major M s).1:ℝ) ∧ ‖(P s).derivative.eval z‖≤((major M s).2.1:ℝ) ∧
    ‖(P s).derivative.derivative.eval z‖≤((major M s).2.2:ℝ) := by
  induction s with
  | nil => simp [P,polynomial,major]
  | cons a s ih =>
      obtain ⟨base,first,second⟩ := ih
      rw [secondP,firstP,consP]
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,major]
      push_cast
      constructor
      · apply (norm_add_le _ _).trans
        rw [norm_mul,Complex.norm_ratCast]
        gcongr
      constructor
      · apply (norm_add_le _ _).trans
        rw [norm_mul]
        gcongr
      · apply (norm_add_le _ _).trans
        rw [norm_mul]
        apply add_le_add _ (mul_le_mul hz second (norm_nonneg _) (by exact_mod_cast hM))
        exact (norm_add_le _ _).trans (by linarith)

def good (M r : ℚ) (s : List ℚ) (x : Point) : Prop :=
  upper x+r≤M ∧ 0<lower (jet x s).2 ∧
  2*upper (jet x s).1≤r*lower (jet x s).2 ∧ 2*(major M s).2.2*r≤lower (jet x s).2
deriving instance Decidable for good

theorem disk {M r : ℚ} {s : List ℚ} (hr : 0<r) {x : Point} (h : good M r s x) :
    ∃! z : ℂ, z∈closedBall (toC x) (r:ℝ) ∧ (P s).eval z=0 := by
  obtain ⟨inside,nz,center,curv⟩ := h
  let c := toC x
  let A := (P s).derivative.eval c
  have lo : (lower (jet x s).2:ℝ)≤‖A‖ := by simpa [A,c,(jet_spec x s).2] using lowerC (jet x s).2
  have rp : 0<(r:ℝ) := by exact_mod_cast hr
  have bound : ‖c‖+(r:ℝ)≤M := by
    have cmp : (upper x:ℝ)+(r:ℝ)≤M := by exact_mod_cast inside
    linarith [upperC x]
  have Mpos : 0≤M := by exact_mod_cast (show (0:ℝ)≤M by linarith [norm_nonneg c])
  apply local_zero (A:=A) rp (norm_pos_iff.mp ((by exact_mod_cast nz : (0:ℝ)<lower (jet x s).2).trans_le lo))
    (fun z => (P s).hasDerivAt z)
  · rw [(jet_spec x s).1]
    have cmp : 2*(upper (jet x s).1:ℝ)≤(r:ℝ)*lower (jet x s).2 := by exact_mod_cast center
    nlinarith [upperC (jet x s).1,mul_le_mul_of_nonneg_left lo rp.le]
  · intro z hz
    let H := ((major M s).2.2:ℝ)
    have M2 (w : ℂ) (hw : w∈closedBall c (r:ℝ)) : ‖(P s).derivative.derivative.eval w‖≤H := by
      apply (major_spec M Mpos s w _).2.2
      have dh := mem_closedBall.mp hw
      rw [dist_eq_norm] at dh
      linarith [norm_sub_norm_le w c]
    have near := (convex_closedBall c (r:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ => ((P s).derivative.hasDerivAt w).hasDerivWithinAt) M2 (mem_closedBall_self rp.le) hz
    have hpos := M2 c (mem_closedBall_self rp.le)
    have Hpos : 0≤H := (norm_nonneg _).trans hpos
    have cmp : 2*H*(r:ℝ)≤(lower (jet x s).2:ℝ) := by dsimp [H];exact_mod_cast curv
    have dh := mem_closedBall.mp hz
    rw [dist_eq_norm] at dh
    change ‖(P s).derivative.eval z-(P s).derivative.eval c‖≤_
    nlinarith [mul_le_mul_of_nonneg_left dh Hpos]

def inside (r : ℚ) (x : Point) : Prop := mag2 x < (1-r)^2
deriving instance Decidable for inside

def apart (r : ℚ) (x y : Point) : Prop := 2*r < max |x.1-y.1| |x.2-y.2|
deriving instance Decidable for apart

def checked (M r : ℚ) (s : List ℚ) (cs : Finset Point) : Prop :=
  (∀ x∈cs, good M r s x) ∧
  (∀ x∈cs, inside r x ∨ (1+r)^2 < mag2 x ∨ (x=(1,0) ∧ (jet x s).1=(0,0))) ∧
  ∀ x∈cs,∀ y∈cs,x≠y → apart r x y
deriving instance Decidable for checked

theorem count_certificate {M r : ℚ} {s : List ℚ} {cs : Finset Point}
    (rp : 0<r) (rsmall : r<1) (pass : checked M r s cs) (non : P s≠0) (enough : (P s).natDegree≤cs.card) :
    ((P s).roots.filter (fun z => ‖z‖<1)).card = (cs.filter (inside r)).card := by
  classical
  obtain ⟨all,region,separation⟩ := pass
  have choice (c : Point) (hc : c∈cs) := disk rp (all c hc)
  let root (c : Point) : ℂ := if h:c∈cs then (choice c h).exists.choose else 0
  have hroot (c : Point) (hc : c∈cs) :
      root c∈closedBall (toC c) (r:ℝ) ∧ (P s).eval (root c)=0 := by
    simpa [root,hc] using (choice c hc).exists.choose_spec
  have inj : Set.InjOn root (cs : Set Point) := by
    intro c hc d hd eq
    by_contra ne
    have dist' := dist_triangle (toC c) (root c) (toC d)
    rw [dist_comm (toC c) (root c),eq] at dist'
    have cclose := mem_closedBall.mp (hroot c hc).1
    rw [eq] at cclose
    have dclose := mem_closedBall.mp (hroot d hd).1
    have dmax : max |(c.1:ℝ)-d.1| |(c.2:ℝ)-d.2| ≤ dist (toC c) (toC d) := by
      simpa [toC,dist_eq_norm] using max_le (Complex.abs_re_le_norm (toC c-toC d)) (Complex.abs_im_le_norm (toC c-toC d))
    have sep := separation c hc d hd ne
    have sep' : 2*(r:ℝ) < max |(c.1:ℝ)-d.1| |(c.2:ℝ)-d.2| := by unfold apart at sep;exact_mod_cast sep
    linarith
  have sub : (cs.image root).val ≤ (P s).roots := by
    apply Finset.val_le_iff_val_subset.mpr
    intro x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    exact (Polynomial.mem_roots non).2 (hroot c hc).2
  have eqroots : (cs.image root).val=(P s).roots := by
    apply Multiset.eq_of_le_of_card_le sub
    change (P s).roots.card ≤ (cs.image root).card
    rw [Finset.card_image_of_injOn inj]
    exact (P s).card_roots'.trans enough
  have rp' : 0<(r:ℝ) := by exact_mod_cast rp
  have one : (r:ℝ)<1 := by exact_mod_cast rsmall
  have classify (c : Point) (hc : c∈cs) : ‖root c‖<1 ↔ inside r c := by
    have close := mem_closedBall.mp (hroot c hc).1
    rw [dist_eq_norm] at close
    have n1 := norm_sub_norm_le (root c) (toC c)
    have n2 := norm_sub_norm_le (toC c) (root c)
    rw [norm_sub_rev] at n2
    have sq := sqC c
    constructor
    · intro inner
      rcases region c hc with good|outer|⟨eq,van⟩
      · exact good
      · have bound : (1+(r:ℝ))^2<(mag2 c:ℝ) := by exact_mod_cast outer
        nlinarith [norm_nonneg (toC c),sq_nonneg (1+(r:ℝ)-‖toC c‖),
          mul_self_le_mul_self (norm_nonneg (toC c)) (by linarith : ‖toC c‖≤1+(r:ℝ))]
      · have z0 : (P s).eval (toC c)=0 := by
          rw [(jet_spec c s).1,van]
          apply Complex.ext <;> norm_num [toC]
        have eq' := (choice c hc).unique (hroot c hc) ⟨mem_closedBall_self rp'.le,z0⟩
        rw [eq',eq] at inner
        have pt : toC (1,0)=1 := by apply Complex.ext <;> norm_num [toC]
        simp [pt] at inner
    · intro yes
      have bound : (mag2 c:ℝ)<(1-(r:ℝ))^2 := by unfold inside at yes;exact_mod_cast yes
      have normlt : ‖toC c‖<1-(r:ℝ) := by
        by_contra! ge
        nlinarith [mul_self_le_mul_self (by linarith : 0≤1-(r:ℝ)) ge]
      linarith
  have filt : (cs.image root).filter (fun z => ‖z‖<1)= (cs.filter (inside r)).image root := by
    ext z
    constructor
    · rintro h
      obtain ⟨mem,inside'⟩ := Finset.mem_filter.mp h
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp mem
      exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,(classify c hc).1 inside'⟩,rfl⟩
    · rintro h
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ h1,(classify c h1).2 h2⟩
  rw [←eqroots]
  change ((cs.image root).filter fun z => ‖z‖<1).card=_
  rw [filt,Finset.card_image_of_injOn (inj.mono (Finset.filter_subset _ _))]

end OMA.BernoulliDiskFinite284849

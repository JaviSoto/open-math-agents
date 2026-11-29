import MultinacciAngles

noncomputable section
namespace OMA.Multinacci

open Complex Polynomial Set
open scoped Real ComplexConjugate

private def poly (k : ℕ) : ℂ[X] :=
  X^k - ∑ j ∈ Finset.range k, X^j

private lemma poly_eval (k : ℕ) (z : ℂ) : (poly k).eval z=value k z := by
  simp [poly,value]

private lemma poly_ne_zero {k : ℕ} (hk : 2≤k) : poly k ≠ 0 := by
  intro zero
  have he := congrArg (fun f : ℂ[X] => f.eval 1) zero
  rw [poly_eval] at he
  have hk' : (k:ℂ) ≠ 1 := by exact_mod_cast (show k≠1 by omega)
  apply hk'
  have e : 1-(k:ℂ)=0 := by simpa [value] using he
  exact (sub_eq_zero.mp e).symm

private lemma degree_le (k : ℕ) : (poly k).natDegree ≤ k := by
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · simp
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    simpa using (Finset.mem_range.mp hj).le

private lemma polar_unique {a b : ℝ} (ha : a∈Ico 0 (2*Real.pi)) (hb : b∈Ico 0 (2*Real.pi))
    (eqn : exp ((a:ℂ)*I)=exp ((b:ℂ)*I)) : a=b := by
  obtain ⟨j,ej⟩ := exp_eq_exp_iff_exists_int.mp eqn
  have e := congrArg Complex.im ej
  simp [mul_assoc] at e
  rcases lt_trichotomy j 0 with neg|rfl|pos
  · have hn : (j:ℝ)≤-1 := by exact_mod_cast (show j≤-1 by omega)
    nlinarith [ha.1,hb.2, mul_nonneg (show 0≤-(j:ℝ)-1 by linarith) Real.pi_pos.le]
  · simpa using e
  · have hp : (1:ℝ)≤j := by exact_mod_cast (show 1≤j by omega)
    nlinarith [hb.1,ha.2,mul_nonneg (sub_nonneg.mpr hp) Real.pi_pos.le]

private lemma slot_gap {k : ℕ} (hk : 0<k) {h j : Fin k} (order : h<j) {a b : ℝ}
    (ha : |a-2*Real.pi*h.val/k|<Real.pi/(6*k))
    (hb : |b-2*Real.pi*j.val/k|<Real.pi/(6*k)) : 5*Real.pi/(3*k)<b-a := by
  have kpos : (0:ℝ)<k := by exact_mod_cast hk
  have hj : (h.val:ℝ)+1≤j.val := by exact_mod_cast order
  have hi := (abs_lt.mp ha).2
  have lo := (abs_lt.mp hb).1
  field_simp at hi lo ⊢
  nlinarith [mul_nonneg (show 0 ≤ (j.val:ℝ)-h.val-1 by linarith) Real.pi_pos.le]

/-- The angular localization accounts for every root of the original polynomial. -/
theorem label_roots {k : ℕ} (hk : 2≤k) :
    ∃ (z : Fin k → ℂ) (θ : Fin k → ℝ), Function.Injective z ∧
      (∀ w, value k w=0 ↔ ∃ h, z h=w) ∧
      (∀ h, 0<‖z h‖ ∧ θ h∈Ico 0 (2*Real.pi) ∧
        z h=(‖z h‖:ℂ)*exp (((θ h):ℂ)*I)) ∧
      ∀ h j, h<j → 5*Real.pi/(3*k)<θ j-θ h := by
  classical
  choose z θ zero pos ran phase near using (fun h : Fin k => gomez hk h.isLt)
  have gap := fun (h j : Fin k) (hj : h<j) => slot_gap (by omega : 0<k) hj (near h) (near j)
  have inj : Function.Injective z := by
    intro h j hz
    have e : exp (((θ h):ℂ)*I) = exp (((θ j):ℂ)*I) := by
      apply mul_left_cancel₀ (a:=(‖z j‖:ℂ)) (by exact_mod_cast (pos j).ne')
      calc
        _ = z h := by simpa only [hz] using (phase h).symm
        _ = z j := hz
        _ = _ := phase j
    have eθ := polar_unique (ran h) (ran j) e
    rcases lt_trichotomy h j with lt|eq|gt
    · have := gap h j lt
      rw [eθ,sub_self] at this
      linarith [show 0<5*Real.pi/(3*k) by positivity]
    · exact eq
    · have := gap j h gt
      rw [eθ,sub_self] at this
      linarith [show 0<5*Real.pi/(3*k) by positivity]
  have mem (w : ℂ) : w∈(poly k).roots.toFinset ↔ value k w=0 := by
    simp [Polynomial.mem_roots (poly_ne_zero hk),Polynomial.IsRoot,poly_eval]
  have sub : Finset.univ.image z ⊆ (poly k).roots.toFinset := by
    intro w inw
    obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp inw
    exact (mem _).2 (zero h)
  have same := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans ((poly k).card_roots'.trans (degree_le k)))
  refine ⟨z,θ,inj,?_,fun h => ⟨pos h,ran h,phase h⟩,gap⟩
  intro w
  rw [←mem,←same]
  simp

private lemma cosine_gap {k : ℕ} (hk : 2≤k) {t s : ℝ} (ht : 0≤t) (hs : s≤Real.pi)
    (sep : 5*Real.pi/(3*k)<s-t) : 4/(k:ℝ)^2<Real.cos t-Real.cos s := by
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have sep' := (div_lt_iff₀ (show 0<3*(k:ℝ) by positivity)).1 sep
  have ts : t<s := by linarith [(show 0<5*Real.pi/(3*k) by positivity)]
  let v := (s-t)/2
  let m := (s+t)/2
  have vp : 0≤v := by dsimp [v]; linarith
  have vπ : v≤Real.pi/2 := by dsimp [v]; linarith
  have sm : Real.sin v≤Real.sin m := by
    by_cases near : m≤Real.pi/2
    · apply Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) near
      dsimp [v,m]; linarith
    · rw [←Real.sin_pi_sub m]
      apply Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      dsimp [v,m]; linarith
  have sv := Real.mul_le_sin vp vπ
  have sv' : 5/(3*(k:ℝ))<Real.sin v := by
    apply lt_of_lt_of_le _ sv
    dsimp [v]
    field_simp
    linarith
  have sinpos : 0<Real.sin v := lt_trans (by positivity) sv'
  have square := sq_lt_sq₀ (show 0≤5/(3*(k:ℝ)) by positivity) sinpos.le |>.2 sv'
  rw [Real.cos_sub_cos,show (t-s)/2= -v by dsimp [v]; ring,Real.sin_neg,
    show (t+s)/2=m by dsimp [m]; ring]
  have target : 4/(k:ℝ)^2<2*(5/(3*(k:ℝ)))^2 := by field_simp; norm_num
  nlinarith [mul_le_mul_of_nonneg_right sm sinpos.le]

private lemma root_data {k : ℕ} (hk : 2≤k) {z : ℂ} (hz : value k z=0) (inner : ‖z‖<1)
    {t : ℝ} (polar : z=(‖z‖:ℂ)*exp ((t:ℂ)*I)) :
    ‖z‖^k*‖2-z‖=1 ∧ ‖2-z‖≤3 ∧ 1/2≤‖z‖ ∧
      ‖2-z‖^2=4-4*‖z‖*Real.cos t+‖z‖^2 := by
  have e : z^k*(2-z)=1 := by
    have m := congrArg (fun a:ℂ => a*(z-1)) hz
    dsimp [value] at m
    linear_combination -m - geom_sum_mul z k
  have nrm : ‖z‖^k*‖2-z‖=1 := by simpa using congrArg norm e
  have bnd : ‖2-z‖≤3 := by calc
    _ ≤ ‖(2:ℂ)‖+‖z‖ := norm_sub_le _ _
    _ ≤ _ := by norm_num; linarith
  have pk : ‖z‖^k≤‖z‖^2 := pow_le_pow_of_le_one (norm_nonneg _) inner.le hk
  have lb : 1/2≤‖z‖ := by
    have mul := mul_le_mul pk bnd (norm_nonneg _) (sq_nonneg _)
    by_contra! lt
    nlinarith [nrm, sq_lt_sq₀ (norm_nonneg z) (by norm_num : (0:ℝ)≤1/2) |>.2 lt]
  have zre : z.re=‖z‖*Real.cos t := by
    calc
      z.re = ((‖z‖:ℂ)*exp ((t:ℂ)*I)).re := congrArg Complex.re polar
      _ = _ := by simp [exp_mul_I,←ofReal_cos,←ofReal_sin]
  refine ⟨nrm,bnd,lb,?_⟩
  have zsq := Complex.sq_norm z
  have wsq := Complex.sq_norm (2-z)
  norm_num [normSq_apply] at zsq wsq
  nlinarith

private lemma radius_lip {k : ℕ} (hk : 2≤k) {a b A B x y : ℝ}
    (apos : 1/2≤a) (ale : a≤1) (bpos : 1/2≤b) (ble : b≤1)
    (An : 0≤A) (Bn : 0≤B) (Au : A≤3) (Bu : B≤3)
    (pa : a^k*A=1) (pb : b^k*B=1)
    (ax : A^2=4-4*a*x+a^2) (by' : B^2=4-4*b*y+b^2)
    (cy : |y|≤1) : |x-y|≤32*k*|a-b| := by
  have kreal : (2:ℝ)≤k := by exact_mod_cast hk
  have a0 : 0≤a := by linarith
  have b0 : 0≤b := by linarith
  have pk : |a^k-b^k| ≤ |a-b| * k := by
    have g := abs_pow_sub_pow_le a b k
    rw [abs_of_nonneg a0,abs_of_nonneg b0] at g
    have powbound : (max a b)^(k-1)≤1 := pow_le_one₀ (le_max_of_le_left a0) (max_le ale ble)
    exact g.trans (by simpa using mul_le_mul_of_nonneg_left powbound (by positivity : 0 ≤ |a-b| * k))
  have AB : A-B = A*B*(b^k-a^k) := by linear_combination B*pa - A*pb
  have ab : |A-B| ≤ 9*(|a-b| * k) := by
    rw [AB,abs_mul,abs_mul,abs_of_nonneg An,abs_of_nonneg Bn,abs_sub_comm (b^k)]
    exact mul_le_mul (by nlinarith [mul_le_mul Au Bu Bn (by norm_num : (0:ℝ)≤3)]) pk (abs_nonneg _) (by norm_num)
  have squares : |A^2-B^2| ≤ 54*(|a-b| * k) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg An Bn)]
    nlinarith [mul_le_mul ab (show A+B≤6 by linarith) (add_nonneg An Bn) (by positivity)]
  have other : |a^2-b^2|≤2*|a-b| := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg a0 b0)]
    nlinarith [mul_le_mul_of_nonneg_left (show a+b≤2 by linarith) (abs_nonneg (a-b))]
  have cosTerm : |4*(a-b)*y|≤4*|a-b| := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
    simpa using mul_le_mul_of_nonneg_left cy (by positivity : 0≤4*|a-b|)
  have id : 4*a*(x-y) = (a^2-b^2)+(B^2-A^2)-4*(a-b)*y := by linear_combination ax - by'
  have tr : |((a^2-b^2)+(B^2-A^2))-4*(a-b)*y| ≤ |(a^2-b^2)+(B^2-A^2)|+|4*(a-b)*y| := by
    rw [sub_eq_add_neg (a^2-b^2+(B^2-A^2)),←abs_neg (4*(a-b)*y)]
    exact abs_add_le _ _
  have bound := tr.trans
    (add_le_add (abs_add_le _ _) cosTerm)
  rw [←id,abs_mul,abs_of_nonneg (by positivity : 0≤4*a),abs_sub_comm (B^2)] at bound
  have lo := mul_le_mul_of_nonneg_right (show 2≤4*a by linarith) (abs_nonneg (x-y))
  have hi := mul_le_mul_of_nonneg_right (show 6+54*(k:ℝ)≤64*k by linarith) (abs_nonneg (a-b))
  linarith only [lo,bound,other,squares,hi]

private lemma upper_angle {z : ℂ} {t : ℝ} (hu : 0≤z.im) (zp : 0<‖z‖)
    (ran : t∈Ico 0 (2*Real.pi)) (form : z=(‖z‖:ℂ)*exp ((t:ℂ)*I)) : t≤Real.pi := by
  have e := congrArg Complex.im form
  simp [exp_mul_I,←ofReal_cos,←ofReal_sin] at e
  by_contra! gt
  have neg : Real.sin (t-2*Real.pi)<0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ran.2])
    (by linarith)
  rw [Real.sin_sub_two_pi] at neg
  nlinarith [mul_neg_of_pos_of_neg zp neg]

private lemma upper_rep (k : ℕ) {z : ℂ} (hz : value k z=0) :
    ∃ w : ℂ, value k w=0 ∧ 0≤w.im ∧ ‖w‖=‖z‖ := by
  by_cases u : 0≤z.im
  · exact ⟨z,hz,u,rfl⟩
  · refine ⟨conj z,?_,by simpa using (le_of_not_ge u),by simp⟩
    simpa [value] using congrArg (conj : ℂ → ℂ) hz

/-- Every pair of different inner root moduli is separated by a cubic, rather
than exponential, function of the degree. Conjugate roots have equal modulus. -/
theorem modulus_gap {k : ℕ} (hk : 2≤k) {z w : ℂ} (vz : value k z=0) (vw : value k w=0)
    (sz : ‖z‖<1) (sw : ‖w‖<1) (distinct : ‖z‖≠‖w‖) :
    1/(8*(k:ℝ)^3) < |‖z‖-‖w‖| := by
  obtain ⟨Z,T,_,cover,info,gap⟩ := label_roots hk
  obtain ⟨z',hz,uz,rz⟩ := upper_rep k vz
  obtain ⟨w',hw,uw,rw'⟩ := upper_rep k vw
  obtain ⟨i,rfl⟩ := (cover z').mp hz
  obtain ⟨j,rfl⟩ := (cover w').mp hw
  have ie : i≠j := by rintro rfl; exact distinct (rz.symm.trans rw')
  have bound (i j : Fin k) (ij : i<j) (ui : 0≤(Z i).im) (uj : 0≤(Z j).im)
      (si : ‖Z i‖<1) (sj : ‖Z j‖<1) : 1/(8*(k:ℝ)^3) < |‖Z i‖-‖Z j‖| := by
    obtain ⟨pi,ti,fi⟩ := info i
    obtain ⟨pj,tj,fj⟩ := info j
    have cg := cosine_gap hk ti.1 (upper_angle uj pj tj fj) (gap i j ij)
    obtain ⟨ap,au,al,ax⟩ := root_data hk ((cover _).2 ⟨i,rfl⟩) si fi
    obtain ⟨bp,bu,bl,by'⟩ := root_data hk ((cover _).2 ⟨j,rfl⟩) sj fj
    have lip := radius_lip hk al si.le bl sj.le (norm_nonneg _) (norm_nonneg _)
      au bu ap bp ax by' (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
    have kpos : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    have comp := cg.trans_le ((le_abs_self _).trans lip)
    field_simp at comp ⊢
    linarith
  rw [←rz,←rw']
  rcases lt_or_gt_of_ne ie with lt|gt
  · exact bound i j lt uz uw (rz ▸ sz) (rw' ▸ sw)
  · rw [abs_sub_comm]
    exact bound j i gt uw uz (rw' ▸ sw) (rz ▸ sz)

end OMA.Multinacci

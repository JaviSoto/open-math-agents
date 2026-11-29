import BacherExactOriginal

/-! Arithmetic for patterns of exact Bacher values in progressions.
The simultaneous prime-values theorem used in the paper is analytic;
the reduction below is stated directly for the original Bernoulli quotient. -/
namespace OMA.BacherAPWords
open Nat Finset OMA.BacherExactOriginal
open private OMA.BacherExactOriginal.raw_value OMA.BacherExactOriginal.local_test
  from BacherExactOriginal

abbrev Closed (L : ℕ) := ∀ p, p.Prime → p ∣ L → p-1 ∣ L
abbrev clip (L d : ℕ) := (d.gcd L).gcd (raw d)

private theorem periodic {x y L : ℕ} (closed : Closed L) (ox : Odd x) (oy : Odd y)
    (cong : x ≡ y [MOD L]) (hx : value x ∣ L) (hy : value y ∣ L) : value x = value y := by
  have eqn := BacherExactRange.clipped_period raw (OMA.BacherExactOriginal.local_test closed)
    ox oy cong
  rw [BacherExactRange.clipped,BacherExactRange.clipped,Nat.gcd_right_comm x,
    Nat.gcd_right_comm y,← OMA.BacherExactOriginal.raw_value,← OMA.BacherExactOriginal.raw_value,
    Nat.gcd_eq_left hx,Nat.gcd_eq_left hy] at eqn
  exact eqn

/-- Once a common L-term word has been read, any later position in two
progressions agrees whenever both values return to the given alphabet.
Only divisibility of its letters by the closed modulus is needed. -/
theorem rigidity {L a b x y : ℕ} (hL : 0<L) (closed : Closed L)
    (oa : Odd a) (eb : Even b) (ox : Odd x) (ey : Even y)
    (first : ∀ i<L, value (a+i*b)=value (x+i*y) ∧ value (a+i*b)∣L)
    (j : ℕ) (aj : value (a+j*b)∣L) (xj : value (x+j*y)∣L) :
    value (a+j*b) = value (x+j*y) := by
  obtain ⟨same,dv⟩ := first _ (Nat.mod_lt j hL)
  have earlier (c s : ℕ) (oc : Odd c) (es : Even s)
      (d1 : value (c+(j%L)*s)∣L) (d2 : value (c+j*s)∣L) :
      value (c+(j%L)*s)=value (c+j*s) :=
    periodic closed (oc.add_even (es.mul_left _)) (oc.add_even (es.mul_left _))
      (((Nat.mod_modEq j L).mul_right s).add_left c) d1 d2
  exact (earlier a b oa eb dv aj).symm.trans (same.trans (earlier x y ox ey (same ▸ dv) xj))

/-- If the smaller modulus retains one extra digit at every prime in its
support, increasing its exponents cannot change a passing clipped value. -/
theorem padding {z L T m : ℕ} (hm : 0 < m) (liftL : L ∣ T)
    (support : ∀ p, p.Prime → p ∣ T → p ∣ L)
    (margin : ∀ p, p.Prime → p ∣ L → p*m ∣ L)
    (pass : z.gcd L = m) : z.gcd T = m := by
  have mz : m ∣ z := pass ▸ Nat.gcd_dvd_left z L
  have ml : m ∣ L := pass ▸ Nat.gcd_dvd_right z L
  obtain ⟨u,hu⟩ := Nat.dvd_gcd mz (ml.trans liftL)
  by_contra different
  have u1 : u ≠ 1 := by rintro rfl; simp_all
  obtain ⟨p,pp,pu⟩ := Nat.exists_prime_and_dvd u1
  have pm : p*m ∣ z.gcd T := by rw [hu,Nat.mul_comm p m]; exact Nat.mul_dvd_mul_left m pu
  have pl := support p pp ((dvd_mul_right p m).trans (pm.trans (Nat.gcd_dvd_right ..)))
  have both := Nat.dvd_gcd (pm.trans (Nat.gcd_dvd_left ..)) (margin p pp pl)
  rw [pass] at both
  have := Nat.le_of_dvd hm both
  have := pp.two_le
  nlinarith

/-- Each progression of actual original values passes the simultaneous
finite residue test at its offset and step reduced modulo L. -/
theorem necessary {k L x y : ℕ} {m : Fin k → ℕ} (ev : 2 ∣ L)
    (closed : Closed L) (ox : Odd x) (ey : Even y) (ml : ∀ i, m i ∣ L)
    (hit : ∀ i : Fin k, value (x+i.val*y) = m i) :
    Odd (x%L) ∧ Even (y%L) ∧ ∀ i : Fin k, clip L (x%L+i.val*(y%L)) = m i := by
  have xm := Nat.mod_modEq x L
  have ym := Nat.mod_modEq y L
  have xpar : (x%L)%2=x%2 := xm.of_dvd ev
  have ypar : (y%L)%2=y%2 := ym.of_dvd ev
  have oa := Nat.odd_iff.mpr (xpar.trans (Nat.odd_iff.mp ox))
  have eb := Nat.even_iff.mpr (ypar.trans (Nat.even_iff.mp ey))
  refine ⟨oa,eb,fun i => ?_⟩
  have pe := BacherExactRange.clipped_period raw (OMA.BacherExactOriginal.local_test closed)
    (oa.add_even (eb.mul_left i.val)) (ox.add_even (ey.mul_left i.val))
    (xm.add (ym.mul_left i.val))
  change clip L _ = clip L _ at pe
  rw [pe,clip,Nat.gcd_right_comm,← OMA.BacherExactOriginal.raw_value,hit,Nat.gcd_eq_left (ml i)]

/-- For a padded progression of residues, every sufficiently large pair
of variables for which the displayed affine forms are prime gives exact
values simultaneously. The forms have different slopes (1,i). -/
theorem transfer {k T a b : ℕ} (hT : 0<T) (closed : Closed T)
    (oa : Odd a) (eb : Even b) :
    let c (i : Fin k) := a+i.val*b
    let t (i : Fin k) := (c i).gcd T
    ∃ B : ℕ, ∀ u v : ℕ, B<u →
      (∀ i : Fin k, (c i / t i + (T / t i)*(u+i.val*v)).Prime) →
      ∀ i : Fin k, value ((a+T*u)+i.val*(b+T*v)) = clip T (c i) := by
  dsimp only
  let c (i : Fin k) := a+i.val*b
  let t (i : Fin k) := (c i).gcd T
  have rays := fun (i : Fin k) => prime_ray (L:=T) (oa.add_even (eb.mul_left i.val)) closed
  choose bound H using rays
  refine ⟨univ.sup bound,?_⟩
  intro u v hu primes i
  have ct : t i ∣ c i := Nat.gcd_dvd_left ..
  have lt' : t i ∣ T := Nat.gcd_dvd_right ..
  have tp : 0 < t i := Nat.gcd_pos_of_pos_right _ hT
  have lp : 0 < T / t i := Nat.div_pos (Nat.le_of_dvd hT lt') tp
  let q := c i / t i + (T / t i)*(u+i.val*v)
  have big : bound i < q := by
    exact ((Finset.le_sup (f:=bound) (mem_univ i)).trans_lt hu).trans_le
      (((Nat.le_add_right u _).trans (Nat.le_mul_of_pos_left (u+i.val*v) lp)).trans
        (Nat.le_add_left _ _))
  have rmod : q ≡ c i / t i [MOD T / t i] := by dsimp [q]; simp
  have eqn : t i*q = (a+T*u)+i.val*(b+T*v) := by
    dsimp only [q]
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_div_cancel' ct,Nat.mul_div_cancel' lt']
    dsimp only [c]; ring
  simpa only [←eqn] using (H i q (primes i) big rmod).2.2

#print axioms padding
#print axioms rigidity
#print axioms necessary
#print axioms transfer
end OMA.BacherAPWords

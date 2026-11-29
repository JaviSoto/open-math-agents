import Mathlib
import KellnerProductDigits
import KellnerFirstObstruction

/-! A local denominator test for Bernoulli polynomials and their derivatives. -/

namespace OMA.KellnerDerivativeCoefficients

open Finset
open private Bernoulli.not_dvd_den_bernoulli_add_indicator Bernoulli.vonStaudtIndicator
  from Mathlib.NumberTheory.Bernoulli
open private KellnerFirstObstruction.digit_le from KellnerFirstObstruction

private abbrev integersAt (p : ℕ) [Fact p.Prime] := (Rat.padicValuation p).integer

private theorem indicator {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    bernoulli (2*k) + (if p-1 ∣ 2*k then 1 else 0)/(p : ℚ) ∈ integersAt p := by
  apply Rat.padicValuation_le_one_iff.mpr
  simpa [Bernoulli.vonStaudtIndicator] using
    (Bernoulli.not_dvd_den_bernoulli_add_indicator (p:=p) (k:=k) hk)

private theorem one_inv_not {p : ℕ} [Fact p.Prime] : (1 : ℚ)/p ∉ integersAt p := by
  have pr : p.Prime := Fact.out
  intro mem
  have nd := Rat.padicValuation_le_one_iff.mp mem
  exact nd (by simp [one_div,Rat.den_inv,pr.ne_zero])

private theorem bernoulli_local {p j : ℕ} [Fact p.Prime] :
    (p : ℚ) * bernoulli j ∈ integersAt p ∧
    (bernoulli j ∉ integersAt p → 0 < j ∧ p-1 ∣ j) := by
  have pr : p.Prime := Fact.out
  have pn : (p:ℚ)≠0 := by exact_mod_cast pr.ne_zero
  have pc : (p:ℚ)∈integersAt p := natCast_mem _ _
  by_cases zj : j=0
  · subst j; simp [pc]
  by_cases oj : j=1
  · subst j
    by_cases eq : p=2
    · subst p; norm_num [bernoulli_one]
    · have localone : bernoulli 1 ∈ integersAt p := by
        apply Rat.padicValuation_le_one_iff.mpr
        norm_num [bernoulli_one]
        intro dvd
        exact eq (Nat.le_antisymm (Nat.le_of_dvd (by decide) dvd) pr.two_le)
      exact ⟨(integersAt p).mul_mem pc localone,fun hn => (hn localone).elim⟩
  rcases Nat.even_or_odd j with ev|od
  · obtain ⟨a,ha⟩ := ev
    have eq : j=2*a := by omega
    clear ha
    subst j
    have cor := indicator (p:=p) (k:=a) (by omega)
    by_cases dvd : p-1 ∣ 2*a
    · simp only [if_pos dvd] at cor
      have alg : (p:ℚ)*bernoulli (2*a) = p*(bernoulli (2*a)+1/p)-1 := by field_simp; ring
      exact ⟨alg ▸ (integersAt p).sub_mem ((integersAt p).mul_mem pc cor) (integersAt p).one_mem,
        fun _ => ⟨by omega,dvd⟩⟩
    · simp only [if_neg dvd,zero_div,add_zero] at cor
      exact ⟨(integersAt p).mul_mem pc cor,fun hn => (hn cor).elim⟩
  · rw [bernoulli_eq_zero_of_odd od (by omega)]
    simp

private theorem not_local_even {p a : ℕ} [Fact p.Prime] (ha : 0 < a) (dvd : p-1 ∣ 2*a) :
    bernoulli (2*a) ∉ integersAt p := by
  intro h
  have cor := indicator (p:=p) ha
  simp only [if_pos dvd] at cor
  exact one_inv_not (p:=p) (by simpa using (integersAt p).sub_mem cor h)

private theorem local_unit {p c : ℕ} [Fact p.Prime] (hc : ¬p∣c) (x : ℚ) :
    (c:ℚ)*x ∈ integersAt p ↔ x ∈ integersAt p := by
  have ne : c≠0 := by rintro rfl; exact hc (dvd_zero _)
  have inv : (c:ℚ)⁻¹ ∈ integersAt p :=
    Rat.padicValuation_le_one_iff.mpr (by simpa [Rat.den_inv,ne] using hc)
  constructor
  · intro h
    have nz : (c:ℚ)≠0 := by exact_mod_cast ne
    simpa [←mul_assoc,nz] using (integersAt p).mul_mem inv h
  · exact (integersAt p).mul_mem (natCast_mem _ _)

private theorem local_witness {j p c : ℕ} [Fact p.Prime] (no : (c:ℚ)*bernoulli j ∉ integersAt p) :
    ¬p∣c ∧ 0<j ∧ p-1∣j := by
  have base := bernoulli_local (p:=p) (j:=j)
  have unit : ¬p∣c := by
    rintro ⟨s,rfl⟩
    apply no
    have alg : ((p*s:ℕ):ℚ)*bernoulli j = s*((p:ℚ)*bernoulli j) := by push_cast; ring
    rw [alg]; exact (integersAt p).mul_mem (natCast_mem _ _) base.1
  exact ⟨unit,base.2 (fun hj => no ((local_unit unit _).mpr hj))⟩

theorem derivative_formula (n k : ℕ) :
    Polynomial.derivative^[k] (Polynomial.bernoulli n) =
      Polynomial.C ((n.descFactorial k):ℚ)*Polynomial.bernoulli (n-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Polynomial.derivative_C_mul,
      Polynomial.derivative_bernoulli,Nat.descFactorial_succ]
    have sub : n-k-1=n-(k+1) := by omega
    simp [sub,Nat.cast_mul,←mul_assoc,mul_comm]

/-- A prime divides the descending factorial exactly when the interval of factors hits it. -/
theorem factorial_test {n k p : ℕ} [Fact p.Prime] (kn : k≤n) :
    p∣n.descFactorial k ↔ ∃ i<k,p∣(n-k+1)+i := by
  rw [Nat.descFactorial_eq_prod_range,(Fact.out : p.Prime).prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨j,mem,dv⟩
    have jl := mem_range.mp mem
    exact ⟨k-1-j,by omega,by simpa only [show n-k+1+(k-1-j)=n-j by omega] using dv⟩
  · rintro ⟨i,lt,dv⟩
    exact ⟨k-1-i,mem_range.mpr (by omega),by simpa only [show n-(k-1-i)=n-k+1+i by omega] using dv⟩

private theorem digits_before {p t : ℕ} (pr : p.Prime) (nd : ¬p∣t) :
    (p.digits (t-1)).sum+1=(p.digits t).sum := by
  have pos : 0<t%p := Nat.pos_of_ne_zero (fun z => nd (Nat.dvd_of_mod_eq_zero z))
  have rlt := Nat.mod_lt t pr.pos
  have eqn := Nat.mod_add_div t p
  have dec : t-1=(t%p-1)+p*(t/p) := by omega
  rw [KellnerProductDigits.step pr.one_lt (t-1),KellnerProductDigits.step pr.one_lt t]
  have md : (t-1)%p=t%p-1 := by rw [dec]; simp [Nat.mod_eq_of_lt (show t%p-1<p by omega)]
  have qt : (t-1)/p=t/p := by rw [dec,Nat.add_mul_div_left _ _ pr.pos,
    Nat.div_eq_of_lt (show t%p-1<p by omega),zero_add]
  rw [md,qt]; omega

private theorem obstruction (n k p j : ℕ) [Fact p.Prime] (hk : 0<k) (kn : k≤n)
    (no : ((Polynomial.derivative^[k] (Polynomial.bernoulli n)).coeff j) ∉ integersAt p) :
    p ≤ (p.digits (n-k+1)).sum ∧ ∀ i<k, ¬p ∣ (n-k+1)+i := by
  have pr : p.Prime := Fact.out
  rw [derivative_formula,Polynomial.coeff_C_mul,Polynomial.coeff_bernoulli] at no
  split_ifs at no with le
  · set m := n-k-j
    have prod : ((n.descFactorial k * (n-k).choose m : ℕ):ℚ)*bernoulli m ∉ integersAt p := by
      rw [show (n-k).choose m = (n-k).choose j from Nat.choose_symm le]
      simpa [m,Nat.cast_mul,mul_comm,mul_left_comm,mul_assoc] using no
    obtain ⟨unit,pos,dv⟩ := local_witness prod
    have fac : ¬p∣n.descFactorial k := fun x => unit (dvd_mul_of_dvd_left x _)
    have ch : ¬p∣(n-k).choose m := fun x => unit (dvd_mul_of_dvd_right x _)
    have protect : ∀ i<k, ¬p∣(n-k+1)+i := by
      intro i hi divides
      exact fac (factorial_test kn |>.2 ⟨i,hi,divides⟩)
    have nt : ¬p∣n-k+1 := by simpa using protect 0 hk
    have prev := digits_before pr nt
    have mass := KellnerProductDigits.monotone (p:=p) _ _ ch
    have good := KellnerProductDigits.pos_sum pr.one_lt pos
    have eqv := KellnerProductDigits.mod_mass (h:=m) pr.one_lt
    have sd : p-1 ∣ (p.digits m).sum :=
      Nat.modEq_zero_iff_dvd.mp (eqv.symm.trans <| Nat.modEq_zero_iff_dvd.mpr dv)
    have := Nat.le_of_dvd good sd
    simp only [Nat.add_sub_cancel] at prev
    exact ⟨by omega,protect⟩
  · simp at no

private theorem bernoulli_selected {p m : ℕ} [Fact p.Prime] (mass : (p.digits m).sum=p-1) :
    bernoulli m ∉ integersAt p := by
  have pr : p.Prime := Fact.out
  have pos : 0 < m := by
    by_contra! z
    have : m=0 := by omega
    have mass' := mass
    simp [this] at mass'
    have := pr.two_le
    omega
  have eqv := KellnerProductDigits.mod_mass (h:=m) pr.one_lt
  rw [mass] at eqv
  have dvd : p-1∣m := Nat.modEq_zero_iff_dvd.mp (eqv.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  rcases Nat.even_or_odd m with ev|od
  · obtain ⟨a,ha⟩ := ev
    have eq : m=2*a := by omega
    rw [eq] at dvd ⊢
    exact not_local_even (by omega) dvd
  · have two : p=2 := by
      rcases pr.eq_two_or_odd with hp|hp
      · exact hp
      · have ed : 2∣p-1 := by omega
        have := ed.trans dvd
        obtain ⟨u,hu⟩ := od
        omega
    subst p
    have rem : m%2=1 := Nat.odd_iff.mp od
    rw [KellnerProductDigits.step (by decide : 1<2) m,rem] at mass
    have zero : m/2=0 := by
      by_contra! g
      have := KellnerProductDigits.pos_sum (by decide : 1<2) (by omega : 0 < m/2)
      omega
    have := Nat.mod_add_div m 2
    have eq : m=1 := by omega
    subst m
    intro h
    have no := Rat.padicValuation_le_one_iff.mp h
    norm_num [bernoulli_one] at no

/-- Exact p-support of the denominators of the rational coefficients of the
k-th derivative of the ordinary Bernoulli polynomial. -/
theorem original (n k p : ℕ) (pr : p.Prime) (hk : 0<k) (kn : k≤n) :
    (∃ j, p∣((Polynomial.derivative^[k] (Polynomial.bernoulli n)).coeff j).den) ↔
    p ≤ (p.digits (n-k+1)).sum ∧ ∀ i<k, ¬p ∣ (n-k+1)+i := by
  let _ : Fact p.Prime := ⟨pr⟩
  constructor
  · rintro ⟨j,dv⟩
    exact obstruction n k p j hk kn (fun h => Rat.padicValuation_le_one_iff.mp h dv)
  · rintro ⟨ds,clear⟩
    have nt : ¬p∣n-k+1 := by simpa using clear 0 hk
    have prev := digits_before pr nt
    simp only [Nat.add_sub_cancel] at prev
    obtain ⟨m,le,mass,unit⟩ := KellnerProductDigits.select_mass (p:=p) (n-k) (p-1) (by omega)
    have fac : ¬p∣n.descFactorial k := by
      intro dv
      obtain ⟨i,hi,di⟩ := (factorial_test kn).mp dv
      exact clear i hi di
    have coeff_unit : ¬p∣n.descFactorial k * (n-k).choose m :=
      (pr.dvd_mul.not).mpr (not_or.mpr ⟨fac,unit⟩)
    have no := fun realmem => bernoulli_selected mass ((local_unit coeff_unit _).mp realmem)
    refine ⟨n-k-m,?_⟩
    by_contra nd
    have mem : ((Polynomial.derivative^[k] (Polynomial.bernoulli n)).coeff (n-k-m)) ∈
        integersAt p := Rat.padicValuation_le_one_iff.mpr nd
    rw [derivative_formula,Polynomial.coeff_C_mul,Polynomial.coeff_bernoulli,
      if_pos (Nat.sub_le _ _),Nat.sub_sub_self le,Nat.choose_symm le] at mem
    exact no (by simpa [Nat.cast_mul,mul_comm,mul_left_comm,mul_assoc] using mem)

private theorem scaled_at (n k p j : ℕ) [Fact p.Prime] :
    (p : ℚ)*((Polynomial.derivative^[k] (Polynomial.bernoulli n)).coeff j) ∈ integersAt p := by
  rw [derivative_formula,Polynomial.coeff_C_mul,Polynomial.coeff_bernoulli]
  split_ifs
  · have b := (bernoulli_local (p:=p) (j:=n-k-j)).1
    have c := (integersAt p).mul_mem (natCast_mem (integersAt p) (n.descFactorial k))
      ((integersAt p).mul_mem (natCast_mem (integersAt p) ((n-k).choose j)) b)
    simpa [mul_comm,mul_left_comm,mul_assoc] using c
  · simp

private theorem in_factors (n k p : ℕ) (pr : p.Prime) (hk : 0<k) (kn : k≤n) :
    p ∈ KellnerFirstObstruction.factors (n-k+1) k ↔
    ∃ j, p∣((Polynomial.derivative^[k] (Polynomial.bernoulli n)).coeff j).den := by
  rw [original n k p pr hk kn]
  constructor
  · intro mem
    obtain ⟨base,dist⟩ := mem_filter.mp mem
    refine ⟨(mem_filter.mp base).2,?_⟩
    intro i hi dv
    have := (KellnerOrderThreshold.next_multiple pr.pos).1 ⟨i,hi,dv⟩
    omega
  · rintro ⟨ds,protect⟩
    have dsle : (p.digits (n-k+1)).sum ≤ n-k+1 := by
      exact KellnerFirstObstruction.digit_le pr.one_lt _
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨ds.trans dsle,pr⟩, ds⟩,?_⟩
    by_contra! fail
    obtain ⟨i,hi,dv⟩ := (KellnerOrderThreshold.next_multiple pr.pos).2 fail
    exact protect i hi dv

/-- Kellner's full denominator formula, expressed by divisibility: a natural
number clears all rational coefficients iff it is a multiple of the squarefree product. -/
theorem clears (n k c : ℕ) (hk : 0<k) (kn : k≤n) :
    (∀ j, ((c:ℚ)*((Polynomial.derivative^[k] (Polynomial.bernoulli n)).coeff j)).den=1) ↔
    (∏ p ∈ KellnerFirstObstruction.factors (n-k+1) k, p) ∣ c := by
  let S := KellnerFirstObstruction.factors (n-k+1) k
  have prime {p : ℕ} (mem : p∈S) : p.Prime :=
    (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp mem).1).1).2
  constructor
  · intro cleared
    by_cases zc : c=0
    · simp [zc]
    have incl : S ⊆ c.primeFactors := by
      intro p mem
      have pr := prime mem
      let _ : Fact p.Prime := ⟨pr⟩
      apply Nat.mem_primeFactors.mpr ⟨pr,?_,zc⟩
      by_contra unit
      obtain ⟨j,dv⟩ := (in_factors n k p pr hk kn).1 mem
      have integral : (c:ℚ)*((Polynomial.derivative^[k] (Polynomial.bernoulli n)).coeff j) ∈
          integersAt p := Rat.padicValuation_le_one_iff.mpr (by rw [cleared]; exact pr.not_dvd_one)
      exact Rat.padicValuation_le_one_iff.mp ((local_unit unit _).mp integral) dv
    exact (Finset.prod_dvd_prod_of_subset _ _ _ incl).trans (Nat.prod_primeFactors_dvd c)
  · intro prod j
    by_contra! ne
    obtain ⟨p,pr,dv⟩ := Nat.ne_one_iff_exists_prime_dvd.mp ne
    let _ : Fact p.Prime := ⟨pr⟩
    set x := ((Polynomial.derivative^[k] (Polynomial.bernoulli n)).coeff j)
    have integral : (c:ℚ)*x ∈ integersAt p := by
      by_cases mem : p∈S
      · obtain ⟨s,hs⟩ := (Finset.dvd_prod_of_mem (fun q : ℕ => q) mem).trans prod
        rw [hs,Nat.cast_mul,mul_comm (p:ℚ) (s:ℚ),mul_assoc]
        exact (integersAt p).mul_mem (natCast_mem _ _) (scaled_at n k p j)
      · apply (integersAt p).mul_mem (natCast_mem _ _)
        exact Rat.padicValuation_le_one_iff.mpr (fun h => mem ((in_factors n k p pr hk kn).2 ⟨j,h⟩))
    exact Rat.padicValuation_le_one_iff.mp integral dv

/-- The precise first nonintegral degree of the original rational polynomials.
At that degree a scalar clears every coefficient exactly when P divides it. -/
theorem first_degree {k P : ℕ} (hk : 0<k) (pr : P.Prime) (kp : k<P)
    (least : ∀ p : ℕ, p.Prime → k<p → P ≤ p) :
    (∀ n < (k+1)*P-1, ∀ j,
      ((Polynomial.derivative^[k] (Polynomial.bernoulli n)).coeff j).den=1) ∧
    (∀ c : ℕ, (∀ j, ((c:ℚ)*((Polynomial.derivative^[k]
      (Polynomial.bernoulli ((k+1)*P-1))).coeff j)).den=1) ↔ P ∣ c) := by
  obtain ⟨below,atFirst⟩ := KellnerFirstObstruction.initial hk pr kp least
  have identity : (P-k)+P*k+k=(k+1)*P := by
    have : P-k+k=P := by omega
    nlinarith
  constructor
  · intro n hn
    by_cases kn : k≤n
    · have empty := below (n-k+1) (by omega)
      have all := (clears n k 1 hk kn).2 (by simp [empty])
      simpa using all
    · intro j
      rw [derivative_formula,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp
  · intro c
    have kn : k≤(k+1)*P-1 := by omega
    rw [clears _ k c hk kn,show (k+1)*P-1-k+1=(P-k)+P*k by omega,atFirst]
    simp

end OMA.KellnerDerivativeCoefficients

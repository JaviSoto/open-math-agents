import FormalConjectures.OEIS.«245212»


/-! Polynomial last-prime height with two exact, sufficiently long powers. -/

section

/- Exact interval certificates for the mixed 7-smooth A245212 family.
An absent upper endpoint represents the limit at an unbounded exponent. -/
namespace OMA.Smooth245212
open Finset

def Y (p : ℕ) : Option ℕ → ℚ
  | none => 0
  | some e => (((p:ℚ)⁻¹^(e+1)-1)/((p:ℚ)⁻¹-1))/(e+1)

def X (p : ℕ) (e : Option ℕ) : ℚ := 1+(1-Y p e)/((p:ℚ)-1)

theorem y_avg {p : ℕ} (hp : 1<p) (e : ℕ) :
    Y p (some e)=(∑ i ∈ range (e+1), (p:ℚ)⁻¹^i)/((e:ℚ)+1) := by
  rw [geom_sum_eq (x := (p:ℚ)⁻¹) (by
    have : (1:ℚ)<p := by exact_mod_cast hp
    exact (inv_lt_one_of_one_lt₀ this).ne)]; rfl

theorem y_nonneg {p : ℕ} (hp : 1<p) (e : Option ℕ) : 0≤Y p e := by
  cases e with
  | none => rfl
  | some e => rw [y_avg hp]; positivity

theorem y_anti {p : ℕ} (hp : 1<p) : Antitone (fun e : ℕ => Y p (some e)) := by
  have pr : (1:ℚ)<p := by exact_mod_cast hp
  have lp := (inv_lt_one_of_one_lt₀ pr).le
  have pos : 0≤(p:ℚ)⁻¹ := by positivity
  apply antitone_nat_of_succ_le
  intro e
  simp only [y_avg hp,Nat.cast_add,Nat.cast_one]
  rw [sum_range_succ _ (e+1),div_le_div_iff₀ (by positivity) (by positivity)]
  have small : (∑ _i ∈ range (e+1), (p:ℚ)⁻¹^(e+1)) ≤ ∑ i∈range (e+1), (p:ℚ)⁻¹^i :=
    sum_le_sum (fun i hi => pow_le_pow_of_le_one pos lp (mem_range.mp hi).le)
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at small
  nlinarith only [small]

theorem y_one {p : ℕ} (hp : 1<p) (e : Option ℕ) : Y p e ≤ 1 := by
  cases e with
  | none => norm_num [Y]
  | some e =>
    have h := y_anti hp (Nat.zero_le e)
    simpa [y_avg hp] using h

theorem x_nonneg {p : ℕ} (hp : 1<p) (e : Option ℕ) : 0≤X p e := by
  have pr : (1:ℚ)<p := by exact_mod_cast hp
  have := sub_nonneg.mpr (y_one hp e)
  unfold X; positivity

structure Band where
  lo : ℕ
  hi : Option ℕ
  deriving DecidableEq

def Band.Contains (b : Band) (e : ℕ) := b.lo≤e ∧ ∀ h, b.hi=some h → e≤h

private theorem mono_range {p e : ℕ} (hp : 1<p) {b : Band} (h : b.Contains e) :
    Y p b.hi ≤ Y p (some e) ∧ Y p (some e) ≤ Y p (some b.lo) ∧
    X p (some b.lo) ≤ X p (some e) ∧ X p (some e) ≤ X p b.hi := by
  have le' : Y p b.hi ≤ Y p (some e) := by
    cases hh : b.hi with
    | none => exact y_nonneg hp _
    | some t => exact y_anti hp (h.2 t hh)
  have ge' := y_anti hp h.1
  have pr : (1:ℚ)<p := by exact_mod_cast hp
  exact ⟨le',ge',by unfold X; gcongr,by unfold X; gcongr⟩

abbrev I := Fin 4
abbrev Box := I → Band
def prime (i : I) : ℕ := ![2,3,5,7] i
theorem prime_lt (i : I) : 1 < prime i := by fin_cases i <;> decide

def score (e : I → ℕ) : ℚ :=
  (∏ i, X (prime i) (some (e i))) + ∏ i, Y (prime i) (some (e i))
def lower (b : Box) : ℚ :=
  (∏ i, X (prime i) (some (b i).lo)) + ∏ i, Y (prime i) (b i).hi
def upper (b : Box) : ℚ :=
  (∏ i, X (prime i) (b i).hi) + ∏ i, Y (prime i) (some (b i).lo)

theorem enclosure {b : Box} {e : I → ℕ} (h : ∀ i,(b i).Contains (e i)) :
    lower b ≤ score e ∧ score e ≤ upper b := by
  have v (i : I) := mono_range (prime_lt i) (h i)
  constructor
  · exact add_le_add
      (prod_le_prod (fun i _ => x_nonneg (prime_lt i) _) (fun i _ => (v i).2.2.1))
      (prod_le_prod (fun i _ => y_nonneg (prime_lt i) _) (fun i _ => (v i).1))
  · exact add_le_add
      (prod_le_prod (fun i _ => x_nonneg (prime_lt i) _) (fun i _ => (v i).2.2.2))
      (prod_le_prod (fun i _ => y_nonneg (prime_lt i) _) (fun i _ => (v i).2.1))

inductive Tree
| leaf
| split (i : I) (cut : ℕ) (left right : Tree)

def left (b : Box) (i : I) (cut : ℕ) : Box := Function.update b i ⟨(b i).lo, some cut⟩
def right (b : Box) (i : I) (cut : ℕ) : Box := Function.update b i ⟨cut+1, (b i).hi⟩
def Tree.check : Tree → Box → Bool
| .leaf,b => decide (2 < lower b ∨ upper b < 2)
| .split i cut l r,b => l.check (left b i cut) && r.check (right b i cut)

theorem Tree.sound (tree : Tree) {b : Box} (cert : tree.check b = true)
    {e : I → ℕ} (h : ∀ i,(b i).Contains (e i)) : score e ≠ 2 := by
  induction tree generalizing b with
  | leaf =>
    obtain pos|neg := of_decide_eq_true cert
    · exact ((enclosure h).1.trans_lt' pos).ne'
    · exact ((enclosure h).2.trans_lt neg).ne
  | split i cut l r il ir =>
    obtain ⟨cl,cr⟩ := Bool.and_eq_true_iff.mp cert
    by_cases ec : e i≤cut
    · apply il cl
      intro j; by_cases ji : j=i
      · subst j; simpa [left,Band.Contains] using And.intro (h i).1 ec
      · simpa [left,ji] using h j
    · apply ir cr
      intro j; by_cases ji : j=i
      · subst j; simpa [right,Band.Contains] using And.intro (by omega : cut+1≤e i) (h i).2
      · simpa [right,ji] using h j

end OMA.Smooth245212

end

section

/- Identification of the interval score with the original weighted sum. -/
namespace OMA.Smooth245212
open Finset ArithmeticFunction Nat
open scoped ArithmeticFunction.sigma Function

def W : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0)) * ArithmeticFunction.zeta
lemma w_mult : W.IsMultiplicative :=
  (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta
lemma w_apply (n : ℕ) : W n = ∑ d∈n.divisors, d*d.divisors.card := by
  rw [W,mul_zeta_apply]
  simp only [pmul_apply,id_apply,sigma_zero_apply]
lemma w_pow {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    W (p^e) = ∑ j ∈ range (e+1), p^j*(j+1) := by
  rw [w_apply,Nat.sum_divisors_prime_pow hp]
  simp [Nat.divisors_prime_pow hp]

private lemma weighted (p : ℚ) (e : ℕ) :
    (p-1)*(∑ j ∈ range (e+1), p^j*((j:ℚ)+1)) =
      ((e:ℚ)+1)*p^(e+1)-∑ j ∈ range (e+1), p^j := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ _ (e+1),sum_range_succ _ (e+1),mul_add,ih,pow_succ p (e+1)]
    push_cast; ring

theorem y_factor {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    Y p (some e)*(((e:ℚ)+1)*(p:ℚ)^e) = (σ 1 (p^e) : ℚ) := by
  have pn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [y_avg hp.one_lt,sigma_one_apply_prime_pow hp]
  push_cast
  calc
    _ = ∑ j ∈ range (e+1), (p:ℚ)⁻¹^j*(p:ℚ)^e := by rw [←sum_mul]; field_simp
    _ = ∑ j ∈ range (e+1), (p:ℚ)^(e-j) := by
      refine sum_congr rfl fun j hj => ?_
      have add : j+(e-j)=e := by have := mem_range.mp hj; omega
      calc
        _ = (p:ℚ)⁻¹^j*((p:ℚ)^j*(p:ℚ)^(e-j)) := by rw [←pow_add,add]
        _ = _ := by rw [inv_pow,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ pn),one_mul]
    _ = _ := by simpa using sum_range_reflect (fun j => (p:ℚ)^j) (e+1)

theorem x_factor {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    X p (some e)*(((e:ℚ)+1)*(p:ℚ)^e) = (W (p^e) : ℚ) := by
  have y := y_factor hp e
  rw [sigma_one_apply_prime_pow hp] at y
  push_cast at y
  rw [w_pow hp]; push_cast
  have pp : (1:ℚ)<p := by exact_mod_cast hp.one_lt
  have h := weighted (p:ℚ) e
  rw [pow_succ] at h
  dsimp [X]
  field_simp [sub_ne_zero.mpr pp.ne']
  linear_combination -h - y

theorem prime_prime (i : I) : Nat.Prime (prime i) := by fin_cases i <;> decide
theorem different : Function.Injective prime := by decide
def number (e : I → ℕ) := ∏ i, prime i^(e i)

section General
variable {ι : Type*} [Fintype ι] (p : ι → ℕ)
def total (e : ι → ℕ) : ℕ := ∏ i, p i^(e i)
private def tax (e : ι → ℕ) : ℚ := ∏ i, (((e i:ℕ):ℚ)+1)*(p i:ℚ)^(e i)
def normalized (e : ι → ℕ) : ℚ :=
  (∏ i, X (p i) (some (e i))) + ∏ i, Y (p i) (some (e i))

theorem normalized_of_eq (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (e : ι → ℕ) (heq : OeisA245212.a (total p e)=(σ 1 (total p e) : ℤ)) :
    normalized p e=2 := by
  classical
  let z (i : ι) := p i ^ (e i)
  have cop : (↑(univ : Finset ι) : Set ι).Pairwise (Coprime on z) := by
    intro i _ j _ h
    exact (((Nat.coprime_primes (hp i) (hp j)).mpr
      (fun eq => h (hinj eq))).pow_left _).pow_right _
  have nz (i : ι) : z i ≠ 0 := pow_ne_zero _ (hp i).ne_zero
  have nn : total p e ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => nz i)
  have tot : W (total p e) = total p e*(total p e).divisors.card +
      ∑ d ∈ (total p e).properDivisors,d*d.divisors.card := by
    calc
      _ = ∑ d ∈ insert (total p e) (total p e).properDivisors, d*d.divisors.card := by
        rw [Nat.insert_self_properDivisors nn,w_apply]
      _ = _ := sum_insert Nat.self_notMem_properDivisors
  have balanced : (W (total p e) : ℚ)+(σ 1 (total p e) : ℚ) =
      2*(total p e:ℚ)*(σ 0 (total p e) : ℚ) := by
    unfold OeisA245212.a at heq
    have ti : (W (total p e):ℤ) = (total p e:ℤ)*(total p e).divisors.card+
        ∑ d∈(total p e).properDivisors,(d:ℤ)*d.divisors.card := by exact_mod_cast tot
    rw [sigma_zero_apply]
    exact_mod_cast (by linarith : (W (total p e):ℤ)+(σ 1 (total p e):ℤ) =
      2*(total p e:ℤ)*(total p e).divisors.card)
  have wp := IsMultiplicative.map_prod z w_mult univ cop
  have sp := IsMultiplicative.map_prod z (isMultiplicative_sigma (k:=1)) univ cop
  have tp := IsMultiplicative.map_prod z (isMultiplicative_sigma (k:=0)) univ cop
  change W (total p e)=_ at wp
  change σ 1 (total p e)=_ at sp
  change σ 0 (total p e)=_ at tp
  simp only [z,sigma_zero_apply_prime_pow (hp _)] at tp
  have factors : tax p e = (total p e:ℚ)*(σ 0 (total p e):ℚ) := by
    rw [tax,prod_mul_distrib,tp,total]
    push_cast; ring
  have taxpos : 0<tax p e := by
    unfold tax
    exact prod_pos fun i _ => mul_pos (by positivity) (pow_pos (by exact_mod_cast (hp i).pos) _)
  apply mul_right_cancel₀ taxpos.ne'
  unfold normalized
  rw [add_mul,show (∏ i, X (p i) (some (e i)))*tax p e = (W (total p e):ℚ) by
    rw [tax,←prod_mul_distrib,wp]; push_cast
    exact prod_congr rfl fun i _ => x_factor (hp i) (e i),
    show (∏ i, Y (p i) (some (e i)))*tax p e = (σ 1 (total p e):ℚ) by
      rw [tax,←prod_mul_distrib,sp]; push_cast
      exact prod_congr rfl fun i _ => y_factor (hp i) (e i),factors]
  linarith only [balanced]

end General

theorem score_of_eq (e : I → ℕ)
    (heq : OeisA245212.a (number e)=(σ 1 (number e) : ℤ)) : score e=2 :=
  normalized_of_eq prime prime_prime different e heq

end OMA.Smooth245212

end

section

/- A uniform abundancy obstruction and the exclusion of constant
prime-exponent families in the A245212 divisor equality. -/
namespace OMA.Abundance245212
open OMA.Smooth245212 Finset ArithmeticFunction Nat
open scoped ArithmeticFunction.sigma

private theorem twice_weighted {p : ℕ} (hp : 1≤p) (e : ℕ) :
    (e+1)*(p^e+∑ i∈range (e+1),p^i) ≤
      2*(∑ i∈range (e+1),p^i*(i+1)) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have bound : (∑ i∈range (e+1), p^i) ≤ (e+1)*p^e := by
      calc
        _ ≤ ∑ _i∈range (e+1),p^e := sum_le_sum (fun i hi =>
          Nat.pow_le_pow_right hp (by have := mem_range.mp hi; omega))
        _ = _ := by simp
    rw [sum_range_succ _ (e+1),sum_range_succ _ (e+1)]
    linarith only [ih,bound]

theorem square_bound (n : ℕ) : (σ 0 n)^2*n*(σ 1 n) ≤ (W n)^2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp =>
    rw [sigma_zero_apply_prime_pow hp,sigma_one_apply_prime_pow hp,w_pow hp]
    have h := twice_weighted hp.pos e
    have hs := Nat.pow_le_pow_left h 2
    have am (u v : ℕ) : 4*u*v ≤ (u+v)^2 := by
      zify; nlinarith only [sq_nonneg ((u:ℤ)-v)]
    have haux := Nat.mul_le_mul_left ((e+1)^2) (am (p^e) (∑ i∈range (e+1),p^i))
    linarith only [haux,hs]
  | coprime a b _ _ cop ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime cop,
      isMultiplicative_sigma.map_mul_of_coprime cop,w_mult.map_mul_of_coprime cop]
    simpa only [mul_pow,mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul ia ib

theorem balance {n : ℕ} (hn : n≠0)
    (eq : OeisA245212.a n=(σ 1 n:ℤ)) : W n+σ 1 n=2*n*(σ 0 n) := by
  have total : W n = n*n.divisors.card+∑ d∈n.properDivisors,d*d.divisors.card := by
    calc
      _ = ∑ d∈insert n n.properDivisors,d*d.divisors.card := by
        rw [Nat.insert_self_properDivisors hn,w_apply]
      _ = _ := sum_insert Nat.self_notMem_properDivisors
  unfold OeisA245212.a at eq
  zify at total ⊢
  simp only [sigma_zero_apply]
  linarith

theorem sigma_lt {n : ℕ} (hn : n≠0)
    (eq : OeisA245212.a n=(σ 1 n:ℤ)) : σ 1 n<4*n := by
  have tpos : 0<σ 0 n := by
    rw [sigma_zero_apply,card_pos]; exact ⟨n,Nat.mem_divisors_self _ hn⟩
  have spos : 0<σ 1 n := by
    rw [sigma_one_apply]; exact sum_pos' (fun _ _ => by omega)
      ⟨n,Nat.mem_divisors_self _ hn,by omega⟩
  have bal := balance hn eq
  have ww : W n < 2*n*(σ 0 n) := by omega
  have strict := (square_bound n).trans_lt (Nat.pow_lt_pow_left ww (by decide : 2≠0))
  by_contra! ge
  have bad := Nat.mul_le_mul_left ((σ 0 n)^2*n) ge
  linarith only [bad,strict]

private theorem tau_gt_one {n : ℕ} (h : 1<n) : 1<σ 0 n := by
  rw [sigma_zero_apply]
  have hs : ({1,n}:Finset ℕ) ⊆ n.divisors := by
    intro d hd; simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact one_mem_divisors.mpr (by omega)
    · exact mem_divisors_self _ (by omega)
  have := card_le_card hs
  have hc : 2≤n.divisors.card := by simpa [h.ne] using this
  omega

private theorem sigma_lt_twice_of_prime_tau (n : ℕ) :
    Nat.Prime (σ 0 n) → σ 1 n < 2*n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp =>
    intro ht; clear ht; rw [sigma_one_apply_prime_pow hp]
    induction e with
    | zero => simp
    | succ e ih =>
      rw [sum_range_succ _ (e+1),pow_succ]
      have hh := Nat.mul_le_mul_left (p^e) hp.two_le
      omega
  | coprime a b ha hb cop _ _ =>
    rw [isMultiplicative_sigma.map_mul_of_coprime cop]
    intro h
    rcases Nat.prime_mul_iff.mp h with ⟨_,h⟩|⟨_,h⟩
    · have := tau_gt_one hb; omega
    · have := tau_gt_one ha; omega

theorem no_resonance {m p : ℕ} (hm : m≠0) (hp : Nat.Prime p) (cop : ¬p∣m)
    (eq : OeisA245212.a m=(σ 1 m:ℤ)) (resonant : p*(σ 1 m)=2*m*(σ 0 m)) :
    p=2 ∧ m=1 := by
  by_cases p2 : p=2
  · subst p; refine ⟨rfl,?_⟩
    by_contra! more
    have s : σ 1 m < (σ 0 m)*m := by
      rw [sigma_one_apply,sigma_zero_apply]
      calc
        _ < ∑ _i∈m.divisors,m := sum_lt_sum
          (fun i hi => le_of_dvd (by omega) (dvd_of_mem_divisors hi))
          ⟨1,one_mem_divisors.mpr hm,by omega⟩
        _ = _ := by simp
    linarith only [s,resonant]
  · have p2nd : ¬p∣2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have hdiv : p ∣ 2*m*(σ 0 m) := resonant ▸ dvd_mul_right _ _
    obtain ⟨k,hk⟩ := (hp.dvd_mul.mp hdiv).resolve_left
      (fun f => (hp.dvd_mul.mp f).elim p2nd cop)
    have can : p*(σ 1 m) = p*(2*m*k) := by rw [resonant,hk]; ring
    have sm := Nat.eq_of_mul_eq_mul_left hp.pos can
    have low := sigma_lt hm eq
    have tpos : 0<σ 0 m := by
      rw [sigma_zero_apply,Finset.card_pos]; exact ⟨m,mem_divisors_self _ hm⟩
    have k0 : 0<k := by by_contra! hz; simp [show k=0 by omega] at hk; omega
    have k1 : k=1 := by
      by_contra! h; have large := Nat.mul_le_mul_left (2*m) (show 2≤k by omega)
      linarith only [low,sm,large]
    rw [k1,mul_one] at hk sm
    have hlt := sigma_lt_twice_of_prime_tau m (hk ▸ hp)
    omega

theorem eq_of_balance {n : ℕ} (hn : n≠0) (bal : W n+σ 1 n=2*n*(σ 0 n)) :
    OeisA245212.a n=(σ 1 n:ℤ) := by
  have total : W n = n*n.divisors.card+∑ d∈n.properDivisors,d*d.divisors.card := by
    calc
      _ = ∑ d∈insert n n.properDivisors,d*d.divisors.card := by
        rw [Nat.insert_self_properDivisors hn,w_apply]
      _ = _ := sum_insert Nat.self_notMem_properDivisors
  rw [sigma_zero_apply] at bal
  unfold OeisA245212.a
  zify at total bal
  linarith

theorem affine_of_eq {p m e : ℕ} (hm : m≠0) (hp : Nat.Prime p) (cop : ¬p∣m)
    (eq : OeisA245212.a (m*p^e)=(σ 1 (m*p^e):ℤ)) :
    (W m:ℚ)*X p (some e)+(σ 1 m:ℚ)*Y p (some e)=2*m*(σ 0 m:ℚ) := by
  have cb := ((hp.coprime_iff_not_dvd.mpr cop).pow_left e).symm
  have bal := balance (mul_ne_zero hm (pow_ne_zero _ hp.ne_zero)) eq
  rw [w_mult.map_mul_of_coprime cb,isMultiplicative_sigma.map_mul_of_coprime cb,
    isMultiplicative_sigma.map_mul_of_coprime cb,sigma_zero_apply_prime_pow hp] at bal
  have cast : (W m:ℚ)*(W (p^e):ℚ)+(σ 1 m:ℚ)*(σ 1 (p^e):ℚ)=
      2*(m*(p:ℚ)^e)*((σ 0 m:ℚ)*((e:ℚ)+1)) := by exact_mod_cast bal
  have z : ((e:ℚ)+1)*(p:ℚ)^e ≠ 0 := mul_ne_zero (by positivity)
    (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  apply mul_right_cancel₀ z
  rw [add_mul,mul_assoc,mul_assoc (σ 1 m:ℚ),x_factor hp e,y_factor hp e]
  linarith only [cast]

theorem y_strict {p : ℕ} (hp : 1<p) : StrictAnti (fun e : ℕ => Y p (some e)) := by
  have pp : (1:ℚ)<p := by exact_mod_cast hp
  have pos : 0<(p:ℚ)⁻¹ := by positivity
  have lt := inv_lt_one_of_one_lt₀ pp
  apply strictAnti_nat_of_succ_lt
  intro e
  simp only [y_avg hp,Nat.cast_add,Nat.cast_one]
  rw [sum_range_succ _ (e+1),div_lt_div_iff₀ (by positivity) (by positivity)]
  have small : (∑ _i ∈ range (e+1), (p:ℚ)⁻¹^(e+1)) < ∑ i∈range (e+1), (p:ℚ)⁻¹^i :=
    sum_lt_sum_of_nonempty (by simp) (fun _ hi =>
      pow_right_strictAnti₀ pos lt (mem_range.mp hi))
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at small
  linarith only [small]

theorem unique_exponent {p m e f : ℕ} (hm : m≠0) (hp : Nat.Prime p) (cop : ¬p∣m)
    (he : OeisA245212.a (m*p^e)=(σ 1 (m*p^e):ℤ))
    (hf : OeisA245212.a (m*p^f)=(σ 1 (m*p^f):ℤ)) :
    e=f ∨ p=2 ∧ m=1 := by
  by_cases ef : e=f
  · exact Or.inl ef
  refine Or.inr ?_
  have ee := affine_of_eq hm hp cop he
  have ff := affine_of_eq hm hp cop hf
  have ne := (y_strict hp.one_lt).injective.ne ef
  have pp : (p:ℚ) ≠ 1 := by exact_mod_cast hp.ne_one
  unfold X at ee ff
  field_simp [sub_ne_zero.mpr pp] at ee ff
  have coeff : ((σ 1 m:ℚ)*((p:ℚ)-1)-(W m:ℚ)) *
      (Y p (some e)-Y p (some f))=0 := by linear_combination ee-ff
  have w := (mul_eq_zero.mp coeff).resolve_right (sub_ne_zero.mpr ne)
  have res : (p:ℚ)*(σ 1 m:ℚ)=2*m*(σ 0 m:ℚ) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr pp)
    linear_combination ee+w*((p:ℚ)-Y p (some e))
  apply no_resonance hm hp cop _ (by exact_mod_cast res)
  apply eq_of_balance hm
  exact_mod_cast (show (W m:ℚ)+(σ 1 m:ℚ)=2*m*(σ 0 m:ℚ) by linarith only [w,res])

end OMA.Abundance245212

end

section

/- Rational approximations to the two local divisor moments.  Their errors
are exactly opposite in sign, in the ratio one to p-1. -/
namespace OMA.Height245212
open OMA.Smooth245212 Finset

def den (p e : ℕ) : ℕ := (e+1)*(p-1)^2
def err (p e : ℕ) : ℚ := 1 / ((den p e : ℚ)*(p:ℚ)^e)
def yr (p e : ℕ) : ℚ := p / (((p:ℚ)-1)*(e+1))
def xr (p e : ℕ) : ℚ := 1+(1-yr p e)/((p:ℚ)-1)

theorem den_pos {p : ℕ} (hp : 1<p) (e : ℕ) : 0<den p e := by
  unfold den; exact Nat.mul_pos (by omega) (pow_pos (by omega) _)

theorem err_pos {p : ℕ} (hp : 1<p) (e : ℕ) : 0<err p e := by
  have hd : (0:ℚ)<den p e := by exact_mod_cast den_pos hp e
  have pp : (0:ℚ)<p := by exact_mod_cast (by omega : 0<p)
  unfold err; positivity

theorem localY {p : ℕ} (hp : 1<p) (e : ℕ) :
    Y p (some e)=yr p e-((p:ℚ)-1)*err p e := by
  have pp : (1:ℚ)<p := by exact_mod_cast hp
  have p0 : (p:ℚ)≠0 := by linarith
  have p1 : (p:ℚ)-1≠0 := by linarith
  have inv1 : (p:ℚ)⁻¹-1≠0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ pp).ne
  have flip : (1:ℚ)-p≠0 := by linarith
  simp only [Y,yr,err,den,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_pow,Nat.cast_sub (by omega : 1≤p),inv_pow,pow_succ (p:ℚ) e]
  field_simp
  ring_nf

theorem localX {p : ℕ} (hp : 1<p) (e : ℕ) :
    X p (some e)=xr p e+err p e := by
  have pp : (1:ℚ)<p := by exact_mod_cast hp
  rw [X,localY hp,xr]
  field_simp [sub_ne_zero.mpr pp.ne']; ring

theorem y_range {p e : ℕ} (hp : 1<p) (he : 0<e) :
    0≤ yr p e ∧ yr p e≤1 ∧ yr p e*((e:ℚ)+1)≤2 := by
  have pp : (2:ℚ)≤p := by exact_mod_cast (by omega : 2≤p)
  have ee : (1:ℚ)≤e := by exact_mod_cast he
  have pos : 0<((p:ℚ)-1)*((e:ℚ)+1) := mul_pos (by linarith) (by positivity)
  unfold yr
  refine ⟨div_nonneg (by positivity) pos.le,(div_le_iff₀ pos).mpr ?_,?_⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ee) (show 0≤(p:ℚ)-1 by linarith),pp]
  · rw [div_mul_eq_mul_div,div_le_iff₀ pos]
    nlinarith only [mul_nonneg (sub_nonneg.mpr pp) (show 0≤(e:ℚ)+1 by positivity)]

theorem x_range {p e : ℕ} (hp : 1<p) (he : 0<e) :
    1≤xr p e ∧ X p (some e)≤2 := by
  have pp : (2:ℚ)≤p := by exact_mod_cast (by omega : 2≤p)
  have dp : 0<(p:ℚ)-1 := by linarith
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (y_range hp he).2.1) dp.le)
  · have bd : (1-Y p (some e))/((p:ℚ)-1)≤1 :=
      (div_le_iff₀ dp).mpr (by linarith only [pp,y_nonneg hp (some e)])
    unfold X; linarith

theorem rounded_integers {p : ℕ} (hp : 1<p) (e : ℕ) :
    ∃ u v : ℤ, (u:ℚ)=xr p e*den p e ∧ (v:ℚ)=yr p e*den p e := by
  have pp : (1:ℚ)<p := by exact_mod_cast hp
  refine ⟨(p:ℤ)*(((p:ℤ)-1)*((e:ℤ)+1)-1),(p:ℤ)*((p:ℤ)-1),?_,?_⟩
  all_goals
    simp only [xr,yr,den]; push_cast [Nat.cast_sub (by omega : 1≤p)]
    field_simp [sub_ne_zero.mpr pp.ne'] <;> ring

end OMA.Height245212

end

section

/- A positive integral gap below a rectangular bilinear form cannot be
arbitrarily small relative to the product of its two variables. Neither
variable nor the coefficient of their product enters the gap multiplier. -/
namespace OMA.PositiveBilinearGap245212

def cost (I J K : ℕ) := (4*(I+J+K+1)+1)^3

private theorem short {C Z P G I J K N : ℕ} (gp : 0<G)
    (eqn : C*Z*P=G+I*Z+J*P+K) (zle : Z≤N) (ile : I≤N) (kle : K+1≤N) :
    Z*P≤(N+1)^3*G := by
  have pos : J<C*Z:=by
    by_contra! no
    have :=Nat.mul_le_mul_right P no
    omega
  have mul := Nat.mul_le_mul_right P (Nat.succ_le_of_lt pos)
  have small : P≤G+(I*Z+K):=by nlinarith only [mul,eqn]
  have kg := Nat.mul_le_mul_left (I*Z+K) (show 1≤G from gp)
  have cut : P≤(I*Z+K+1)*G:=by nlinarith only [small,kg]
  have lim : I*Z+K+1≤(N+1)^2:=by
    have :=Nat.mul_le_mul ile zle
    nlinarith only [this,kle,Nat.zero_le N]
  calc
    _ ≤ (N+1)*((N+1)^2*G) := Nat.mul_le_mul (by omega) (cut.trans (Nat.mul_le_mul_right G lim))
    _ = _ := by ring

theorem gap {C Z P G I J K : ℕ} (gp : 0<G) (eqn : C*Z*P=G+I*Z+J*P+K) :
    Z*P≤cost I J K*G := by
  let h:=I+J+K+1
  have hi : I≤h:=by dsimp [h];omega
  have hj : J≤h:=by dsimp [h];omega
  have hk : K+1≤h:=by dsimp [h];omega
  change Z*P≤(4*h+1)^3*G
  by_cases sz : Z≤4*h
  · exact short gp eqn sz (by omega) (by omega)
  by_cases sp : P≤4*h
  · have e : C*P*Z=G+J*P+I*Z+K:=by nlinarith only [eqn]
    simpa only [Nat.mul_comm P Z] using short gp e sp (by omega) (by omega)
  have iz:=Nat.mul_le_mul_left Z (show 4*I≤P by omega)
  have jp:=Nat.mul_le_mul_left P (show 4*J≤Z by omega)
  have zp : 0<Z:=by omega
  have pk:=Nat.le_mul_of_pos_left P zp
  have kp : 4*K≤Z*P:=by omega
  have cp : 0<C:=by by_contra! zero;rw [Nat.eq_zero_of_le_zero zero] at eqn;simp at eqn;omega
  have large:=Nat.mul_le_mul_right (Z*P) (show 1≤C from cp)
  have four : Z*P≤4*G:=by nlinarith only [eqn,iz,jp,kp,large]
  have top : 4≤(4*h+1)^3:=by
    have nh : 1≤h:=by omega
    exact (by decide : 4≤5^3).trans (Nat.pow_le_pow_left (by omega) _)
  exact four.trans (Nat.mul_le_mul_right G top)

#print axioms gap
end OMA.PositiveBilinearGap245212

end

section

/- A positive gap below the last-prime limiting moment. The first two
prime powers remain exact throughout. -/
namespace OMA.LastPrimeMoment245212
open OMA.Smooth245212 OMA.Height245212
open scoped ArithmeticFunction.sigma

def lastGap (A S H p q a b c : ℕ) : ℚ :=
  H-(A:ℚ)*X p (some a)*X q (some b)-(S:ℚ)*Y p (some a)*Y q (some b)/((c:ℚ)+1)

theorem terminal {r c : ℕ} (hp : 1<r) (hc : 0<c) :
    0<X r (some c)-1 ∧ (X r (some c)-1)*((r:ℚ)-1)≤1 ∧
    0≤Y r (some c)-1/((c:ℚ)+1) ∧ (Y r (some c)-1/((c:ℚ)+1))*((r:ℚ)-1)≤1 := by
  have rr : (1:ℚ)<r := by exact_mod_cast hp
  have pp:=sub_pos.mpr rr
  have oo : Y r (some c)<1:=by simpa [y_avg hp] using OMA.Abundance245212.y_strict hp hc
  have lo : 1/((c:ℚ)+1)≤Y r (some c) := by
    rw [y_avg hp];apply div_le_div_of_nonneg_right _ (by positivity)
    simpa using (Finset.single_le_sum (f:=fun i : ℕ=>(r:ℚ)⁻¹^i) (fun i _=>by positivity)
      (show 0∈Finset.range (c+1) by simp))
  have hi : Y r (some c)≤yr r c := by rw [localY hp];linarith only [mul_nonneg pp.le (err_pos hp c).le]
  have xform : X r (some c)-1=(1-Y r (some c))/((r:ℚ)-1) := by unfold X;ring
  have yf : (yr r c-1/((c:ℚ)+1))*((r:ℚ)-1)=1/((c:ℚ)+1) := by
    unfold yr;field_simp [pp.ne'];ring
  rw [xform,div_mul_cancel₀ _ pp.ne']
  refine ⟨div_pos (sub_pos.mpr oo) pp,by linarith only [y_nonneg hp (some c)],sub_nonneg.mpr lo,?_⟩
  calc _ ≤ (yr r c-1/((c:ℚ)+1))*((r:ℚ)-1) := mul_le_mul_of_nonneg_right (sub_le_sub_right hi _) pp.le
       _ = _ := yf
       _ ≤ 1 := (div_le_one (by positivity)).mpr (by simp)

theorem interval {p q r a b c A S H : ℕ} (pp : 1<p) (qp : 1<q) (rp : 1<r)
    (ap : 0<a) (bp : 0<b) (cp : 0<c) (wp : 0<A)
    (hit : (A:ℚ)*(X p (some a)*X q (some b)*X r (some c))+
      (S:ℚ)*(Y p (some a)*Y q (some b)*Y r (some c))=H) :
    0<lastGap A S H p q a b c ∧ lastGap A S H p q a b c*((r:ℚ)-1)≤4*A+S := by
  obtain ⟨xp,xu,yl,yu⟩:=terminal rp cp
  have pX : 0<X p (some a) := by rw [localX pp];linarith only [(x_range pp ap).1,(err_pos pp a).le]
  have qX : 0<X q (some b) := by rw [localX qp];linarith only [(x_range qp bp).1,(err_pos qp b).le]
  have xx:=mul_pos pX qX
  have yy:=mul_nonneg (y_nonneg pp (some a)) (y_nonneg qp (some b))
  have xm : X p (some a)*X q (some b)≤4 := by
    calc _ ≤ (2:ℚ)*2 := mul_le_mul (x_range pp ap).2 (x_range qp bp).2 qX.le (by norm_num)
         _ = _ := by norm_num
  have ym : Y p (some a)*Y q (some b)≤1 := by
    simpa using mul_le_mul (y_one pp (some a)) (y_one qp (some b)) (y_nonneg qp _) (show (0:ℚ)≤1 by norm_num)
  have form : lastGap A S H p q a b c=(A:ℚ)*(X p (some a)*X q (some b))*(X r (some c)-1)+
      (S:ℚ)*(Y p (some a)*Y q (some b))*(Y r (some c)-1/((c:ℚ)+1)) := by unfold lastGap;rw [←hit];ring
  have Ap : (0:ℚ)<A:=by exact_mod_cast wp
  rw [form]
  constructor
  · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos Ap xx) xp) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) yy) yl)
  · nlinarith only [mul_le_mul_of_nonneg_left xu (mul_nonneg Ap.le xx.le),
      mul_le_mul_of_nonneg_left yu (mul_nonneg (Nat.cast_nonneg S : (0:ℚ)≤S) yy),
      mul_le_mul_of_nonneg_left xm Ap.le,mul_le_mul_of_nonneg_left ym (Nat.cast_nonneg S : (0:ℚ)≤S)]

end OMA.LastPrimeMoment245212

end

section

/- The moving last prime has polynomial height when both coefficients
of the singly rounded prime-power terms are nonnegative. -/
namespace OMA.LastPrimeMoment245212
open OMA.Smooth245212 OMA.Height245212 OMA.PositiveBilinearGap245212

def f (p a : ℕ) := p*((p-1)*(a+1)-1)
def scale (p q a b c : ℕ) := (p-1)^2*(q-1)^2*(a+1)*(b+1)*(c+1)
def coefI (A S p q a c : ℕ) := A*(c+1)*f p a-S*(p-1)*(q-1)*p
def coefK (A S p q c : ℕ) := A*(c+1)+S*(p-1)*(q-1)

private theorem forms {p a : ℕ} (hp : 1<p) :
    X p (some a)*(((p:ℚ)-1)^2*((a:ℚ)+1)*(p:ℚ)^a)=(f p a:ℚ)*(p:ℚ)^a+1 ∧
    Y p (some a)*(((p:ℚ)-1)*((a:ℚ)+1)*(p:ℚ)^a)=(p:ℚ)*(p:ℚ)^a-1 := by
  have rr : (1:ℚ)<p:=by exact_mod_cast hp
  have pos : 0<(p-1)*(a+1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
  rw [localX hp,localY hp]
  unfold xr yr err den f
  push_cast [Nat.cast_sub pos,Nat.cast_sub hp.le]
  constructor
  all_goals field_simp [sub_ne_zero.mpr rr.ne'] <;> ring

private theorem polynomial {p q a b c A S H : ℕ} (pp : 1<p) (qp : 1<q)
    (i0 : S*(p-1)*(q-1)*p≤A*(c+1)*f p a)
    (j0 : S*(q-1)*(p-1)*q≤A*(c+1)*f q b) :
    ∃ C : ℤ, lastGap A S H p q a b c*(scale p q a b c:ℚ)*(p:ℚ)^a*(q:ℚ)^b =
      (C:ℚ)*(p:ℚ)^a*(q:ℚ)^b-(coefI A S p q a c:ℚ)*(p:ℚ)^a-
      (coefI A S q p b c:ℚ)*(q:ℚ)^b-(coefK A S p q c:ℚ) := by
  refine ⟨(H:ℤ)*(scale p q a b c:ℕ)-(A:ℤ)*(c+1)*(f p a)*(f q b)-(S:ℤ)*(p-1)*(q-1)*p*q,?_⟩
  obtain ⟨xp,yp⟩:=forms (a:=a) pp
  obtain ⟨xq,yq⟩:=forms (a:=b) qp
  have xx := congrArg₂ (· * ·) xp xq
  have yy := congrArg₂ (· * ·) yp yq
  unfold lastGap coefI coefK scale
  push_cast [Nat.cast_sub i0,Nat.cast_sub j0,Nat.cast_sub pp.le,Nat.cast_sub qp.le]
  have nt : (0:ℚ)<(c:ℚ)+1 := by positivity
  have clear {u v w l : ℚ} {t : ℚ} (t0 : t≠0) :
      (u-v-w/t)*(l*t)=u*l*t-v*l*t-w*l := by field_simp
  rw [clear nt.ne']
  linear_combination -((A:ℚ)*((c:ℚ)+1))*xx - (S:ℚ)*((p:ℚ)-1)*((q:ℚ)-1)*yy

private theorem integral_gap {C : ℤ} {P Q I J K : ℕ}
    (pos : 0<C*(P:ℤ)*Q-I*P-J*Q-K) :
    (P:ℚ)*Q≤(cost I J K:ℚ)*((C:ℚ)*P*Q-I*P-J*Q-K) := by
  have nh : 0≤C := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg P : (0:ℤ)≤P)) (Nat.cast_nonneg Q : (0:ℤ)≤Q)
    have a : (0:ℤ)≤I*P := by positivity
    have b : (0:ℤ)≤J*Q := by positivity
    omega
  lift C to ℕ using nh
  have bounds : I*P+J*Q+K<C*P*Q := by exact_mod_cast (by linarith only [pos] : (I:ℤ)*P+J*Q+K<(C:ℤ)*P*Q)
  let G:=C*P*Q-(I*P+J*Q+K)
  have eq : C*P*Q=G+I*P+J*Q+K := by dsimp [G];omega
  have gpos : 0<G:=by dsimp [G];omega
  have h:=gap gpos eq
  have gr : (G:ℚ)=(C:ℚ)*P*Q-I*P-J*Q-K:=by dsimp [G];push_cast [Nat.cast_sub bounds.le];ring
  have : (P:ℚ)*Q≤(cost I J K:ℚ)*G:=by exact_mod_cast h
  rwa [gr] at this

theorem prime_bound {p q r a b c A S H : ℕ} (pp : 1<p) (qp : 1<q) (rp : 1<r)
    (ap : 0<a) (bp : 0<b) (cp : 0<c) (wp : 0<A)
    (pSide : S*(p-1)*(q-1)*p≤A*(c+1)*f p a)
    (qSide : S*(q-1)*(p-1)*q≤A*(c+1)*f q b)
    (hit : (A:ℚ)*(X p (some a)*X q (some b)*X r (some c))+
      (S:ℚ)*(Y p (some a)*Y q (some b)*Y r (some c))=H) :
    r-1 ≤ (4*A+S)*scale p q a b c*cost (coefI A S p q a c) (coefI A S q p b c) (coefK A S p q c) := by
  obtain ⟨dg,du⟩:=interval pp qp rp ap bp cp wp hit
  obtain ⟨C,id⟩:=polynomial (H:=H) pp qp pSide qSide
  let I:=coefI A S p q a c
  let J:=coefI A S q p b c
  let K:=coefK A S p q c
  let L:=scale p q a b c
  let D:=lastGap A S H p q a b c
  change D*(L:ℚ)*(p:ℚ)^a*(q:ℚ)^b=(C:ℚ)*p^a*q^b-I*p^a-J*q^b-K at id
  have lp : 0<L := by dsimp [L,scale]; exact mul_pos (mul_pos (mul_pos (mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _)
  have p0 : (0:ℚ)<p := by exact_mod_cast (by omega : 0<p)
  have q0 : (0:ℚ)<q := by exact_mod_cast (by omega : 0<q)
  have d0 : 0<D:=dg
  have l0 : (0:ℚ)<L:=by exact_mod_cast lp
  have hpq : (0:ℚ)<D*L*(p:ℚ)^a*(q:ℚ)^b:=by positivity
  rw [id] at hpq
  have gi : 0<C*((p^a:ℕ):ℤ)*(q^b:ℕ)-(I:ℤ)*(p^a:ℕ)-(J:ℤ)*(q^b:ℕ)-K := by exact_mod_cast hpq
  have low:=integral_gap gi
  push_cast at low
  rw [←id] at low
  have z : 1≤(cost I J K:ℚ)*D*L := by
    apply (mul_le_mul_iff_left₀ (show 0<(p:ℚ)^a*(q:ℚ)^b by positivity)).mp
    simpa only [one_mul,mul_assoc] using low
  have rr : (1:ℚ)<r:=by exact_mod_cast rp
  have zz:=mul_le_mul_of_nonneg_right z (sub_pos.mpr rr).le
  have ub:=mul_le_mul_of_nonneg_left du (mul_nonneg (Nat.cast_nonneg (cost I J K) : (0:ℚ)≤_) l0.le)
  change (cost I J K:ℚ)*L*(D*((r:ℚ)-1))≤_ at ub
  have bound : (r:ℚ)-1≤(4*A+S)*(L:ℚ)*(cost I J K:ℚ):=by nlinarith only [ub,zz]
  exact_mod_cast (by simpa only [Nat.cast_sub rp.le,Nat.cast_one] using bound :
    ((r-1:ℕ):ℚ)≤(4*A+S)*(L:ℚ)*(cost I J K:ℚ))

#print axioms prime_bound

end OMA.LastPrimeMoment245212

end

section

namespace OMA.CofactorEulerPair245212
open Nat Finset ArithmeticFunction OMA.Smooth245212
open scoped ArithmeticFunction.sigma
theorem normalized {h p q a d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p≠q)
    (eqn : OeisA245212.a (h*p^a*q^d)=(σ 1 (h*p^a*q^d):ℤ)) :
    (W h:ℚ)*(X p (some a)*X q (some d))+(σ 1 h:ℚ)*(Y p (some a)*Y q (some d))=
      2*(h*σ 0 h:ℕ) := by
  have hc := (cq.mul_left (((Nat.coprime_primes hp hq).mpr pq).pow_left a)).pow_right d
  have hp0 := hp.pos
  have hq0 := hq.pos
  have b := OMA.Abundance245212.balance (show h*p^a*q^d≠0 by positivity) eqn
  rw [w_mult.map_mul_of_coprime hc,w_mult.map_mul_of_coprime (cp.pow_right a),
    isMultiplicative_sigma.map_mul_of_coprime hc,isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right a),
    isMultiplicative_sigma.map_mul_of_coprime hc,isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right a),
    sigma_zero_apply_prime_pow hp,sigma_zero_apply_prime_pow hq] at b
  have eqQ := congrArg ((↑):ℕ→ℚ) b
  push_cast at eqQ ⊢
  apply mul_right_cancel₀ (b:=(((a:ℚ)+1)*p^a)*(((d:ℚ)+1)*q^d)) (by positivity)
  rw [←x_factor hp a,←x_factor hq d,←y_factor hp a,←y_factor hq d] at eqQ
  linear_combination eqQ

end OMA.CofactorEulerPair245212

end

section

/- Direct application of the positive bilinear last-prime bound to the
divisor equation for arbitrary coprime positive cofactor h. -/
namespace OMA.LastPrimeMoment245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.PositiveBilinearGap245212
open scoped ArithmeticFunction.sigma

theorem triple_balance {h p q r a b c : ℕ} (hh : 0<h) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (hp : h.Coprime p) (hq : h.Coprime q) (hr : h.Coprime r) (pq : p<q) (qr : q<r)
    (eqn : OeisA245212.a (h*p^a*q^b*r^c)=(σ 1 (h*p^a*q^b*r^c):ℤ)) :
    (W h:ℚ)*(X p (some a)*X q (some b)*X r (some c))+
      (σ 1 h:ℚ)*(Y p (some a)*Y q (some b)*Y r (some c))=↑(2*(h*σ 0 h)) := by
  have pn:=pp.pos
  have m:=OMA.CofactorEulerPair245212.normalized (show 0<h*p^a by positivity) qp rp
    (hq.mul_left (((coprime_primes pp qp).mpr pq.ne).pow_left a))
    (hr.mul_left (((coprime_primes pp rp).mpr (pq.trans qr).ne).pow_left a)) qr.ne eqn
  rw [w_mult.map_mul_of_coprime (hp.pow_right a),isMultiplicative_sigma.map_mul_of_coprime (hp.pow_right a),
      isMultiplicative_sigma.map_mul_of_coprime (hp.pow_right a),sigma_zero_apply_prime_pow pp] at m
  push_cast at m ⊢
  rw [←x_factor pp a,←y_factor pp a] at m
  apply mul_right_cancel₀ (b:=((a:ℚ)+1)*(p:ℚ)^a) (by positivity)
  linear_combination m

theorem original {h p q r a b c : ℕ} (hh : 0<h) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (hp : h.Coprime p) (hq : h.Coprime q) (hr : h.Coprime r) (pq : p<q) (qr : q<r)
    (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (pSide : σ 1 h*(p-1)*(q-1)*p≤W h*(c+1)*f p a)
    (qSide : σ 1 h*(q-1)*(p-1)*q≤W h*(c+1)*f q b)
    (eqn : OeisA245212.a (h*p^a*q^b*r^c)=(σ 1 (h*p^a*q^b*r^c):ℤ)) :
    r-1 ≤ (4*W h+σ 1 h)*scale p q a b c*
      cost (coefI (W h) (σ 1 h) p q a c) (coefI (W h) (σ 1 h) q p b c) (coefK (W h) (σ 1 h) p q c) := by
  have wpos : 0<W h := by
    rw [w_apply]
    exact Finset.sum_pos' (fun _ _=>Nat.zero_le _) ⟨1,Nat.one_mem_divisors.mpr hh.ne',by simp⟩
  exact prime_bound pp.one_lt qp.one_lt rp.one_lt ap bp cp wpos pSide qSide
    (triple_balance hh pp qp rp hp hq hr pq qr eqn)

#print axioms original

theorem weight_ge_sigma (h : ℕ) : σ 1 h≤W h := by
  rw [sigma_one_apply,w_apply]
  apply Finset.sum_le_sum
  intro d hd
  have dp:=Nat.pos_of_mem_divisors hd
  exact Nat.le_mul_of_pos_right d (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr dp.ne'⟩)

private theorem side {p q a c A S : ℕ} (pp : 1<p) (qp : 1<q) (sa : S≤A) (long : q≤a+1) :
    S*(p-1)*(q-1)*p≤A*(c+1)*f p a := by
  have u : 0<p-1:=by omega
  have eq : (p-1)*q=(p-1)*(q-1)+(p-1) := by
    rw [←Nat.mul_succ];congr 1;omega
  have l:=Nat.mul_le_mul_left (p-1) long
  have lg : (p-1)*(q-1)≤(p-1)*(a+1)-1 := by omega
  have atMost : S≤A*(c+1):=sa.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have prod:=Nat.mul_le_mul_right p (Nat.mul_le_mul atMost lg)
  simpa only [Nat.mul_assoc,Nat.mul_comm ((p-1)*(a+1)-1) p,f] using prod

/-- Sufficient exponent bounds independent of the cofactor. -/
theorem of_long {h p q r a b c : ℕ} (hh : 0<h) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (hp : h.Coprime p) (hq : h.Coprime q) (hr : h.Coprime r) (pq : p<q) (qr : q<r)
    (aLong : q≤a+1) (bLong : p≤b+1) (cp : 0<c)
    (eqn : OeisA245212.a (h*p^a*q^b*r^c)=(σ 1 (h*p^a*q^b*r^c):ℤ)) :
    r-1 ≤ (4*W h+σ 1 h)*scale p q a b c*
      cost (coefI (W h) (σ 1 h) p q a c) (coefI (W h) (σ 1 h) q p b c) (coefK (W h) (σ 1 h) p q c) := by
  have aPos : 0<a:=by have:=qp.one_lt;omega
  have bPos : 0<b:=by have:=pp.one_lt;omega
  exact original hh pp qp rp hp hq hr pq qr aPos bPos cp (side pp.one_lt qp.one_lt (weight_ge_sigma h) aLong)
    (side qp.one_lt pp.one_lt (weight_ge_sigma h) bLong) eqn

#print axioms of_long
end OMA.LastPrimeMoment245212

end

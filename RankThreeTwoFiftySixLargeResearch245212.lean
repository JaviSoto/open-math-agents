import FormalConjectures.OEIS.«245212»






/-! OEIS A245212: exact dyadic order 8, three odd primes with least at least eleven. -/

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

namespace OMA.OddFaces245212
open OMA.Smooth245212
def limitX (p : ℕ) : ℚ := X p none
end OMA.OddFaces245212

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

/- The product of the limiting prime factors must reach two on
any nontrivial solution. This keeps the small-prime classification independent
of particular statements of the high-totient result. -/
namespace OMA.OddFaces245212
open Finset OMA.Smooth245212
variable {ι : Type*} [DecidableEq ι]

private theorem factor (p e : ℕ) :
    X p (some e)=Y p (some e)+(1-Y p (some e))*limitX p := by
  simp only [limitX,X,Y]; ring

private theorem cap_one {p : ℕ} (hp : 1<p) : 1≤limitX p := by
  have h : (1:ℚ)<p := by exact_mod_cast hp
  simp only [limitX,X,Y,sub_zero]
  exact le_add_of_nonneg_right (by positivity)

theorem envelope (s : Finset ι) (p e : ι → ℕ) (hp : ∀ i,1<p i) :
    (∏ i∈s,X (p i) (some (e i))) ≤ (∏ i∈s,Y (p i) (some (e i)))+
      (1-∏ i∈s,Y (p i) (some (e i)))*(∏ i∈s,limitX (p i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s js ih =>
    simp only [prod_insert js]
    have mult := mul_le_mul_of_nonneg_left ih (x_nonneg (hp j) (some (e j)))
    refine mult.trans ?_
    rw [factor (p j)]
    let T := ∏ i∈s,Y (p i) (some (e i))
    let C := ∏ i∈s,limitX (p i)
    have t0 : 0≤T := prod_nonneg (fun i _ => y_nonneg (hp i) _)
    have t1 : T≤1 := prod_le_one (fun i _ => y_nonneg (hp i) _) (fun i _ => y_one (hp i) _)
    have c1 : 1≤C := one_le_prod (fun i _ => cap_one (hp i))
    have l1 := cap_one (hp j)
    have u1 := y_one (hp j) (some (e j))
    have u0 := y_nonneg (hp j) (some (e j))
    change (_+_*_)*(T+(1-T)*C)≤_*T+(1-_*T)*(_*C)
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg t0 (sub_nonneg.mpr u1)) (by linarith only [l1] : 0≤limitX (p j))) (sub_nonneg.mpr c1),
      mul_nonneg (mul_nonneg (mul_nonneg u0 (sub_nonneg.mpr t1)) (by linarith only [c1] : 0≤C)) (sub_nonneg.mpr l1)]

theorem cap_needed [Fintype ι] (p e : ι → ℕ) (hp : ∀ i,1<p i) (i : ι) (hi : 0<e i)
    (eq : normalized p e=2) : 2≤∏ j,limitX (p j) := by
  by_contra! lt
  have ylt : Y (p i) (some (e i))<1 := by
    have := OMA.Abundance245212.y_strict (hp i) hi
    simpa [y_avg (hp i)] using this
  have prodlt : (∏ j,Y (p j) (some (e j)))<1 := by
    rw [←prod_erase_mul _ _ (mem_univ i)]
    apply lt_of_le_of_lt _ ylt
    exact mul_le_of_le_one_left (y_nonneg (hp i) _) (prod_le_one
      (fun j _ => y_nonneg (hp j) _) (fun j _ => y_one (hp j) _))
  have h := envelope univ p e hp
  unfold normalized at eq
  nlinarith only [eq,h,mul_pos (sub_pos.mpr prodlt) (sub_pos.mpr lt)]

theorem cap_anti {a b : ℕ} (ha : 1<a) (hab : a≤b) : limitX b≤limitX a := by
  have a' : (1:ℚ)<a := by exact_mod_cast ha
  have ab : (a:ℚ)≤b := by exact_mod_cast hab
  simp only [limitX,X,Y,sub_zero]
  exact add_le_add_right (one_div_le_one_div_of_le (by linarith) (by linarith)) 1

end OMA.OddFaces245212

end

section

/- Keep the dyadic factor exact in the Euler bound for an odd support. -/
namespace OMA.DyadicEuler245212
open Finset Nat OMA.Smooth245212 OMA.OddFaces245212
open scoped ArithmeticFunction.sigma
open OMA.OddFaces245212 (envelope)

theorem cap_needed_at_two {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (p e : ι → ℕ) (hp : ∀ j,1<p j) (i : ι) (ei : 0<e i)
    (eq : X 2 (some k)*(∏ j,X (p j) (some (e j)))+
      Y 2 (some k)*(∏ j,Y (p j) (some (e j)))=2) :
    2≤X 2 (some k)*∏ j,limitX (p j) := by
  let c := X 2 (some k)
  let d := Y 2 (some k)
  have sum : c+d=2 := by dsimp [c,d,X]; norm_num; ring
  have c0 : 0≤c := x_nonneg (by decide) _
  have yl : Y (p i) (some (e i))<1 := by
    simpa [y_avg (hp i)] using OMA.Abundance245212.y_strict (hp i) ei
  have small : (∏ j,Y (p j) (some (e j)))<1 := by
    rw [←prod_erase_mul _ _ (mem_univ i)]
    exact (mul_le_of_le_one_left (y_nonneg (hp i) _) (prod_le_one
      (fun j _ => y_nonneg (hp j) _) (fun j _ => y_one (hp j) _))).trans_lt yl
  have weigh := mul_le_mul_of_nonneg_left (OMA.OddFaces245212.envelope univ p e hp) c0
  change c*(∏ j,X (p j) (some (e j)))+d*(∏ j,Y (p j) (some (e j)))=2 at eq
  change 2≤c*_
  by_contra! low
  let t := ∏ j,Y (p j) (some (e j))
  let C := ∏ j,limitX (p j)
  change c*C<2 at low
  change t<1 at small
  change c*_≤c*(t+(1-t)*C) at weigh
  change c*_+d*t=2 at eq
  nlinarith only [weigh,eq,mul_pos (sub_pos.mpr small) (sub_pos.mpr low),
    congrArg (·*t) sum]

theorem pair_norm (k p q e f : ℕ) (hp : p.Prime) (hq : q.Prime)
    (po : 2<p) (pq : p<q)
    (eq : OeisA245212.a (2^k*p^e*q^f)=(σ 1 (2^k*p^e*q^f):ℤ)) :
    X 2 (some k)*(X p (some e)*X q (some f))+Y 2 (some k)*(Y p (some e)*Y q (some f))=2 := by
  let P : Fin 3 → ℕ := ![2,p,q]
  let E : Fin 3 → ℕ := ![k,e,f]
  have prime (i : Fin 3) : (P i).Prime := by fin_cases i <;> simp [P,hp,hq,prime_two]
  have inj : P.Injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [P] <;> omega
  have he : total P E=2^k*p^e*q^f := by simp [total,Fin.prod_univ_three,P,E,mul_assoc]
  have norm := normalized_of_eq P prime inj E (he ▸ eq)
  simpa [normalized,Fin.prod_univ_three,P,E,mul_assoc] using norm

theorem pair_cap (k p q e f : ℕ) (hp : p.Prime) (hq : q.Prime)
    (po : 2<p) (pq : p<q) (ep : 0<e)
    (eq : OeisA245212.a (2^k*p^e*q^f)=(σ 1 (2^k*p^e*q^f):ℤ)) :
    2≤X 2 (some k)*(limitX p*limitX q) := by
  have norm := pair_norm k p q e f hp hq po pq eq
  have lim := cap_needed_at_two k (![p,q] : Fin 2 → ℕ) ![e,f]
    (by intro j; fin_cases j <;> first | exact hp.one_lt | exact hq.one_lt) 0 ep
  simpa [Fin.prod_univ_two,mul_assoc] using lim (by simpa [Fin.prod_univ_two,mul_assoc] using norm)

theorem pair_small {k p q e f u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (po : 2<p) (pq : p<q) (ep : 0<e) (hu : 1<u) (hv : 1<v) (up : u≤p) (vq : v≤q)
    (small : X 2 (some k)*(limitX u*limitX v)<2) :
    OeisA245212.a (2^k*p^e*q^f)≠(σ 1 (2^k*p^e*q^f):ℤ) := by
  intro eq
  have atMost := mul_le_mul_of_nonneg_left (mul_le_mul (cap_anti hu up) (cap_anti hv vq)
    (x_nonneg hq.one_lt none) (x_nonneg hu none)) (x_nonneg (by decide : 1<2) (some k))
  exact ((pair_cap k p q e f hp hq po pq ep eq).trans atMost).not_gt small


end OMA.DyadicEuler245212

end

section

/- Every prime-power divisor of an A245212 solution divides a nonzero
combination of the two divisor moments of its coprime cofactor. -/
namespace OMA.PrimePowerDiv245212
open Finset ArithmeticFunction OMA.Smooth245212 OMA.Abundance245212
open scoped ArithmeticFunction.sigma

theorem weighted {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p-1)*W (p^e)+σ 1 (p^e)=p*((e+1)*p^e) := by
  rw [w_pow hp,sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp; have := hp.one_lt; omega
  | succ e ih =>
    rw [sum_range_succ _ (e+1),sum_range_succ _ (e+1),mul_add,pow_succ]
    have add := Nat.sub_add_cancel (show 1≤p from hp.pos)
    nlinarith only [ih,congrArg (fun z:ℕ => z*(p^e*p)*(e+2)) add]

theorem power_divides {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (cop : m.Coprime p) (e : ℕ)
    (eq : OeisA245212.a (m*p^e)=(σ 1 (m*p^e):ℤ)) :
    (p:ℤ)^e ∣ (W m:ℤ)-((p:ℤ)-1)*(σ 1 m:ℤ) := by
  have van : (p:ZMod (p^e))^e=0 := by rw [←Nat.cast_pow]; exact ZMod.natCast_self _
  have w := congrArg (fun n : ℕ => (n:ZMod (p^e))) (weighted hp e)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hp.pos,Nat.cast_one,Nat.cast_pow,van,
    mul_zero] at w
  have s : ((p:ZMod (p^e))-1)*(σ 1 (p^e):ℕ) = -1 := by
    rw [sigma_one_apply_prime_pow hp]
    simp only [Nat.cast_sum,Nat.cast_pow]
    rw [mul_comm,geom_sum_mul,pow_succ,van,zero_mul,zero_sub]
  have b := balance (mul_ne_zero hm.ne' (pow_ne_zero _ hp.ne_zero)) eq
  rw [w_mult.map_mul_of_coprime (cop.pow_right e),
    isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right e)] at b
  have bb := congrArg (fun n : ℕ => (n:ZMod (p^e))) b
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,van,mul_zero,zero_mul] at bb
  rw [←Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^e)).mp
  push_cast
  linear_combination ((p:ZMod (p^e))-1)^2*bb - (W m:ZMod (p^e))*((p:ZMod (p^e))-1)*w +
    ((W m:ZMod (p^e))-((p:ZMod (p^e))-1)*(σ 1 m:ZMod (p^e)))*s

theorem nonzero {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hp2 : p≠2)
    (cop : m.Coprime p) (e : ℕ) (eq : OeisA245212.a (m*p^e)=(σ 1 (m*p^e):ℤ)) :
    (W m:ℤ)-((p:ℤ)-1)*(σ 1 m:ℤ)≠0 := by
  intro zero
  have same : W m=(p-1)*(σ 1 m) := by
    apply Nat.cast_inj (R:=ℤ) |>.mp
    push_cast [Nat.cast_sub hp.pos]; omega
  have b := balance (mul_ne_zero hm.ne' (pow_ne_zero _ hp.ne_zero)) eq
  rw [w_mult.map_mul_of_coprime (cop.pow_right e),
    isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right e),
    isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right e),
    sigma_zero_apply_prime_pow hp,same] at b
  have t := congrArg (fun v:ℕ => v*(σ 1 m)) (weighted hp e)
  have v : (p*(σ 1 m))*((e+1)*p^e)=(2*m*(σ 0 m))*((e+1)*p^e) := by
    nlinarith only [b,t]
  have res := Nat.eq_of_mul_eq_mul_right (show 0<(e+1)*p^e by have := hp.pos; positivity) v
  have mb : W m+σ 1 m=2*m*(σ 0 m) := by
    rw [←res,same]
    nlinarith only [congrArg (fun v:ℕ => v*(σ 1 m)) (Nat.sub_add_cancel hp.pos)]
  exact hp2 (no_resonance hm.ne' hp (hp.coprime_iff_not_dvd.mp cop.symm)
    (eq_of_balance hm.ne' mb) res).1

theorem cofactor_bound {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hp2 : p≠2)
    (cop : m.Coprime p) (e : ℕ) (eq : OeisA245212.a (m*p^e)=(σ 1 (m*p^e):ℤ)) :
    p^e ≤ ((W m:ℤ)-((p:ℤ)-1)*(σ 1 m:ℤ)).natAbs := by
  have d := power_divides hm hp cop e eq
  have nz := nonzero hm hp hp2 cop e eq
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr nz)
  simpa using Int.natAbs_dvd_natAbs.mpr d

end OMA.PrimePowerDiv245212

end

section

/- Divisibility constraints on a single prime extension. -/
namespace OMA.OddCofactor245212
open Finset ArithmeticFunction OMA.Smooth245212 OMA.Abundance245212
open scoped ArithmeticFunction.sigma

/-- Each new prime divides the sum of the two divisor moments of the remaining cofactor. -/
theorem last_dvd {m p d : ℕ} (hm : 0 < m) (hp : Nat.Prime p) (cop : m.Coprime p)
    (hd : 0<d) (eq : OeisA245212.a (m*p^d)=(σ 1 (m*p^d):ℤ)) : p∣W m+σ 1 m := by
  have b := balance (mul_ne_zero hm.ne' (pow_ne_zero _ hp.ne_zero)) eq
  have c := cop.pow_right d
  rw [w_mult.map_mul_of_coprime c,isMultiplicative_sigma.map_mul_of_coprime c,
    w_pow hp,sigma_one_apply_prime_pow hp] at b
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have b' := congrArg (fun t : ℕ => (t:ZMod p)) b
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_one,ZMod.natCast_self] at b' ⊢
  rw [sum_range_succ',sum_range_succ'] at b'
  simp [zero_pow hd.ne',pow_succ] at b'
  exact b'

theorem last_le {m p d : ℕ} (hm : 0 < m) (hp : Nat.Prime p) (cop : m.Coprime p)
    (hd : 0<d) (eq : OeisA245212.a (m*p^d)=(σ 1 (m*p^d):ℤ)) : p≤W m+σ 1 m := by
  apply Nat.le_of_dvd _ (last_dvd hm hp cop hd eq)
  have pos : 0<σ 1 m := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨1,Nat.one_mem_divisors.mpr hm.ne',by decide⟩
  omega

end OMA.OddCofactor245212

end

section

/- Congruences for complete dyadic blocks in the weighted geometric sum. -/
namespace OMA.DyadicBlocks245212
open Finset Nat

def geom (p n : ℕ) := ∑ i∈range n,p^i
def weight (p n : ℕ) := ∑ i∈range n,p^i*(i+1)

private theorem split_g (p m n : ℕ) : geom p (m+n)=geom p m+p^m*geom p n := by
  simp only [geom,sum_range_add,mul_sum,pow_add]

private theorem split_w (p m n : ℕ) :
    weight p (m+n)=weight p m+p^m*(weight p n+m*geom p n) := by
  simp only [weight,geom,sum_range_add]
  congr 1
  simp only [mul_sum,←sum_add_distrib,pow_add]
  apply sum_congr rfl
  intro i _
  ring

private theorem pow_block (p h : ℕ) (ho : Odd p) :
    p^(2^h) ≡ 1 [MOD 2^(h+1)] := by
  have cop := (Nat.coprime_two_right.mpr ho).pow_right (h+1)
  simpa only [Nat.totient_prime_pow_succ Nat.prime_two,Nat.reduceSub,mul_one] using
    Nat.ModEq.pow_totient cop

theorem div_geom (p : ℕ) (ho : Odd p) (h : ℕ) : 2^h ∣ geom p (2^h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ, Nat.mul_two,split_g,←one_add_mul]
    have even := (ho.pow (n:=2^h)).add_one
    simpa [Nat.two_mul,add_comm] using Nat.mul_dvd_mul (even_iff_two_dvd.mp even) ih

theorem weight_block (p : ℕ) (ho : Odd p) (h : ℕ) :
    weight p (2^(h+1)) ≡ 2^h [MOD 2^(h+1)] := by
  induction h with
  | zero => simp [weight,sum_range_succ,Nat.ModEq]
  | succ h ih =>
    let N := 2^(h+1)
    have even : 2∣geom p N := (dvd_pow_self 2 (by omega : h+1≠0)).trans (div_geom p ho _)
    have off : N*geom p N ≡ 0 [MOD 2*N] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      simpa [mul_comm] using Nat.mul_dvd_mul_left N even
    have pp : p^N ≡ 1 [MOD 2*N] := by
      simpa only [N,pow_succ (2:ℕ) (h+1),mul_comm] using pow_block p (h+1) ho
    have twice : 2*weight p N ≡ N [MOD 2*N] := by
      simpa only [N,pow_succ' (2:ℕ) h] using ih.mul_left' 2
    have bridge := (Nat.ModEq.rfl (a:=weight p N)).add
      (pp.mul ((Nat.ModEq.rfl (a:=weight p N)).add off))
    change weight p (2^(h+1+1)) ≡ 2^(h+1) [MOD 2^(h+1+1)]
    rw [pow_succ' (2:ℕ) (h+1)]
    change weight p (2*N) ≡ N [MOD 2*N]
    rw [show 2*N=N+N by omega,split_w]
    simpa [Nat.two_mul] using bridge.trans (by simpa [Nat.two_mul] using twice)

theorem prime_block (p h a : ℕ) (hp : p.Prime) (ho : Odd p) :
    let N := 2^(h+1)
    let n := p^(a*N)
    n ≡ 1 [MOD N] ∧ ArithmeticFunction.sigma 0 n ≡ 1 [MOD N] ∧
      ArithmeticFunction.sigma 1 n ≡ 1 [MOD N] ∧
      OMA.Smooth245212.W n ≡ 1+a*2^h [MOD N] := by
  let N := 2^(h+1)
  have p1 : p^N ≡ 1 [MOD N] := (pow_block p (h+1) ho).of_dvd
    (pow_dvd_pow _ (by omega : h+1≤h+1+1))
  have zeroG := Nat.modEq_zero_iff_dvd.mpr (div_geom p ho (h+1))
  have we := weight_block p ho h
  have powr (b : ℕ) : p^(b*N) ≡ 1 [MOD N] := by
    rw [Nat.mul_comm b N,pow_mul]
    simpa only [one_pow] using p1.pow b
  have dz (b : ℕ) : b*N ≡ 0 [MOD N] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have blk (b : ℕ) : geom p (b*N) ≡ 0 [MOD N] ∧ weight p (b*N) ≡ b*2^h [MOD N] := by
    induction b with
    | zero => simp [geom,weight,Nat.ModEq]
    | succ b ih =>
      rw [Nat.succ_mul,split_g,split_w]
      constructor
      · simpa only [mul_zero,add_zero] using ih.1.add ((powr b).mul zeroG)
      · simpa only [zero_mul,add_zero,one_mul,Nat.succ_mul] using
          ih.2.add ((powr b).mul (we.add ((dz b).mul zeroG)))
  have times (b : ℕ) : b*N+1 ≡ 1 [MOD N] := (dz b).add_right 1
  refine ⟨powr a,?_,?_,?_⟩
  · rw [ArithmeticFunction.sigma_zero_apply_prime_pow hp]; exact times a
  · rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,sum_range_succ]
    simpa only [geom,N,zero_add] using (blk a).1.add (powr a)
  · rw [OMA.Smooth245212.w_pow hp,sum_range_succ]
    simpa only [weight,N,one_mul,add_comm 1] using (blk a).2.add ((powr a).mul (times a))

end OMA.DyadicBlocks245212

end

section

/- In an equality whose odd part is a power of 2 in its exponent,
the divisor count of the square root of the odd part is 1 modulo that power. -/
namespace OMA.DyadicPower245212
open Finset Nat ArithmeticFunction OMA.Smooth245212 OMA.Abundance245212 OMA.DyadicBlocks245212
open scoped ArithmeticFunction.sigma ArithmeticFunction.Omega

private theorem odd_block (u h : ℕ) (odd : Odd u) :
    let N := 2^(h+1)
    let v := u^N
    v ≡ 1 [MOD N] ∧ σ 0 v ≡ 1 [MOD N] ∧ σ 1 v ≡ 1 [MOD N] ∧
      W v ≡ σ 0 (u^(2^h)) [MOD N] := by
  let N := 2^(h+1)
  induction u using Nat.recOnPrimeCoprime with
  | zero => simp at odd
  | prime_pow p e hp =>
    by_cases zero : e=0
    · subst e; simp [W,Nat.ModEq]
    have op : Odd p := (Nat.prime_two.coprime_iff_not_dvd.mp
      (Nat.coprime_two_left.mpr odd)) |> fun h => Nat.odd_iff.mpr (by
        by_contra! hh
        have d : 2∣p := by omega
        exact h (d.trans (dvd_pow_self _ zero)))
    have hh := prime_block p h e hp op
    simpa only [←pow_mul,sigma_zero_apply_prime_pow hp,add_comm 1] using hh
  | coprime a b ha hb hab ia ib =>
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp odd
    obtain ⟨a0,a1,a2,a3⟩ := ia oa
    obtain ⟨b0,b1,b2,b3⟩ := ib ob
    have c := (hab.pow_left (2^(h+1))).pow_right (2^(h+1))
    have d := (hab.pow_left (2^h)).pow_right (2^h)
    dsimp only
    simp only [mul_pow,isMultiplicative_sigma.map_mul_of_coprime c,
      isMultiplicative_sigma.map_mul_of_coprime d,w_mult.map_mul_of_coprime c]
    exact ⟨by simpa using a0.mul b0,by simpa using a1.mul b1,by simpa using a2.mul b2,a3.mul b3⟩

private theorem dyadic_balance (k : ℕ) :
    W (2^k)+σ 1 (2^k)=2*2^k*(σ 0 (2^k)) := by
  rw [w_pow Nat.prime_two,sigma_zero_apply_prime_pow Nat.prime_two,
    sigma_one_apply_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ _ (k+1),sum_range_succ _ (k+1),pow_succ]
    linarith only [ih]

theorem dyadic_odd (k : ℕ) : Odd (W (2^k)) := by
  rw [w_pow Nat.prime_two,Nat.odd_iff,sum_range_succ']
  have h : 2∣∑ i∈range k, 2^(i+1)*(i+1+1) :=
    Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  simp only [pow_zero,zero_add,one_mul]
  omega

theorem tau_root {k h u : ℕ} (ou : Odd u)
    (eq : OeisA245212.a (2^k*u^(2^(h+1)))=(σ 1 (2^k*u^(2^(h+1))):ℤ)) :
    σ 0 (u^(2^h)) ≡ 1 [MOD 2^(h+1)] := by
  let d := 2^k
  let N := 2^(h+1)
  let v := u^N
  have cop : d.Coprime v := ((Nat.coprime_two_left.mpr ou).pow_left k).pow_right N
  have nz : d*v ≠ 0 := mul_ne_zero (by dsimp [d]; positivity) (pow_ne_zero _ ou.pos.ne')
  have bal := balance nz eq
  rw [w_mult.map_mul_of_coprime cop,isMultiplicative_sigma.map_mul_of_coprime cop,
    isMultiplicative_sigma.map_mul_of_coprime cop] at bal
  obtain ⟨v0,t,s,w⟩ := odd_block u h ou
  have red : W d*(σ 0 (u^(2^h)))+σ 1 d ≡ 2*d*(σ 0 d) [MOD N] := by
    have left := (w.mul_left (W d)).add (s.mul_left (σ 1 d))
    have right := ((v0.mul_left d).mul_left 2).mul (t.mul_left (σ 0 d))
    apply (show W d*(σ 0 (u^(2^h)))+σ 1 d ≡ W d*W v+σ 1 d*(σ 1 v) [MOD N] by
      simpa only [mul_one] using left.symm).trans
    rw [bal]
    simpa only [mul_one] using right
  have known := dyadic_balance k
  change W d+σ 1 d=2*d*(σ 0 d) at known
  rw [←known] at red
  have coeff : N.Coprime (W d) := (Nat.coprime_two_left.mpr (dyadic_odd k)).pow_left _
  exact (red.add_right_cancel' _ |>.trans (show W d ≡ W d*1 [MOD N] by rw [mul_one])).cancel_left_of_coprime coeff

private theorem square_of_odd_tau {u : ℕ} (odd : Odd (σ 0 u)) : IsSquare u := by
  induction u using Nat.recOnPrimeCoprime with
  | zero => simp at odd
  | prime_pow p a hp =>
    rw [sigma_zero_apply_prime_pow hp,Nat.odd_iff] at odd
    have even : Even a := Nat.even_iff.mpr (by omega)
    obtain ⟨b,rfl⟩ := even
    exact ⟨p^b,pow_add _ _ _⟩
  | coprime a b _ _ cop ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime cop,Nat.odd_mul] at odd
    exact (ia odd.1).mul (ib odd.2)

/-- If the odd part of a solution is a square, it is a fourth power. -/
theorem square_root_is_square {k u : ℕ} (ou : Odd u)
    (eq : OeisA245212.a (2^k*u^2)=(σ 1 (2^k*u^2):ℤ)) : IsSquare u := by
  have v := tau_root (h:=0) ou eq
  apply square_of_odd_tau
  simpa [Nat.odd_iff,Nat.ModEq] using v

private theorem merge (a b H : ℕ) (even : Even H) :
    (1+a*H)*(1+b*H) ≡ 1+(a+b)*H [MOD 2*H] := by
  obtain ⟨c,hc⟩ := even
  rw [show (1+a*H)*(1+b*H)=(2*H)*(a*b*c)+(1+(a+b)*H) by rw [hc]; ring]
  exact Nat.ModEq.modulus_mul_add

private theorem tau_linear (u H : ℕ) (even : Even H) (nz : u≠0) :
    σ 0 (u^H) ≡ 1+Ω u*H [MOD 2*H] := by
  induction u using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p a hp =>
    simp only [←pow_mul,sigma_zero_apply_prime_pow hp,cardFactors_apply_prime_pow hp,add_comm 1]
    rfl
  | coprime a b ha hb hab ia ib =>
    have a0 : a≠0 := by omega
    have b0 : b≠0 := by omega
    rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime ((hab.pow_left H).pow_right H),
      cardFactors_mul a0 b0]
    exact ((ia a0).mul (ib b0)).trans (merge _ _ H even)

/-- A perfect-power odd part must have a root with even total prime multiplicity. -/
theorem even_multiplicity {k h u : ℕ} (ou : Odd u)
    (eq : OeisA245212.a (2^k*u^(2^(h+1)))=(σ 1 (2^k*u^(2^(h+1))):ℤ)) :
    Even (Ω u) := by
  cases h with
  | zero =>
    obtain ⟨v,eqv⟩ := square_root_is_square ou eq
    rw [eqv,←sq,cardFactors_pow]; exact even_two_mul _
  | succ h =>
    let H : ℕ := 2^(h+1)
    have hh : Even H := even_iff_two_dvd.mpr (dvd_pow_self _ (by omega))
    have root := tau_root ou eq
    rw [pow_succ' (2:ℕ) (h+1)] at root
    have lin := tau_linear u H hh ou.pos.ne'
    have m : 1+Ω u*H ≡ 1+0 [MOD 2*H] := lin.symm.trans root
    have z : Ω u*H ≡ 0*H [MOD 2*H] := by simpa only [zero_mul] using m.add_left_cancel' 1
    exact even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp (z.mul_right_cancel' (by dsimp [H]; positivity)))

end OMA.DyadicPower245212

end

section

/- For a fixed positive exponent vector there are finitely many choices of
prime bases at which a fixed positive combination of the two divisor products
can equal a given number. The products decrease when bases increase. -/
namespace OMA.FixedExponents245212
open Finset OMA.Smooth245212

private theorem x_avg {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    X p (some e)=(∑ j∈range (e+1),((e-j+1:ℕ):ℚ)*(p:ℚ)⁻¹^j)/((e:ℚ)+1) := by
  have xf := x_factor hp e
  rw [w_pow hp] at xf
  push_cast at xf
  have nz : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  apply (eq_div_iff (by positivity)).2
  apply mul_right_cancel₀ (pow_ne_zero e nz)
  rw [mul_assoc,xf,sum_mul]
  rw [←sum_range_reflect (fun j => (p:ℚ)^j*((j:ℚ)+1)) (e+1)]
  refine sum_congr rfl fun j hj => ?_
  have h : j≤e := by have := mem_range.mp hj; omega
  have h' : e+1-1-j=e-j := by omega
  rw [h',Nat.cast_add,Nat.cast_one]
  have add : j+(e-j)=e := by omega
  have cancel : (p:ℚ)⁻¹^j*(p:ℚ)^e=(p:ℚ)^(e-j) := by
    calc
      _ = (p:ℚ)⁻¹^j*((p:ℚ)^j*(p:ℚ)^(e-j)) := by rw [←pow_add,add]
      _ = _ := by rw [inv_pow,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ nz),one_mul]
  rw [mul_assoc,cancel,mul_comm]

private theorem y_strict_prime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (pq : p<q) {e : ℕ} (ep : 0<e) : Y q (some e)<Y p (some e) := by
  rw [y_avg hq.one_lt,y_avg hp.one_lt]
  apply div_lt_div_of_pos_right _ (by positivity)
  apply sum_lt_sum
  · intro i _
    gcongr
    exact_mod_cast hp.pos
  · refine ⟨1,mem_range.mpr (by omega),?_⟩
    simp only [pow_one]
    apply inv_lt_inv₀ (by exact_mod_cast hq.pos) (by exact_mod_cast hp.pos) |>.mpr
    exact_mod_cast pq

private theorem x_le_prime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (pq : p≤q) (e : ℕ) : X q (some e)≤X p (some e) := by
  rw [x_avg hp,x_avg hq]
  gcongr
  exact_mod_cast hp.pos

theorem y_pos {p : ℕ} (hp : Nat.Prime p) (e : ℕ) : 0<Y p (some e) := by
  rw [y_avg hp.one_lt]
  apply div_pos _ (by positivity)
  exact sum_pos' (fun _ _ => by positivity) ⟨0,by simp,by simp⟩

theorem finite_bases {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℕ)
    (ep : ∀ i,0<e i) (a b t : ℚ) (ha : 0≤a) (hb : 0<b) :
    {p : ι → ℕ | (∀ i,Nat.Prime (p i)) ∧
      a*(∏ i,X (p i) (some (e i)))+b*(∏ i,Y (p i) (some (e i)))=t}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro p hp q hq diff pq
  obtain ⟨i,lt⟩ : ∃ i,p i<q i := by
    by_contra! h; exact diff (funext fun j => Nat.le_antisymm (pq j) (h j))
  have yp (j) := y_pos (hq.1 j) (e j)
  have xp := prod_le_prod (s:=univ) (fun j _ => x_nonneg (hq.1 j).one_lt (some (e j)))
    (fun j _ => x_le_prime (hp.1 j) (hq.1 j) (pq j) (e j))
  have ys (j) : Y (q j) (some (e j))≤Y (p j) (some (e j)) := by
    rcases (pq j).eq_or_lt with h|l
    · rw [h]
    · exact (y_strict_prime (hp.1 j) (hq.1 j) l (ep j)).le
  have strict := Finset.prod_lt_prod (s:=univ) (fun j _ => yp j) (fun j _ => ys j)
    ⟨i,mem_univ i,y_strict_prime (hp.1 i) (hq.1 i) lt (ep i)⟩
  linarith only [hp.2,hq.2,mul_le_mul_of_nonneg_left xp ha,mul_lt_mul_of_pos_left strict hb]

end OMA.FixedExponents245212

end

section

/- The divisor score strictly increases in one prime exponent as soon as
one other prime exponent is sufficiently large. -/
namespace OMA.CapOrder245212
open Finset OMA.Smooth245212 OMA.Abundance245212

theorem geom (p : ℕ) (hp : 1<p) (e : ℕ) :
    (∑ i∈range (e+1),p^i)<2*p^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ _ (e+1),pow_succ]
    have := Nat.mul_le_mul_left (p^e) (show 2≤p from hp)
    omega

theorem y_short {q : ℕ} (hq : Nat.Prime q) (e : ℕ) :
    Y q (some e)*((e:ℚ)+1)<2 := by
  have h := y_factor hq e
  have l : (ArithmeticFunction.sigma 1 (q^e):ℚ)<2*(q:ℚ)^e := by
    exact_mod_cast (show ArithmeticFunction.sigma 1 (q^e)<2*q^e by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]; exact geom q hq.one_lt e)
  apply lt_of_mul_lt_mul_right (a:= (q:ℚ)^e)
  · linarith only [h,l]
  · positivity

private theorem x_one {q : ℕ} (hq : 1<q) (e : ℕ) : 1≤X q (some e) := by
  have q1 : (1:ℚ)<q := by exact_mod_cast hq
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (y_one hq _)) (by linarith))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def otherFactors (f : ι → ℚ) (i : ι) : ℚ := ∏ j∈univ.erase i,f j
private theorem update_value (p e : ι → ℕ) (i : ι) (t : ℕ) :
    normalized p (Function.update e i t) =
      otherFactors (fun j => X (p j) (some (e j))) i*X (p i) (some t) +
      otherFactors (fun j => Y (p j) (some (e j))) i*Y (p i) (some t) := by
  have prod_update (F : ι → ℕ → ℚ) :
      (∏ j,F j (Function.update e i t j))=otherFactors (fun j => F j (e j)) i * F i t := by
    rw [←prod_erase_mul _ _ (mem_univ i),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  exact congrArg₂ (·+·) (prod_update (fun j v => X (p j) (some v)))
    (prod_update (fun j v => Y (p j) (some v)))

theorem upward (p : ι → ℕ) (hp : ∀ i,Nat.Prime (p i)) (e : ι → ℕ)
    {i j : ι} (ij : j≠i) (high : 2*p i≤e j) {t : ℕ} (lt : e i<t) :
    normalized p e<normalized p (Function.update e i t) := by
  let xx := otherFactors (fun j => X (p j) (some (e j))) i
  let yy := otherFactors (fun j => Y (p j) (some (e j))) i
  have hj : j∈(univ:Finset ι).erase i := mem_erase.mpr ⟨ij,mem_univ j⟩
  have yl : yy≤Y (p j) (some (e j)) := by
    dsimp [yy,otherFactors]
    rw [←prod_erase_mul _ _ hj]
    exact mul_le_of_le_one_left (y_nonneg (hp j).one_lt _)
      (prod_le_one (fun h _ => y_nonneg (hp h).one_lt _) (fun h _ => y_one (hp h).one_lt _))
  have xl : 1≤xx := one_le_prod (fun h _ => x_one (hp h).one_lt _)
  have yr := y_short (hp j) (e j)
  have yp := y_nonneg (hp j).one_lt (some (e j))
  have pp : (1:ℚ)<p i := by exact_mod_cast (hp i).one_lt
  have ht : (2:ℚ)*p i≤e j := by exact_mod_cast high
  have cap : yy*((p i:ℚ)-1)<xx := by
    have bound := mul_le_mul_of_nonneg_right yl (show 0≤(p i:ℚ)-1 by linarith)
    have dual := mul_nonneg yp (show 0≤(e j:ℚ)+1-2*((p i:ℚ)-1) by linarith only [ht])
    linarith only [yr,bound,dual,xl]
  have dec := y_strict (hp i).one_lt lt
  have old : normalized p e=xx*X (p i) (some (e i))+yy*Y (p i) (some (e i)) := by
    simpa [xx,yy] using update_value p e i (e i)
  rw [old,update_value]
  change xx*X _ _+yy*Y _ _ < xx*X _ _+yy*Y _ _
  unfold X
  have positive := mul_pos (sub_pos.mpr cap) (sub_pos.mpr dec)
  apply sub_pos.mp
  have difference (a b : ℚ) :
      (xx*(1+(1-b)/((p i:ℚ)-1))+yy*b) - (xx*(1+(1-a)/((p i:ℚ)-1))+yy*a) =
      ((xx-yy*((p i:ℚ)-1))*(a-b))/((p i:ℚ)-1) := by
    field_simp [sub_ne_zero.mpr pp.ne']; ring
  rw [difference]
  exact div_pos positive (by linarith)

theorem nondecrease (p : ι → ℕ) (hp : ∀ i,Nat.Prime (p i)) {e f : ι → ℕ}
    (ef : e≤f) (witness : ∀ i,e i<f i → ∃ j,j≠i ∧ 2*p i≤e j) :
    normalized p e≤normalized p f := by
  let mix (s : Finset ι) (i : ι) := if i∈s then f i else e i
  have h (s : Finset ι) : normalized p e≤normalized p (mix s) := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s his ih =>
      have update : mix (insert i s)=Function.update (mix s) i (f i) := by
        funext j
        by_cases ji : j=i <;> simp [mix,ji]
      rw [update]
      have old : mix s i=e i := by simp [mix,his]
      rcases (ef i).eq_or_lt with same|lt
      · simpa [←same,←old] using ih
      · obtain ⟨j,ij,high⟩ := witness i lt
        have hj : e j ≤ mix s j := by by_cases js : j∈s <;> simp [mix,js,ef _]
        exact ih.trans (upward p hp (mix s) ij (high.trans hj) (old ▸ lt)).le
  simpa [mix] using h univ

theorem strict_of_changes (p : ι → ℕ) (hp : ∀ i,Nat.Prime (p i)) {e f : ι → ℕ}
    (ef : e≤f) {i : ι} (lt : e i<f i) (witness : ∀ i,e i<f i → ∃ j,j≠i ∧ 2*p i≤e j) :
    normalized p e<normalized p f := by
  let g := Function.update e i (f i)
  have eg (j : ι) : e j≤g j := by by_cases ji : j=i <;> simp [g,ji,ef _]
  have gf : g≤f := by intro j; by_cases ji : j=i <;> simp [g,ji,ef _]
  obtain ⟨j,ij,high⟩ := witness i lt
  refine (upward p hp e ij high lt).trans_le (nondecrease p hp (e:=g) gf ?_)
  intro l hl
  obtain ⟨r,rl,hr⟩ := witness l ((eg l).trans_lt hl)
  exact ⟨r,rl,hr.trans (eg r)⟩

end OMA.CapOrder245212

end

section

/- A computable finite search at each dyadic exponent for two unrestricted
odd primes. No divisor-count or exponent pattern has to be fixed. -/
namespace OMA.PairHeight245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.OddFaces245212
open scoped ArithmeticFunction.sigma
open OMA.FixedExponents245212 (y_pos)

theorem scaledX (p : ℕ) (hp : 1<p) (e : Option ℕ) :
    X p e*((p-1:ℕ):ℚ)=(p:ℚ)-Y p e := by
  have pp : (1:ℚ)<p := by exact_mod_cast hp
  rw [Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
  unfold X; field_simp [show (p:ℚ)-1≠0 by linarith]; ring

def T (k : ℕ) := (k+1)*2^k
def Q (k : ℕ) := 2*T k*(6*T k+1)+1
def E (k : ℕ) := 8*T k*Q k

private theorem small_first {A T u v p q : ℕ} (a : A<2*T) (pv : p=u+1) (qv : q=v+1)
    (uv : u≤v) (vp : 0<v) (cap : 2*T*u*v < A*p*q) : p≤6*T+1 := by
  have diff : (A+1)*u*v≤2*T*u*v :=
    Nat.mul_le_mul_right v (Nat.mul_le_mul_right u a)
  have extra : A*(u+v+1)≤(2*T)*(3*v) := Nat.mul_le_mul a.le (by omega)
  have bound : u*v≤(6*T)*v := by
    rw [pv,qv] at cap
    nlinarith only [cap,diff,extra]
  exact pv ▸ (Nat.add_le_add_right (Nat.le_of_mul_le_mul_right bound vp) 1)

private theorem small_second {A T u v p q : ℕ} (a : A<2*T) (qv : q=v+1)
    (cap : 2*T*u*v<A*p*q) (under : A*p<2*T*u) : q≤2*T*p+1 := by
  have scaled : (A*p+1)*v≤2*T*u*v := Nat.mul_le_mul_right v under
  have above := Nat.mul_le_mul_right p a.le
  rw [qv] at cap ⊢
  nlinarith only [cap,scaled,above]

theorem small_exp {A T u v p q e f : ℕ} (up : 0<u) (vp : 0<v)
    (hp : p.Prime) (hq : q.Prime) (big : 2*T*u*v<A*p*q)
    (uv : X p (some e)*((u:ℕ):ℚ)=(p:ℚ)-Y p (some e))
    (vv : X q (some f)*((v:ℕ):ℚ)=(q:ℚ)-Y q (some f))
    (strict : (A:ℚ)*(X p (some e)*X q (some f))<2*(T:ℚ)) :
    min e f+1≤2*A*(p+q) := by
  let y:=Y p (some e)
  let z:=Y q (some f)
  have y0 : 0≤y := y_nonneg hp.one_lt _
  have z0 : 0≤z := y_nonneg hq.one_lt _
  have ad : (0:ℚ)≤A := Nat.cast_nonneg _
  have gap : (2:ℚ)*T*u*v+1≤A*p*q := by exact_mod_cast big
  have den : (0:ℚ)<u*v := mul_pos (by exact_mod_cast up) (by exact_mod_cast vp)
  have scaled := mul_lt_mul_of_pos_right strict den
  have prodid := congrArg₂ (·*·) uv vv
  change X p (some e)*u*(X q (some f)*v)=((p:ℚ)-y)*((q:ℚ)-z) at prodid
  have lo : (1:ℚ)≤A*(p*z+q*y) := by
    nlinarith only [gap,scaled,congrArg ((A:ℚ)*·) prodid,mul_nonneg ad (mul_nonneg y0 z0)]
  let m := min e f+1
  have mb (a : ℕ) (h : min e f≤a) : (m:ℚ)≤(a:ℚ)+1 := by exact_mod_cast Nat.succ_le_succ h
  have ym := (mul_le_mul_of_nonneg_left (mb e (min_le_left ..)) y0).trans_lt (OMA.CapOrder245212.y_short hp e)
  have zm := (mul_le_mul_of_nonneg_left (mb f (min_le_right ..)) z0).trans_lt (OMA.CapOrder245212.y_short hq f)
  have hi := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left zm.le (Nat.cast_nonneg p : (0:ℚ)≤p))
    (mul_le_mul_of_nonneg_left ym.le (Nat.cast_nonneg q : (0:ℚ)≤q))) ad
  have low := mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg m : (0:ℚ) ≤ m)
  exact_mod_cast (show (m:ℚ)≤2*A*((p:ℚ)+q) by nlinarith only [low,hi])

private theorem one_exp {A T p e u : ℕ} (hp : p.Prime) (up : 0<u)
    (big : 2*T*u<A*p) (strict : (A:ℚ)*X p (some e)<2*(T:ℚ))
    (xy : X p (some e)*(u:ℚ)=(p:ℚ)-Y p (some e)) : e+1≤2*A := by
  have gap : (2:ℚ)*T*u+1≤A*p := by exact_mod_cast big
  have bound := mul_lt_mul_of_pos_right strict (show (0:ℚ)<u by exact_mod_cast up)
  have cost : 1≤(A:ℚ)*Y p (some e) := by nlinarith only [gap,bound,congrArg ((A:ℚ)*·) xy]
  have low := mul_le_mul_of_nonneg_right cost (show (0:ℚ)≤e+1 by positivity)
  have high := mul_le_mul_of_nonneg_left (OMA.CapOrder245212.y_short hp e).le (Nat.cast_nonneg A : (0:ℚ)≤A)
  exact_mod_cast (show (e:ℚ)+1≤2*A by nlinarith only [low,high])

/-- On two odd primes one of the primes and its exponent are simultaneously
bounded by explicit functions of the dyadic exponent alone. -/
theorem atom {k p q e f : ℕ} (hp : p.Prime) (hq : q.Prime) (po : 2<p) (pq : p<q) (ep : 0<e)
    (eq : OeisA245212.a (2^k*p^e*q^f)=(σ 1 (2^k*p^e*q^f):ℤ)) :
    (p≤Q k ∧ e≤E k) ∨ (q≤Q k ∧ f≤E k) := by
  let A := W (2^k)
  let t := T k
  let u := p-1
  let v := q-1
  have tpos : 0<t := by dsimp [t,T]; positivity
  have pr : p=u+1 := by dsimp [u]; omega
  have qr : q=v+1 := by dsimp [v]; omega
  have up : 0<u := by omega
  have vp : 0<v := by omega
  have uv : u≤v := by omega
  have coeff : X 2 (some k)*(t:ℚ)=A := by
    simpa [t,T,A] using x_factor prime_two k
  have raw := OMA.DyadicEuler245212.pair_norm k p q e f hp hq po pq eq
  have ypos := mul_pos (OMA.FixedExponents245212.y_pos prime_two k)
    (mul_pos (OMA.FixedExponents245212.y_pos hp e) (OMA.FixedExponents245212.y_pos hq f))
  have score : X 2 (some k)*(X p (some e)*X q (some f))<2 := by linarith only [raw,ypos]
  have strict : (A:ℚ)*(X p (some e)*X q (some f))<2*(t:ℚ) := by
    calc
      _ = (X 2 (some k)*(X p (some e)*X q (some f)))*t := by rw [←coeff]; ring
      _ < _ := mul_lt_mul_of_pos_right score (by exact_mod_cast tpos)
  have cd : X 2 (some k)+Y 2 (some k)=2 := by simp only [X]; norm_num; ring
  have cost : X 2 (some k)<2 := by linarith only [cd,OMA.FixedExponents245212.y_pos prime_two k]
  have a : A<2*t := by
    exact_mod_cast (show (A:ℚ)<2*(t:ℚ) by rw [←coeff]; gcongr)
  have pu : limitX p*(u:ℚ)=p := by simpa [limitX,u,Y] using scaledX p hp.one_lt none
  have qv : limitX q*(v:ℚ)=q := by simpa [limitX,v,Y] using scaledX q hq.one_lt none
  have needed := OMA.DyadicEuler245212.pair_cap k p q e f hp hq po pq ep eq
  have cap : 2*t*u*v≤A*p*q := by
    have eqprod : X 2 (some k)*(limitX p*limitX q)*(t*u*v:ℚ)=A*p*q := by
      rw [←coeff,←pu,←qv]; ring
    have compare := mul_le_mul_of_nonneg_right needed (show 0≤(t:ℚ)*u*v by positivity)
    rw [eqprod] at compare
    exact_mod_cast (show (2:ℚ)*t*u*v≤A*p*q by linarith only [compare])
  have oddA : Odd A := OMA.DyadicPower245212.dyadic_odd k
  have oddP := hp.odd_of_ne_two (by omega)
  have oddQ := hq.odd_of_ne_two (by omega)
  have big : 2*t*u*v<A*p*q := cap.lt_of_ne (by
    intro h
    have ev : Even (2*t*u*v) := (((even_two.mul_right t).mul_right u).mul_right v)
    exact Nat.not_even_iff_odd.mpr ((oddA.mul oddP).mul oddQ) (h ▸ ev))
  have pBound := small_first a pr qr uv vp big
  have pqmax : p≤Q k := by unfold Q; change p≤2*t*(6*t+1)+1; nlinarith only [pBound,tpos]
  by_cases under : A*p<2*t*u
  · have qBound := (small_second a qr big under).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ pBound) 1)
    change q≤Q k at qBound
    have degree := small_exp up vp hp hq big (scaledX p hp.one_lt _) (scaledX q hq.one_lt _) strict
    have total : 2*A*(p+q)≤E k := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul_left 2 a.le) (Nat.add_le_add pqmax qBound)
      unfold E; change _≤8*t*Q k; nlinarith only [h]
    rcases le_total e f with h|h
    · rw [min_eq_left h] at degree; exact Or.inl ⟨pqmax,(Nat.le_succ e).trans (degree.trans total)⟩
    · rw [min_eq_right h] at degree; exact Or.inr ⟨qBound,(Nat.le_succ f).trans (degree.trans total)⟩
  · have above : 2*t*u<A*p := lt_of_le_of_ne (by omega) (by
      intro h; exact Nat.not_even_iff_odd.mpr (oddA.mul oddP) (h ▸ ((even_two.mul_right t).mul_right u)))
    have xq : 1≤X q (some f) := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (y_one hq.one_lt _))
      (sub_nonneg.mpr (by exact_mod_cast hq.one_le)))
    have single := (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (x_nonneg hp.one_lt _) xq)
      (Nat.cast_nonneg A : (0:ℚ)≤A)).trans_lt strict
    have degree := one_exp hp up above single (scaledX p hp.one_lt _)
    have total : 2*A≤E k := by
      have one : 1≤Q k := by unfold Q; omega
      have h := Nat.mul_le_mul (Nat.mul_le_mul_left 2 a.le) one
      unfold E; change _≤8*t*Q k; nlinarith only [h]
    exact Or.inl ⟨pqmax,(Nat.le_succ e).trans (degree.trans total)⟩


theorem last_square {h q f : ℕ} (hh : 0<h) (hq : q.Prime) (qo : q≠2)
    (cop : h.Coprime q) (positive : 0<f)
    (eq : OeisA245212.a (h*q^f)=(σ 1 (h*q^f):ℤ)) : q^f≤(W h+σ 1 h)^2 := by
  let A := W h
  let S := σ 1 h
  have dv := OMA.OddCofactor245212.last_dvd hh hq cop positive eq
  have sp : 0<S := sigma_pos 1 h hh.ne'
  have small : q≤A+S := Nat.le_of_dvd (by omega) dv
  have pow := OMA.PrimePowerDiv245212.cofactor_bound hh hq qo cop f eq
  have bound : ((A:ℤ)-((q:ℤ)-1)*(S:ℤ)).natAbs≤q*(A+S) := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]; push_cast
    have q1 : (1:ℤ)≤q := by exact_mod_cast hq.one_le
    apply abs_le.mpr
    constructor <;> nlinarith only [Int.natCast_nonneg A,Int.natCast_nonneg S,
      mul_nonneg (sub_nonneg.mpr q1) (Int.natCast_nonneg A),
      mul_nonneg (sub_nonneg.mpr q1) (Int.natCast_nonneg S)]
  exact (pow.trans bound).trans (by simpa only [sq] using Nat.mul_le_mul_right (A+S) small)

def Box (k p q e f : ℕ) := p≤Q k ∧ e≤E k ∧
  q^f≤(W (2^k*p^e)+σ 1 (2^k*p^e))^2

theorem box {k p q e f : ℕ} (hp : p.Prime) (hq : q.Prime) (po : 2<p) (pq : p<q)
    (ep : 0<e) (fp : 0<f) (eq : OeisA245212.a (2^k*p^e*q^f)=(σ 1 (2^k*p^e*q^f):ℤ)) :
    Box k p q e f ∨ Box k q p f e := by
  have last {r s i j : ℕ} (rp : r.Prime) (sp : s.Prime) (so : 2<s) (ne : r≠s) (jp : 0<j)
      (bal : OeisA245212.a (2^k*r^i*s^j)=(σ 1 (2^k*r^i*s^j):ℤ)) :
      s^j≤(W (2^k*r^i)+σ 1 (2^k*r^i))^2 := by
    have cop : (2^k*r^i).Coprime s := (((Nat.coprime_primes prime_two sp).mpr (by omega)).pow_left k).mul_left
      (((Nat.coprime_primes rp sp).mpr ne).pow_left i)
    exact last_square (by have := rp.pos; positivity) sp (by omega) cop jp bal
  obtain ⟨pB,eB⟩|⟨qB,fB⟩ := atom hp hq po pq ep eq
  · exact Or.inl ⟨pB,eB,last hp hq (po.trans pq) pq.ne fp eq⟩
  · exact Or.inr ⟨qB,fB,last hq hp po pq.ne' ep (by simpa only [mul_right_comm (2^k)] using eq)⟩


private theorem count_le (h : ℕ) : h.divisors.card≤h := by
  have inc : h.divisors⊆Icc 1 h := by
    intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd (Nat.pos_of_ne_zero (mem_divisors.mp hd).2)
      (dvd_of_mem_divisors hd)⟩
  simpa using Finset.card_le_card inc

theorem moment_bound {h : ℕ} (hh : 0<h) : W h+σ 1 h≤2*h^3 := by
  have w : W h≤h^3 := by
    rw [w_apply]
    calc
      _ ≤ ∑ _d∈h.divisors,(h^2 : ℕ) := sum_le_sum fun d hd => by
        have db := Nat.le_of_dvd hh (dvd_of_mem_divisors hd)
        simpa [sq] using Nat.mul_le_mul db ((count_le d).trans db)
      _ ≤ h^3 := by
        simp only [sum_const,nsmul_eq_mul, Nat.cast_id]
        simpa only [show h^3=h*h^2 by ring] using Nat.mul_le_mul_right (h^2) (count_le h)
  have s : σ 1 h≤h^2 := by
    rw [sigma_one_apply]
    calc
      _ ≤ ∑ _d∈h.divisors,h := sum_le_sum fun _ hd => Nat.le_of_dvd hh (dvd_of_mem_divisors hd)
      _ ≤ h^2 := by simpa [sq] using Nat.mul_le_mul_right h (count_le h)
  have h23 : h^2≤h^3 := Nat.pow_le_pow_right hh (by decide)
  omega

def coreBound (k : ℕ) := 2^k*(Q k)^(E k)
def height (k : ℕ) := 4*(coreBound k)^7

private theorem combine {h v B : ℕ} (pos : 0<h) (small : h≤B) (large : v≤(W h+σ 1 h)^2) :
    h*v≤4*B^7 := by
  have vBound := large.trans (Nat.pow_le_pow_left (moment_bound pos) 2)
  calc
    _ ≤ h*((2*h^3)^2) := Nat.mul_le_mul_left _ vBound
    _ = 4*h^7 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 7)

private theorem height_of_box {k p q e f : ℕ} (hp : p.Prime) (b : Box k p q e f) :
    2^k*p^e*q^f≤height k := by
  obtain ⟨pq,eb,qf⟩ := b
  have qpos : 0<Q k := by unfold Q; omega
  have small : p^e≤(Q k)^(E k) := (Nat.pow_le_pow_left pq e).trans (Nat.pow_le_pow_right qpos eb)
  exact combine (by have := hp.pos; positivity) (Nat.mul_le_mul_left (2^k) small) qf

/-- Every solution with at most two distinct odd primes lies below an
explicit height depending on the dyadic exponent alone. -/
theorem bounded {k m : ℕ} (om : Odd m) (hm : 1 < m) (rank : m.primeFactors.card≤2)
    (eq : OeisA245212.a (2^k*m)=(σ 1 (2^k*m):ℤ)) : 2^k*m≤height k := by
  classical
  have props {p : ℕ} (mem : p ∈ m.primeFactors) : p.Prime ∧ 2 < p ∧ 0 < m.factorization p := by
    have pr := Nat.prime_of_mem_primeFactors mem
    have dv := Nat.dvd_of_mem_primeFactors mem
    have od := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr om).of_dvd_right dv)
    have ne : p≠2 := by rintro rfl; exact (by decide : ¬Odd 2) od
    exact ⟨pr,lt_of_le_of_ne pr.two_le ne.symm,pr.factorization_pos_of_dvd om.pos.ne' dv⟩
  have repr := Nat.prod_primeFactors_pow_factorization om.pos.ne'
  by_cases two : m.primeFactors.card=2
  · obtain ⟨p,q,diff,s⟩ := card_eq_two.mp two
    obtain ⟨hp,po,ep⟩ := props (p:=p) (by simp [s])
    obtain ⟨hq,qo,fp⟩ := props (p:=q) (by simp [s])
    rw [s,prod_insert (by simpa using diff),prod_singleton] at repr
    have target := congrArg (2^k*·) repr
    rw [←mul_assoc] at target
    rw [target] at eq ⊢
    rcases lt_or_gt_of_ne diff with pq|qp
    · rcases box hp hq po pq ep fp eq with b|b
      · exact height_of_box hp b
      · simpa only [mul_right_comm (2^k)] using height_of_box hq b
    · rw [mul_right_comm (2^k)] at eq ⊢
      rcases box hq hp qo qp fp ep eq with b|b
      · exact height_of_box hq b
      · simpa only [mul_right_comm (2^k)] using height_of_box hp b
  · have nonempty := Nat.nonempty_primeFactors.mpr hm
    have card := Finset.card_pos.mpr nonempty
    obtain ⟨p,s⟩ := card_eq_one.mp (show m.primeFactors.card=1 by omega)
    obtain ⟨hp,po,ep⟩ := props (p:=p) (by simp [s])
    rw [s,prod_singleton] at repr
    have target := congrArg (2^k*·) repr
    rw [target] at eq ⊢
    have cop := ((Nat.coprime_primes prime_two hp).mpr (by omega)).pow_left k
    have pB := last_square (by positivity) hp (by omega) cop ep eq
    have small : 2^k≤coreBound k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by unfold Q; omega))
    exact combine (by positivity) small pB

end OMA.PairHeight245212

end

section

/- Effective recovery of the only possible last prime from its cofactor
and exponent, by bounding the lower digits in the divisor identity. -/
namespace OMA.LastDigit245212
open Finset ArithmeticFunction OMA.Smooth245212 OMA.Abundance245212
open scoped ArithmeticFunction.sigma

def digitSum (p A S e : ℕ) := ∑ j∈range e,p^j*(A*(j+1)+S)
def denom (A S T d : ℕ) := 2*T*(d+1)-(A*(d+1)+S)

private theorem digit_pos {p A S d : ℕ} (hs : 0<S) (hd : 0<d) :
    0<digitSum p A S d := by
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨0,mem_range.mpr hd,by simpa using (show 0<A+S by omega)⟩

theorem geom (p e : ℕ) (hp : 1≤p) :
    (∑ j∈range e,p^j)*(p-1)+1=p^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ,add_mul,pow_succ]
    have v := congrArg (fun x : ℕ => p^e*x) (Nat.sub_add_cancel hp)
    simp only [Nat.mul_add,Nat.mul_one] at v
    nlinarith only [ih,v]

theorem digits {p A S T d : ℕ} (hp : 1<p) (hs : 0<S) (hd : 0<d)
    (eq : digitSum p A S (d+1)=p^d*(2*T*(d+1))) :
    0<denom A S T d ∧ denom A S T d*(p-1)<A*d+S ∧ A*d+S≤denom A S T d*p ∧
      (1<d → A*d+S<denom A S T d*p) := by
  have dp := digit_pos (p:=p) (A:=A) hs hd
  have h := eq
  rw [digitSum,sum_range_succ,←digitSum] at h
  have co : A*(d+1)+S<2*T*(d+1) := by
    by_contra! v
    have := Nat.mul_le_mul_left (p^d) v
    omega
  have cut := Nat.sub_add_cancel co.le
  change denom A S T d+_= _ at cut
  have rest : digitSum p A S d=p^d*denom A S T d := by
    rw [←cut] at h
    rw [Nat.mul_add (p^d) (denom A S T d)] at h
    exact Nat.add_right_cancel h
  have ppos : 0<p^d := by positivity
  have up : digitSum p A S d ≤ (∑ j∈range d,p^j)*(A*d+S) := by
    rw [sum_mul]
    exact sum_le_sum (fun j hj => Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left A (mem_range.mp hj)) S))
  have sm := Nat.mul_le_mul_right (p-1) up
  have strict : denom A S T d*(p-1)<A*d+S := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p^d)
    calc
      p^d*(denom A S T d*(p-1)) = digitSum p A S d*(p-1) := by rw [rest,mul_assoc]
      _ ≤ ((∑ j∈range d,p^j)*(p-1))*(A*d+S) := by simpa only [mul_right_comm] using sm
      _ < p^d*(A*d+S) := Nat.mul_lt_mul_of_pos_right (by have := geom p d hp.le; omega) (by omega)
  refine ⟨Nat.sub_pos_of_lt co,strict,?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [digitSum,sum_range_succ,←digitSum,pow_succ,mul_assoc] at rest
  have v : (A*(k+1)+S)*p^k ≤ (denom A S T (k+1)*p)*p^k := by
    nlinarith only [rest, Nat.zero_le (digitSum p A S k)]
  have pk : 0<p^k := by positivity
  exact ⟨(le_of_mul_le_mul_right v pk), fun hk =>
    (lt_of_mul_lt_mul_right (by nlinarith only [rest, digit_pos (p:=p) (A:=A) hs (by omega : 0<k)] :
      (A*(k+1)+S)*p^k < (denom A S T (k+1)*p)*p^k) (Nat.zero_le _))⟩

theorem balance_digits {p m d : ℕ} (hm : 0 < m) (hp : Nat.Prime p) (cop : m.Coprime p) (hd : 0<d)
    (eq : OeisA245212.a (m*p^d)=(σ 1 (m*p^d):ℤ)) :
    let A := W m; let S := σ 1 m; let T := m*(σ 0 m);
    0<denom A S T d ∧ denom A S T d*(p-1)<A*d+S ∧ A*d+S≤denom A S T d*p ∧
      (1<d → A*d+S<denom A S T d*p) := by
  have b := balance (mul_ne_zero hm.ne' (pow_ne_zero _ hp.ne_zero)) eq
  have c := cop.pow_right d
  rw [w_mult.map_mul_of_coprime c,isMultiplicative_sigma.map_mul_of_coprime c,
    isMultiplicative_sigma.map_mul_of_coprime c,w_pow hp,sigma_one_apply_prime_pow hp,
    sigma_zero_apply_prime_pow hp] at b
  have spos : 0<σ 1 m := by
    rw [sigma_one_apply]
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨1,Nat.one_mem_divisors.mpr hm.ne',by decide⟩
  apply digits hp.one_lt spos hd
  unfold digitSum
  simp_rw [show ∀ j:ℕ,p^j*(W m*(j+1)+σ 1 m)=W m*(p^j*(j+1))+σ 1 m*p^j by intro j; ring]
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using b

end OMA.LastDigit245212

end

section

namespace OMA.Large245212
open OMA.Smooth245212 OMA.LastDigit245212 Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma Function


def tax (p e : ℕ) := (e+1)*p^e
def sig (p e : ℕ) := (p^(e+1)-1)/(p-1)
def wt (p e : ℕ) := (p*tax p e-sig p e)/(p-1)

theorem moments {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    sig p e=σ 1 (p^e) ∧ wt p e=W (p^e) := by
  have pp : 0<p-1 := by have := hp.one_lt; omega
  have s : sig p e=σ 1 (p^e) := by
    rw [sig,sigma_one_apply_prime_pow hp,←geom_sum_mul_of_one_le hp.pos (e+1),Nat.mul_div_cancel _ pp]
  refine ⟨s,?_⟩
  have w : (p-1)*W (p^e)+σ 1 (p^e)=p*tax p e := by
    clear s
    rw [w_pow hp,sigma_one_apply_prime_pow hp,tax]
    induction e with
    | zero => simp; omega
    | succ k ih =>
      rw [sum_range_succ _ (k+1),sum_range_succ _ (k+1),mul_add,pow_succ]
      have add := Nat.sub_add_cancel (show 1≤p from hp.pos)
      nlinarith only [ih,congrArg (fun z:ℕ => z*(p^k*p)*(k+2)) add]
  rw [wt,s,←w,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pp]



def candidate (A S T d : ℕ) := (A*d+S-1)/denom A S T d+1


theorem force {A S T d p : ℕ} (hs : 0<S) (hp : 1<p) (hD : 0<denom A S T d)
    (lo : denom A S T d*(p-1)<A*d+S) (hi : A*d+S≤denom A S T d*p) :
    candidate A S T d=p := by
  unfold candidate
  have low : p-1≤(A*d+S-1)/denom A S T d := (Nat.le_div_iff_mul_le hD).2 (by rw [mul_comm]; omega)
  have up : (A*d+S-1)/denom A S T d<p := (Nat.div_lt_iff_lt_mul hD).2
    (by rw [Nat.mul_comm p (denom A S T d)]; omega)
  omega


end OMA.Large245212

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

/- Recover the exponent of an odd prime power exactly from the prime
and its coprime cofactor in an A245212 solution. The previously known
uniqueness theorem does not provide this floor or its exact error. -/
namespace OMA.ReverseDigit245212
open OMA.Smooth245212 OMA.Abundance245212 OMA.Height245212
open scoped ArithmeticFunction.sigma

def numerator (p A S : ℚ) := p*((p-1)*S-A)
def denominator (p A T : ℚ) := (p-1)*(2*T*(p-1)-p*A)

private theorem y_closed {p : ℕ} (hp : 1<p) (e : ℕ) :
    Y p (some e)*(((e:ℚ)+1)*((p:ℚ)-1)*(p:ℚ)^(e+1)) =
      (p:ℚ)*((p:ℚ)^(e+1)-1) := by
  have hpp : (1:ℚ)<p := by exact_mod_cast hp
  rw [localY hp]
  simp only [yr,err,den,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    Nat.cast_sub (by omega : 1≤p),pow_succ (p:ℚ) e]
  field_simp [show (p:ℚ)-1≠0 by linarith,show (p:ℚ)≠0 by linarith,
    show (e:ℚ)+1≠0 by positivity]

/-- The signed identity is valid even when either coefficient vanishes. -/
theorem identity {p e : ℕ} (hp : 1<p) {A S T : ℚ}
    (balance : A*X p (some e)+S*Y p (some e)=2*T) :
    numerator p A S*((p:ℚ)^(e+1)-1)=denominator p A T*((e:ℚ)+1)*(p:ℚ)^(e+1) := by
  have hpp : (1:ℚ)<p := by exact_mod_cast hp
  unfold X at balance
  field_simp [(show (p:ℚ)-1≠0 by linarith)] at balance
  have y:=y_closed hp e
  unfold numerator denominator
  linear_combination (((e:ℚ)+1)*((p:ℚ)-1)*(p:ℚ)^(e+1))*balance -
    (((p:ℚ)-1)*S-A)*y

private theorem grows {p : ℕ} (hp : 3≤p) (e : ℕ) : e+2<p^(e+1) := by
  induction e with
  | zero => simpa using (show 2<p by omega)
  | succ e ih => rw [pow_succ p (e+1)];nlinarith

/-- For an odd prime the reverse base-p digit is an ordinary floor:
the signed ratio exceeds e+1 by exactly (e+1)/(p^(e+1)-1). -/
theorem recover {p m e : ℕ} (hm : 0 < m) (hp : p.Prime) (odd : p≠2) (cop : m.Coprime p)
    (eq : OeisA245212.a (m*p^e)=(σ 1 (m*p^e):ℤ)) :
    let C:=numerator p (W m) (σ 1 m)
    let D:=denominator p (W m) (m*(σ 0 m:ℚ))
    D≠0 ∧ C/D=((e:ℚ)+1)+((e:ℚ)+1)/((p:ℚ)^(e+1)-1) ∧
      ⌊C/D⌋=(e:ℤ)+1 := by
  let C:=numerator p (W m) (σ 1 m)
  let D:=denominator p (W m) (m*(σ 0 m:ℚ))
  have bal:=affine_of_eq hm.ne' hp (hp.coprime_iff_not_dvd.mp cop.symm) eq
  have exactId : C*((p:ℚ)^(e+1)-1)=D*((e:ℚ)+1)*(p:ℚ)^(e+1) :=
    identity hp.one_lt (by simpa only [mul_assoc] using bal)
  have nonzero:=OMA.PrimePowerDiv245212.nonzero hm hp odd cop e eq
  have nQ : (W m:ℚ)-((p:ℚ)-1)*(σ 1 m:ℚ)≠0 := by exact_mod_cast nonzero
  have cne : C≠0 := mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) (sub_ne_zero.mpr
    (sub_ne_zero.mp nQ).symm)
  have big0:=grows (p:=p) (by have:=hp.two_le;omega) e
  have big : (e:ℚ)+2 < (p:ℚ)^(e+1) := by exact_mod_cast big0
  have pos : 0<(p:ℚ)^(e+1)-1 := by linarith [Nat.cast_nonneg (α:=ℚ) e]
  have dne : D≠0 := by
    intro z;rw [z,zero_mul,zero_mul] at exactId
    exact (mul_ne_zero cne pos.ne') exactId
  have ratio : C/D=((e:ℚ)+1)+((e:ℚ)+1)/((p:ℚ)^(e+1)-1) := by
    field_simp [dne,pos.ne']
    linear_combination exactId
  refine ⟨dne,ratio,?_⟩
  change ⌊C/D⌋=_
  rw [ratio,Int.floor_eq_iff]
  push_cast
  have lo : 0≤((e:ℚ)+1)/((p:ℚ)^(e+1)-1) := div_nonneg (by positivity) pos.le
  have hi : ((e:ℚ)+1)/((p:ℚ)^(e+1)-1)<1 := (div_lt_one pos).mpr (by linarith)
  constructor <;> linarith

end OMA.ReverseDigit245212

end

section

/- Certify extensions of an arbitrary fixed cofactor without factoring its
divisor moments or iterating over prime bases. -/
namespace OMA.PairExtension245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.LastDigit245212 OMA.Large245212
open scoped ArithmeticFunction.sigma
open OMA.Large245212 (force)
open OMA.Large245212 (moments)

/-- Even when the last prime is unknown, its exponent needs at most a
logarithmic scan in the sizes of the two known cofactor moments. -/
theorem last_log_base {a q f b : ℕ} (ha : 0<a) (hq : q.Prime) (oq : q≠2) (cop : a.Coprime q)
    (base : 1<b) (below : b≤q)
    (pos : 0<f) (eq : OeisA245212.a (a*q^f)=(σ 1 (a*q^f):ℤ)) :
    f≤Nat.log b (W a+σ 1 a)+1 := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have raw := OMA.PrimePowerDiv245212.cofactor_bound ha hq oq cop (g+1) eq
  let A := W a
  let S := σ 1 a
  have q1 : (1:ℤ)≤q := by exact_mod_cast hq.one_le
  have absBound : ((A:ℤ)-((q:ℤ)-1)*(S:ℤ)).natAbs≤q*(A+S) := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]
    push_cast
    apply abs_le.mpr
    constructor <;> nlinarith only [Int.natCast_nonneg A,Int.natCast_nonneg S,
      mul_nonneg (sub_nonneg.mpr q1) (Int.natCast_nonneg A),
      mul_nonneg (sub_nonneg.mpr q1) (Int.natCast_nonneg S)]
  have power := raw.trans absBound
  change q^(g+1)≤q*(A+S) at power
  rw [pow_succ'] at power
  have small := (Nat.pow_le_pow_left below g).trans (Nat.le_of_mul_le_mul_left power hq.pos)
  have sz : 0<S := sigma_pos 1 a ha.ne'
  exact Nat.add_le_add_right ((Nat.le_log_iff_pow_le base (by omega)).mpr small) 1

theorem last_log {a q f : ℕ} (ha : 0<a) (hq : q.Prime) (oq : q≠2) (cop : a.Coprime q)
    (pos : 0<f) (eq : OeisA245212.a (a*q^f)=(σ 1 (a*q^f):ℤ)) :
    f≤(W a+σ 1 a).log2+1 := by
  rw [Nat.log2_eq_log_two]
  exact last_log_base ha hq oq cop (by decide) hq.two_le pos eq

/-- The leading digit forces a large last prime when the cofactor's
weighted moment is close to twice its weighted divisor count. -/
def lowerBase (R A T : ℕ) := max 2 (max R (A/(2*(2*T-A))))

theorem lowerBase_le {R A S T q f : ℕ} (q2 : 2≤q) (rq : R≤q) (fp : 0<f)
    (pos : 0<denom A S T f) (digit : A*f+S≤denom A S T f*q) : lowerBase R A T≤q := by
  have a : A<2*T := by
    by_contra! le
    have ge := Nat.mul_le_mul_right (f+1) le
    unfold denom at pos; omega
  have gd : 0<2*T-A := Nat.sub_pos_of_lt a
  have cap : denom A S T f≤(2*T-A)*(f+1) := by
    rw [Nat.sub_mul]; unfold denom; omega
  have two : (2*T-A)*(f+1)≤(2*T-A)*(2*f) := Nat.mul_le_mul_left _ (by omega)
  have lim := digit.trans (Nat.mul_le_mul_right q (cap.trans two))
  have val : A*f≤(2*(2*T-A)*q)*f := by nlinarith only [lim,Nat.zero_le S]
  have num := Nat.le_of_mul_le_mul_right val fp
  have le : A/(2*(2*T-A))≤q := by
    exact (Nat.div_le_div_right num).trans_eq (by rw [Nat.mul_comm (2*_) q,Nat.mul_div_cancel _ (by omega)])
  exact max_le q2 (max_le rq le)

def permitted (A S T q f : ℕ) : Bool :=
  decide (q∣A+S) && decide (A*wt q f+S*sig q f=2*T*OMA.Large245212.tax q f)

theorem fit {a q f : ℕ} (ha : 0<a) (hq : q.Prime) (cop : a.Coprime q)
    (hf : 0<f) (eq : OeisA245212.a (a*q^f)=(σ 1 (a*q^f):ℤ)) :
    permitted (W a) (σ 1 a) (a*(σ 0 a)) q f=true := by
  obtain ⟨ss,ww⟩ := OMA.Large245212.moments hq f
  have b := OMA.Abundance245212.balance (mul_ne_zero ha.ne' (pow_ne_zero _ hq.ne_zero)) eq
  have cf := cop.pow_right f
  rw [w_mult.map_mul_of_coprime cf,isMultiplicative_sigma.map_mul_of_coprime cf,
    isMultiplicative_sigma.map_mul_of_coprime cf,sigma_zero_apply_prime_pow hq] at b
  simp only [permitted,Bool.and_eq_true,decide_eq_true_eq,ss,ww,OMA.Large245212.tax]
  exact ⟨OMA.OddCofactor245212.last_dvd ha hq cop hf eq,by linear_combination b⟩

def free (R A S T : ℕ) : Bool := (List.range (Nat.log (lowerBase R A T) (A+S)+1)).all fun i =>
  let f := i+1
  let q := candidate A S T f
  decide (denom A S T f=0 ∨ q<R) || !permitted A S T q f

theorem free_sound {a q f R : ℕ} (ha : 0<a) (hq : q.Prime) (oq : q≠2) (cop : a.Coprime q)
    (hf : 0<f) (lo : R≤q) (check : free R (W a) (σ 1 a) (a*(σ 0 a))=true) :
    OeisA245212.a (a*q^f)≠(σ 1 (a*q^f):ℤ) := by
  intro eq
  obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  obtain ⟨pos,low,high,_⟩ := balance_digits ha hq cop hf eq
  have base := lowerBase_le hq.two_le lo hf pos high
  have limit := last_log_base (b:=lowerBase R (W a) (a*(σ 0 a))) ha hq oq cop
    (lt_of_lt_of_le (by decide : 1<2) (le_max_left _ _)) base hf eq
  have val := OMA.Large245212.force (sigma_pos 1 a ha.ne') hq.one_lt pos low high
  have h := List.all_eq_true.mp check g (List.mem_range.mpr (by omega))
  simp [val,pos.ne',Nat.not_lt_of_ge lo,fit ha hq cop hf eq] at h

def known (A S T q : ℕ) : Bool :=
  let C := OMA.ReverseDigit245212.numerator q A S
  let D := OMA.ReverseDigit245212.denominator q A T
  if ¬q∣A+S ∨ D=0 then true else
    let f := (⌊C/D⌋-1).toNat
    Bool.not (permitted A S T q f)

theorem known_sound {a q f : ℕ} (ha : 0<a) (hq : q.Prime) (oq : q≠2) (cop : a.Coprime q)
    (hf : 0<f) (check : known (W a) (σ 1 a) (a*(σ 0 a)) q=true) :
    OeisA245212.a (a*q^f)≠(σ 1 (a*q^f):ℤ) := by
  intro eq
  obtain ⟨nz,_,recover⟩ := OMA.ReverseDigit245212.recover ha hq oq cop eq
  have dv := OMA.OddCofactor245212.last_dvd ha hq cop hf eq
  simp only [known,Nat.cast_mul] at check
  simp [dv,nz,recover,fit ha hq cop hf eq] at check

end OMA.PairExtension245212

end

section

/- Euler bounds and exact reconstruction for a fixed cofactor followed
by two odd prime powers. Neither odd exponent is prescribed. -/
namespace OMA.CofactorEulerPair245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.OddFaces245212
open scoped ArithmeticFunction.sigma
open OMA.OddFaces245212 (envelope)
open OMA.FixedExponents245212 (y_pos)
open OMA.PairHeight245212 (scaledX)
open OMA.PairHeight245212 (small_exp)
open OMA.Large245212 (moments)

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

theorem cap {p q a d : ℕ} {A S H : ℚ} (hp : 1<p) (hq : 1<q) (pos : 0<a)
    (wp : 0≤A) (sub : A+S≤H)
    (bal : A*(X p (some a)*X q (some d))+S*(Y p (some a)*Y q (some d))=H) :
    H≤A*(limitX p*limitX q) := by
  let t:=Y p (some a)*Y q (some d)
  let C:=limitX p*limitX q
  have y0 : 0≤t := mul_nonneg (y_nonneg hp _) (y_nonneg hq _)
  have y1 : t<1 := by
    have z := OMA.Abundance245212.y_strict hp pos
    exact (mul_le_of_le_one_right (y_nonneg hp _) (y_one hq _)).trans_lt (by simpa [y_avg hp] using z)
  have env := OMA.OddFaces245212.envelope univ (![p,q]:Fin 2→ℕ) ![a,d]
    (by intro i;fin_cases i <;> assumption)
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] at env
  change _≤t+(1-t)*C at env
  change A*_+S*t=H at bal
  change H≤A*C
  by_contra! low
  nlinarith only [bal,mul_le_mul_of_nonneg_left env wp,
    mul_le_mul_of_nonneg_right sub y0,mul_pos (sub_pos.mpr y1) (sub_pos.mpr low)]

/-- Positive Euler excess bounds the smaller exponent. Only the sign is
needed here, so a single table covers every fixed pair of prime bases. -/
theorem short {h p q a d : ℕ} (hp : p.Prime) (hq : q.Prime) (hh : 0<h)
    (excess : 2*(h*σ 0 h)*(p-1)*(q-1)<W h*p*q)
    (bal : (W h:ℚ)*(X p (some a)*X q (some d))+(σ 1 h:ℚ)*(Y p (some a)*Y q (some d))=
      2*(h*σ 0 h:ℕ)) : min a d+1≤2*W h*(p+q) := by
  have s : (0:ℚ)<(σ 1 h:ℕ) := by exact_mod_cast sigma_pos 1 h hh.ne'
  have strict := mul_pos s (mul_pos (OMA.FixedExponents245212.y_pos hp a) (OMA.FixedExponents245212.y_pos hq d))
  exact OMA.PairHeight245212.small_exp (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_pos_of_lt hq.one_lt)
    hp hq excess (OMA.PairHeight245212.scaledX p hp.one_lt _) (OMA.PairHeight245212.scaledX q hq.one_lt _)
    (by linarith only [strict,bal])

def row (A S T p q e : ℕ) := OMA.PairExtension245212.known
  (A*OMA.Large245212.wt p e) (S*OMA.Large245212.sig p e) (T*OMA.Large245212.tax p e) q

theorem row_sound {h p q e f : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime) (oq : q≠2)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p≠q) (fp : 0<f)
    (check : row (W h) (σ 1 h) (h*σ 0 h) p q e=true) :
    OeisA245212.a (h*p^e*q^f)≠(σ 1 (h*p^e*q^f):ℤ) := by
  have c := cp.pow_right e
  obtain ⟨sg,wt⟩:=OMA.Large245212.moments hp e
  have pp:=hp.pos
  apply OMA.PairExtension245212.known_sound (by positivity) hq oq
    (cq.mul_left (((Nat.coprime_primes hp hq).mpr pq).pow_left e)) fp
  rw [w_mult.map_mul_of_coprime c,isMultiplicative_sigma.map_mul_of_coprime c,
    isMultiplicative_sigma.map_mul_of_coprime c,sigma_zero_apply_prime_pow hp]
  simpa only [row,wt,sg,OMA.Large245212.tax,mul_assoc,mul_comm,mul_left_comm] using check

def table (A S T p q E : ℕ) := (List.range E).all fun i => row A S T p q (i+1)

theorem table_sound {h p q a d E : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (op : p≠2) (oq : q≠2) (cp : h.Coprime p) (cq : h.Coprime q) (pq : p≠q)
    (ap : 0<a) (dp : 0<d) (small : min a d≤E)
    (left : table (W h) (σ 1 h) (h*σ 0 h) p q E=true)
    (right : table (W h) (σ 1 h) (h*σ 0 h) q p E=true) :
    OeisA245212.a (h*p^a*q^d)≠(σ 1 (h*p^a*q^d):ℤ) := by
  by_cases order : a≤d
  · rw [min_eq_left order] at small
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ap.ne'
    exact row_sound hh hp hq oq cp cq pq dp (List.all_eq_true.mp left j (List.mem_range.mpr (by omega)))
  · rw [min_eq_right (by omega)] at small
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero dp.ne'
    simpa only [mul_right_comm h] using
      row_sound hh hq hp op cq cp pq.symm ap (List.all_eq_true.mp right j (List.mem_range.mpr (by omega)))

end OMA.CofactorEulerPair245212

end

section

/- Effective prime and exponent cuts at the Euler limit. -/
namespace OMA.CofactorEulerPair245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.OddFaces245212
open scoped ArithmeticFunction.sigma
open OMA.PairHeight245212 (scaledX)
open OMA.FixedExponents245212 (y_pos)

theorem original_cap {h p q a d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p≠q) (pos : 0<a)
    (sub : W h+σ 1 h≤2*(h*σ 0 h))
    (eqn : OeisA245212.a (h*p^a*q^d)=(σ 1 (h*p^a*q^d):ℤ)) :
    2*(h*σ 0 h)*(p-1)*(q-1) ≤ W h*p*q ∧
    (W h:ℚ)*(X p (some a)*X q (some d)) < 2*(h*σ 0 h:ℕ) := by
  have b := normalized hh hp hq cp cq pq eqn
  have c := cap hp.one_lt hq.one_lt pos (Nat.cast_nonneg _) (by exact_mod_cast sub) b
  have pref (r : ℕ) (pr : r.Prime) : limitX r*((r-1:ℕ):ℚ)=r := by
    simpa [limitX,Y] using OMA.PairHeight245212.scaledX r pr.one_lt none
  constructor
  · have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c
      (Nat.cast_nonneg (p-1))) (Nat.cast_nonneg (q-1) : (0:ℚ)≤_)
    simp only [Nat.cast_mul] at v
    have rat : (2*(h*σ 0 h):ℕ)*(p-1:ℕ)*(q-1:ℕ) ≤ (W h*p*q:ℕ) := by
      apply (Nat.cast_le (α:=ℚ)).mp
      push_cast only [Nat.cast_mul,Nat.cast_ofNat]
      calc
        _ ≤ _ := v
        _ = (W h:ℚ)*(limitX p*((p-1:ℕ):ℚ))*(limitX q*((q-1:ℕ):ℚ)) := by ring
        _ = _ := by rw [pref p hp,pref q hq]
    exact rat
  · have s : (0:ℚ)<(σ 1 h:ℕ) := by exact_mod_cast sigma_pos 1 h hh.ne'
    linarith only [b,mul_pos s (mul_pos (OMA.FixedExponents245212.y_pos hp a) (OMA.FixedExponents245212.y_pos hq d))]

theorem first_bound {A H p q : ℕ} (hp : 1<p) (pq : p≤q) (small : A<H)
    (cap : H*(p-1)*(q-1)≤A*p*q) : p ≤ 1+3*A/(H-A) := by
  let u:=p-1
  let v:=q-1
  have pval : p=u+1 := by dsimp [u];omega
  have qval : q=v+1 := by dsimp [v];omega
  have dv := Nat.sub_add_cancel small.le
  have uv : u+v+1≤3*v := by omega
  have cost := Nat.mul_le_mul_left A uv
  change H*u*v≤A*p*q at cap
  have prod : (H-A)*u*v ≤ 3*A*v := by
    rw [pval,qval] at cap
    nlinarith only [cap,cost,congrArg (fun t:ℕ=>t*u*v) dv]
  have simple := Nat.le_of_mul_le_mul_right prod (show 0<v by omega)
  have div := (Nat.le_div_iff_mul_le (show 0<H-A by omega)).mpr (by rwa [mul_comm] : u*(H-A)≤3*A)
  omega

theorem second_bound {A H p q : ℕ} (hq : 1<q) (under : A*p<H*(p-1))
    (cap : H*(p-1)*(q-1)≤A*p*q) : q≤H*(p-1)/(H*(p-1)-A*p) := by
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt under)).mpr
  have d := Nat.sub_add_cancel under.le
  have v := Nat.sub_add_cancel (by omega : 1≤q)
  nlinarith only [cap,congrArg (q*·) d,congrArg (H*(p-1)*·) v]

theorem short_first {A H p q a d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (excess : H*(p-1)<A*p) (small : (A:ℚ)*(X p (some a)*X q (some d)) < H) :
    a+1≤2*A/(A*p-H*(p-1)) := by
  let u:=p-1
  let E:=A*p-H*u
  have ext := Nat.sub_add_cancel excess.le
  have unit : 1≤X q (some d) := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (y_one hq.one_lt _))
    (sub_nonneg.mpr (by exact_mod_cast hq.one_le)))
  have mid := (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (x_nonneg hp.one_lt _) unit) (Nat.cast_nonneg A : (0:ℚ)≤A)).trans_lt small
  have sc := mul_lt_mul_of_pos_right mid (show (0:ℚ)<u by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt)
  have id := OMA.PairHeight245212.scaledX p hp.one_lt (some a)
  have eq : (E:ℚ)+H*u=A*p := by exact_mod_cast ext
  have lower : (E:ℚ)≤A*Y p (some a) := by
    change X p (some a)*(u:ℚ)=_ at id
    nlinarith only [sc,eq,congrArg ((A:ℚ)*·) id]
  have top := mul_le_mul_of_nonneg_left (OMA.CapOrder245212.y_short hp a).le (Nat.cast_nonneg A : (0:ℚ)≤A)
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt excess)).mpr
  change (a+1)*E≤2*A
  exact_mod_cast (show ((a:ℚ)+1)*E≤2*A by
    nlinarith only [top,mul_le_mul_of_nonneg_left lower (show (0:ℚ)≤a+1 by positivity)])

theorem short_pair {A H p q a d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (excess : H*(p-1)*(q-1)<A*p*q)
    (small : (A:ℚ)*(X p (some a)*X q (some d)) < H) :
    min a d+1≤2*A*(p+q)/(A*p*q-H*(p-1)*(q-1)) := by
  let u:=p-1
  let v:=q-1
  let E:=A*p*q-H*u*v
  let m:=min a d+1
  have eq : (E:ℚ)+H*u*v=A*p*q := by exact_mod_cast Nat.sub_add_cancel excess.le
  have id := congrArg₂ (·*·) (OMA.PairHeight245212.scaledX p hp.one_lt (some a))
    (OMA.PairHeight245212.scaledX q hq.one_lt (some d))
  let y:=Y p (some a)
  let z:=Y q (some d)
  change X p (some a)*u*(X q (some d)*v)=((p:ℚ)-y)*((q:ℚ)-z) at id
  have y0 := y_nonneg hp.one_lt (some a)
  have z0 := y_nonneg hq.one_lt (some d)
  have scale := mul_lt_mul_of_pos_right small
    (mul_pos (by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt : (0:ℚ)<u)
      (by exact_mod_cast Nat.sub_pos_of_lt hq.one_lt : (0:ℚ)<v))
  have error : (E:ℚ)≤A*(p*z+q*y) := by
    nlinarith only [scale,eq,congrArg ((A:ℚ)*·) id,
      mul_nonneg (Nat.cast_nonneg A : (0:ℚ)≤A) (mul_nonneg y0 z0)]
  have yl : (m:ℚ)*y≤2 := (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.succ_le_succ (min_le_left a d) : (m:ℚ)≤a+1) y0).trans (by simpa [mul_comm] using (OMA.CapOrder245212.y_short hp a).le)
  have zl : (m:ℚ)*z≤2 := (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.succ_le_succ (min_le_right a d) : (m:ℚ)≤d+1) z0).trans (by simpa [mul_comm] using (OMA.CapOrder245212.y_short hq d).le)
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt excess)).mpr
  change m*E≤2*A*(p+q)
  exact_mod_cast (show (m:ℚ)*E≤2*A*(p+q) by
    nlinarith only [mul_le_mul_of_nonneg_left error (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left yl (show (0:ℚ)≤A*q by positivity),
      mul_le_mul_of_nonneg_left zl (show (0:ℚ)≤A*p by positivity)])

end OMA.CofactorEulerPair245212

end

section

/- Simultaneous integer separation after rounding both odd prime powers.
The coefficient pair (f,g) denotes t=f/g, permitting t=k and t=γ. -/
namespace OMA.TwoOddGlobalGap245212

def defect (f g p q B C : ℤ) :=
  (f+g)*B*C*(p-1)^2*(q-1)^2 -
    p*q*(f*(B*(p-1)-1)*(C*(q-1)-1)+g*(p-1)*(q-1))

def alpha (f g p q C : ℤ) := q*(f*(C*(q-1)-1)-g*(p-1)*(q-1))
def beta (f g p q B : ℤ) := p*(f*(B*(p-1)-1)-g*(p-1)*(q-1))

/-- The simultaneous finite-tail formula is a polynomial identity. The
four moment identities input here are the ordinary geometric sums. -/
theorem expansion (f g p q B C P Q W V S T : ℤ)
    (pw : (p-1)^2*W=p*(B*(p-1)-1)*P+1)
    (qw : (q-1)^2*V=q*(C*(q-1)-1)*Q+1)
    (ps : (p-1)*S=p*P-1) (qs : (q-1)*T=q*Q-1) :
    (p-1)^2*(q-1)^2*(f*W*V+g*S*T-(f+g)*B*C*P*Q) =
      -defect f g p q B C*P*Q+alpha f g p q C*Q+beta f g p q B*P+f+g*(p-1)*(q-1) := by
  unfold defect alpha beta
  linear_combination f*((q-1)^2*V)*pw+f*(p*(B*(p-1)-1)*P+1)*qw+
    g*(p-1)*(q-1)*((q-1)*T)*ps+g*(p-1)*(q-1)*(p*P-1)*qs

private theorem divides {f g p q B C : ℕ} (hq : q.Prime) (hp : 3≤p) (pq : p<q)
    (zero : defect f g p q B C=0) : q ∣ (f+g)*B*C := by
  let : Fact q.Prime := ⟨hq⟩
  have modq := congrArg (fun z:ℤ => (z:ZMod q)) zero
  unfold defect at modq
  push_cast at modq
  simp only [ZMod.natCast_self] at modq
  have mz : (((f:ZMod q)+g)*B*C)*((p:ZMod q)-1)^2=0 := by linear_combination modq
  have pn : (p:ZMod q)-1≠0 := by
    rw [←Nat.cast_one,←Nat.cast_sub (by omega : 1≤p)]
    exact fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      ((ZMod.natCast_eq_zero_iff (p-1) q).mp h)
  have dm := (mul_eq_zero.mp mz).resolve_right (pow_ne_zero _ pn)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast; exact dm

/-- A nonpositive finite-balance residual forces a nonzero integer after
both local prime-power factors are replaced by their rational limits. -/
theorem nonzero_of_positive_alpha {p q B C k f g l : ℕ} (hq : q.Prime) (hp : 3≤p) (pq : p<q)
    (hb : 2≤B) (hc : 2≤C) (hk : 2≤k) (small : (p:ℤ)-1<(k:ℤ)*(C-1))
    (gpos : 0<g) (fg : k*g≤f) (frac : f+g=(k+1)*l) (unit : ¬q∣l)
    (actual : alpha f g p q C*(q:ℤ)^(C-1)+beta f g p q B*(p:ℤ)^(B-1)+f+
      g*(p-1)*(q-1)≤defect f g p q B C*(p:ℤ)^(B-1)*(q:ℤ)^(C-1)) :
    defect f g p q B C ≠ 0 := by
  intro zero
  have dv := divides hq hp pq zero
  rw [frac] at dv
  let u : ℤ := p-1
  let v : ℤ := q-1
  have pp' : (0:ℤ)<p := by omega
  have qp' : (0:ℤ)<q := by omega
  have uv : u<v := by dsimp [u,v]; omega
  have up : (2:ℤ)≤u := by dsimp [u]; omega
  have vp : (2:ℤ)≤v := by omega
  have fp : (k:ℤ)*g≤f := by exact_mod_cast fg
  have pp : (0:ℤ)<g := by exact_mod_cast gpos
  have posf : 0<(f:ℤ) := by nlinarith only [fp,mul_pos (by omega : (0:ℤ)<k) pp]
  have kb : (B:ℤ)≤k*(B-1) := by
    nlinarith only [mul_nonneg (by omega : (0:ℤ)≤k-2) (by omega : (0:ℤ)≤B-1), (show (2:ℤ)≤B by exact_mod_cast hb)]
  have kbase : (k:ℤ)≤k*(B-1) := by
    nlinarith only [mul_nonneg (by positivity : (0:ℤ)≤k) (by omega : (0:ℤ)≤B-2)]
  have kc : u<k*(C-1) := small
  have cden : 0<(C:ℤ)*v-1 := by nlinarith only [mul_nonneg (by omega : (0:ℤ)≤C-2) (by omega : 0≤v),vp]
  have bden : 0<(B:ℤ)*u-1 := by nlinarith only [mul_nonneg (by omega : (0:ℤ)≤B-2) (by omega : 0≤u),up]
  have compare (N h z : ℤ) (zd : 1≤z) (den : 0<N*z-1)
      (lim : h<(k:ℤ)*(N-1)) : (g:ℤ)*h*z < f*(N*z-1) := by
    have hm := mul_lt_mul_of_pos_right lim (mul_pos pp (by omega : 0<z))
    have kern := mul_le_mul_of_nonneg_right fp den.le
    nlinarith only [hm,kern,mul_nonneg (mul_nonneg (by positivity : (0:ℤ)≤k) pp.le)
      (by omega : 0≤z-1)]
  have first := compare C u v (by omega) cden kc
  have al : 0<alpha f g p q C := by
    unfold alpha
    exact mul_pos (by positivity) (sub_pos.mpr first)
  rw [zero,zero_mul,zero_mul] at actual
  have bp : beta f g p q B<0 := by
    by_contra! ge
    nlinarith only [actual,mul_pos al (by positivity : (0:ℤ)<q^(C-1)),
      mul_nonneg ge (by positivity : (0:ℤ)≤p^(B-1)),posf,
      mul_nonneg (mul_nonneg pp.le (by omega : 0≤u)) (by omega : 0≤v)]
  have bound : k*(B-1)<v := by
    have neg : (f:ℤ)*(B*u-1)<g*u*v :=
      sub_neg.mp (neg_of_mul_neg_right bp (by positivity : (0:ℤ)≤p))
    by_contra! bad
    have m := mul_le_mul_of_nonneg_right bad (mul_nonneg pp.le (by omega : 0≤u))
    have kern := mul_le_mul_of_nonneg_right fp bden.le
    nlinarith only [neg,m,kern,mul_nonneg (mul_nonneg (by positivity : (0:ℤ)≤k) pp.le) (by omega : 0≤u-1)]
  have qB : B<q := by dsimp [v] at bound; omega
  have qK : k+1<q := by dsimp [v] at bound; omega
  have divC : q∣C := by
    rcases hq.dvd_mul.mp dv with previous | done
    · rcases hq.dvd_mul.mp previous with pre | bBad
      · rcases hq.dvd_mul.mp pre with kBad | lBad
        · exact False.elim (Nat.not_dvd_of_pos_of_lt (by omega) qK kBad)
        · exact False.elim (unit lBad)
      · exact False.elim (Nat.not_dvd_of_pos_of_lt (by omega) qB bBad)
    · exact done
  have qC := Nat.le_of_dvd (by omega : 0<C) divC
  have kC : 2*u < (k:ℤ)*(C-1) := by
    dsimp [u,v] at uv ⊢
    nlinarith only [mul_nonneg (by omega : (0:ℤ)≤k-2) (by omega : (0:ℤ)≤C-1),
      (show (q:ℤ)≤C by exact_mod_cast qC),uv]
  have stronger := compare C (2*u) v (by omega) cden kC
  have asum : 0<alpha f g p q C + beta f g p q B := by
    change 0<(q:ℤ)*(f*(C*v-1)-g*u*v)+p*(f*(B*u-1)-g*u*v)
    nlinarith only [mul_pos (by positivity : (0:ℤ)<q) (sub_pos.mpr stronger),
      mul_nonneg (by omega : (0:ℤ)≤q-p) (mul_nonneg (mul_nonneg pp.le (by omega : 0≤u)) (by omega : 0≤v)),
      mul_pos (mul_pos (by positivity : (0:ℤ)<p) posf) bden]
  have sizes : (p:ℤ)^(B-1)≤(q:ℤ)^(C-1) := calc
    _ ≤ (q:ℤ)^(B-1) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast pq.le) _
    _ ≤ _ := pow_le_pow_right₀ (by omega : (1:ℤ)≤q) (by omega)
  nlinarith only [actual,mul_pos asum (by positivity : (0:ℤ)<p^(B-1)),
    mul_nonneg al.le (sub_nonneg.mpr sizes),posf,
    mul_nonneg (mul_nonneg pp.le (by omega : 0≤u)) (by omega : 0≤v)]

/-- The coarser range used in the original two-prime finiteness theorem. -/
theorem nonzero {p q B C k f g l : ℕ} (hq : q.Prime) (hp : 3≤p) (pq : p<q)
    (hb : 2≤B) (hc : 16≤C) (hk : 2≤k) (small : p≤5*(k+1))
    (gpos : 0<g) (fg : k*g≤f) (frac : f+g=(k+1)*l) (unit : ¬q∣l)
    (actual : alpha f g p q C*(q:ℤ)^(C-1)+beta f g p q B*(p:ℤ)^(B-1)+f+
      g*(p-1)*(q-1)≤defect f g p q B C*(p:ℤ)^(B-1)*(q:ℤ)^(C-1)) :
    defect f g p q B C ≠ 0 := by
  apply nonzero_of_positive_alpha hq hp pq hb (by omega) hk _ gpos fg frac unit actual
  have hs : (p:ℤ)≤5*((k:ℤ)+1) := by exact_mod_cast small
  nlinarith only [hs,mul_nonneg (by positivity : (0:ℤ)≤k) (by omega : (0:ℤ)≤C-16),
    (show (2:ℤ)≤k by exact_mod_cast hk)]

end OMA.TwoOddGlobalGap245212

end

section

/- Local exact divisor identities, taken directly from the formal OEIS
equality; these are the arithmetic inputs of the complementary-exponent bound. -/
namespace OMA.ComplementaryLocal245212
open Finset ArithmeticFunction OMA.Smooth245212
open scoped ArithmeticFunction.sigma

/-- Ordinary and weighted finite geometric sums, in a form that keeps
the two small residuals exactly. -/
theorem moments {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℤ)-1)*(σ 1 (p^e):ℤ)=p*(p:ℤ)^e-1 ∧
    ((p:ℤ)-1)^2*(W (p^e):ℤ)=p*((e+1)*(p-1)-1)*(p:ℤ)^e+1 := by
  have g : ((p:ℤ)-1)*(σ 1 (p^e):ℤ)=p*(p:ℤ)^e-1 := by
    rw [sigma_one_apply_prime_pow hp]
    push_cast
    rw [mul_comm ((p:ℤ)-1),geom_sum_mul,pow_succ,mul_comm]
  refine ⟨g,?_⟩
  have w := OMA.PrimePowerDiv245212.weighted hp e
  zify [Nat.cast_sub hp.pos] at w
  linear_combination ((p:ℤ)-1)*w-g

theorem bounds {p : ℕ} (hp : p.Prime) (odd : 3≤p) (e : ℕ) :
    2*(σ 1 (p^e))≤3*p^e ∧ 2*W (p^e)≤3*(e+1)*p^e ∧
    (e+1)*p^e≤W (p^e) ∧ σ 1 (p^e)≤W (p^e) := by
  have g := (moments hp e).1
  have ps : ((p:ℤ)-1)*((3:ℤ)*p^e-2*(σ 1 (p^e):ℤ)) =
      ((p:ℤ)-3)*p^e+2 := by linear_combination -2*g
  have sb : 2*(σ 1 (p^e))≤3*p^e := by
    have pp : (0:ℤ)≤p-3 := by omega
    have : 0≤((p:ℤ)-1)*(3*(p:ℤ)^e-2*(σ 1 (p^e):ℤ)) :=
      ps ▸ (by positivity)
    have hh := nonneg_of_mul_nonneg_right this (by omega : (0:ℤ)<p-1)
    exact_mod_cast (sub_nonneg.mp hh)
  have simple : W (p^e) ≤ (e+1)*(σ 1 (p^e)) := by
    rw [w_pow hp,sigma_one_apply_prime_pow hp,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_comm (e+1)]
    exact Nat.mul_le_mul_left _ (by have := mem_range.mp hi; omega)
  refine ⟨sb,by nlinarith only [Nat.mul_le_mul_left 2 simple,Nat.mul_le_mul_left (e+1) sb],?_,?_⟩
  · rw [w_pow hp,sum_range_succ]
    nlinarith only [Nat.zero_le (∑ i∈range e,p^i*(i+1))]
  · rw [w_pow hp,sigma_one_apply_prime_pow hp]
    exact sum_le_sum fun i _ => by nlinarith only [Nat.zero_le (p^i*i)]

theorem last {p : ℕ} (hp : p.Prime) (odd : 3≤p) (e : ℕ) :
    W (p^(e+1))=(e+2)*p^(e+1)+W (p^e) ∧
    σ 1 (p^(e+1))=p^(e+1)+σ 1 (p^e) ∧ 2*W (p^e)≤3*(e+1)*p^e := by
  refine ⟨?_,?_,(bounds hp odd e).2.1⟩
  · rw [w_pow hp,w_pow hp,sum_range_succ]; ring
  · rw [sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hp,sum_range_succ,add_comm]

private theorem binary (k : ℕ) :
    (σ 1 (2^k):ℤ)=(2:ℤ)^(k+1)-1 ∧ (W (2^k):ℤ)=1+k*(2:ℤ)^(k+1) := by
  have h := moments Nat.prime_two k
  norm_num at h
  rw [pow_succ]; constructor <;> nlinarith only [h.1,h.2]

/-- Starting at the actual OEIS hypothesis, both odd factors and the power
of two separate with no asymptotic or arithmetic assumptions. -/
theorem physical {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (op : p≠2)
    (oq : q≠2) (pq : p≠q) (a d k : ℕ)
    (eqn : OeisA245212.a (2^k*p^a*q^d)=(σ 1 (2^k*p^a*q^d):ℤ)) :
    (1+k*(2:ℤ)^(k+1))*(W (p^a):ℤ)*(W (q^d):ℤ)+
      ((2:ℤ)^(k+1)-1)*(σ 1 (p^a):ℤ)*(σ 1 (q^d):ℤ) =
      (2:ℤ)^(k+1)*(k+1)*(a+1)*(d+1)*p^a*q^d := by
  have tp : (2^k).Coprime (p^a) :=
    (((Nat.coprime_primes Nat.prime_two hp).mpr op.symm).pow_left k).pow_right a
  have tq : (2^k*p^a).Coprime (q^d) :=
    ((((Nat.coprime_primes Nat.prime_two hq).mpr oq.symm).pow_left k).mul_left
      (((Nat.coprime_primes hp hq).mpr pq).pow_left a)).pow_right d
  have pos : 0<p := hp.pos
  have pos' : 0<q := hq.pos
  have b := OMA.Abundance245212.balance (show 2^k*p^a*q^d≠0 by positivity) eqn
  rw [w_mult.map_mul_of_coprime tq,w_mult.map_mul_of_coprime tp,
    isMultiplicative_sigma.map_mul_of_coprime tq,isMultiplicative_sigma.map_mul_of_coprime tp,
    isMultiplicative_sigma.map_mul_of_coprime tq,isMultiplicative_sigma.map_mul_of_coprime tp,
    sigma_zero_apply_prime_pow Nat.prime_two,sigma_zero_apply_prime_pow hp,sigma_zero_apply_prime_pow hq] at b
  zify at b
  rw [(binary k).1,(binary k).2] at b
  rw [pow_succ (2:ℤ) k] at b ⊢
  linear_combination b

/-- The ordinary OEIS equality directly implies both nonzero integer
defects used in the unrestricted rank-two finiteness proof. -/
theorem original_separations {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (op : 3≤p)
    (pq : p<q) {a d k : ℕ} (ha : 1≤a) (hd : 15≤d) (hk : 2≤k) (small : p≤5*(k+1))
    (eqn : OeisA245212.a (2^k*p^a*q^d)=(σ 1 (2^k*p^a*q^d):ℤ)) :
    OMA.TwoOddGlobalGap245212.defect k 1 p q (a+1) (d+1)≠0 ∧
    OMA.TwoOddGlobalGap245212.defect (1+k*(2:ℤ)^(k+1)) ((2:ℤ)^(k+1)-1) p q (a+1) (d+1)≠0 := by
  have bal := physical hp hq (by omega) (by omega) pq.ne a d k eqn
  let P : ℤ := (p:ℤ)^a
  let Q : ℤ := (q:ℤ)^d
  let W : ℤ := OMA.Smooth245212.W (p^a)
  let V : ℤ := OMA.Smooth245212.W (q^d)
  let S : ℤ := σ 1 (p^a)
  let T : ℤ := σ 1 (q^d)
  let B : ℤ := (a:ℤ)+1
  let C : ℤ := (d:ℤ)+1
  let G : ℤ := (2:ℤ)^(k+1)-1
  let F : ℤ := 1+k*(2:ℤ)^(k+1)
  have hfg : F+G=(2:ℤ)^(k+1)*(k+1) := by dsimp [F,G];ring
  change F*W*V+G*S*T=(2:ℤ)^(k+1)*(k+1)*B*C*P*Q at bal
  rw [←hfg] at bal
  have w₁ : B*P ≤ W := by dsimp [B,P,W]; exact_mod_cast (bounds hp op a).2.2.1
  have w₂ : C*Q ≤ V := by dsimp [C,Q,V]; exact_mod_cast (bounds hq (by omega) d).2.2.1
  have ww : B*C*P*Q ≤ W*V := by
    have := mul_le_mul w₁ w₂ (by dsimp [C,Q];positivity) (by dsimp [W];positivity)
    nlinarith only [this]
  have gp : 0<G := by
    dsimp [G]; have := one_lt_pow₀ (a:=(2:ℤ)) (by norm_num) (show k+1≠0 by omega); omega
  have fg : F=(k:ℤ)*G+(k+1) := by dsimp [F,G];ring
  have low : (k:ℤ)*W*V+S*T≤((k:ℤ)+1)*B*C*P*Q := by
    have m : G*((k:ℤ)*W*V+S*T-((k:ℤ)+1)*B*C*P*Q)=
        -((k:ℤ)+1)*(W*V-B*C*P*Q) := by
      rw [fg] at bal
      linear_combination bal
    have hh : G*((k:ℤ)*W*V+S*T-((k:ℤ)+1)*B*C*P*Q) ≤ 0 :=
      m ▸ (mul_nonpos_of_nonpos_of_nonneg (by omega) (sub_nonneg.mpr ww))
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh gp)
  have apply_for (f g l : ℕ) (gpos : 0<g) (fg' : k*g≤f) (sum : f+g=(k+1)*l)
      (unit : ¬q∣l) (w : (f:ℤ)*W*V+g*S*T≤(f+g)*B*C*P*Q) :
      OMA.TwoOddGlobalGap245212.defect f g p q B C ≠ 0 := by
    have hi := OMA.TwoOddGlobalGap245212.expansion f g p q B C P Q W V S T
      (moments hp a).2 (moments hq d).2 (moments hp a).1 (moments hq d).1
    have v0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sq_nonneg ((p:ℤ)-1)) (sq_nonneg ((q:ℤ)-1))) (sub_nonpos.mpr w)
    rw [hi] at v0
    apply OMA.TwoOddGlobalGap245212.nonzero (B:=a+1) (C:=d+1) hq op pq (by omega) (by omega)
      hk small gpos fg' sum unit
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] 
    dsimp only [B,C,P,Q] at v0
    linarith only [v0]
  refine ⟨apply_for k 1 1 (by decide) (by simp) (by simp)
    (by simpa using hq.not_dvd_one) (by simpa using low),?_⟩
  let z := 2^(k+1)
  have zp : 0<z := by dsimp [z];positivity
  have zcast : (z:ℤ)=(2:ℤ)^(k+1) := by push_cast [z];rfl
  have dvz : ¬q∣z := fun bad => Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega)
    (hq.dvd_of_dvd_pow bad)
  have app := apply_for (1+k*z) (z-1) z (by
    dsimp [z];have := Nat.one_lt_pow (by omega : k+1≠0) (by decide : 1<2);omega)
    (by nlinarith only [Nat.mul_le_mul_left k (Nat.sub_le z 1)])
    (by have h := Nat.sub_add_cancel (by omega : 1≤z); nlinarith only [h])
    dvz (by
      push_cast [Nat.cast_sub zp,zcast]
      exact bal.le)
  simpa [Nat.cast_sub zp,zcast,F,G] using app

end OMA.ComplementaryLocal245212

end

section

/- Exact identities for a fixed cofactor and two unrestricted odd primes.
At the exceptional Euler slope p*W(h)=2*h*τ(h)*(p-1), the first deficit
collapses to a multiple of the ordinary divisor sum. -/
namespace OMA.CofactorPairPole245212
open ArithmeticFunction OMA.Smooth245212
open scoped ArithmeticFunction.sigma

theorem balance {h p q a f : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p≠q)
    (eqn : OeisA245212.a (h*p^a*q^f)=(σ 1 (h*p^a*q^f):ℤ)) :
    (W h:ℤ)*W (p^a)*W (q^f)+(σ 1 h:ℤ)*σ 1 (p^a)*σ 1 (q^f)=
      2*((h:ℤ)*σ 0 h)*(a+1)*(f+1)*(p:ℤ)^a*(q:ℤ)^f := by
  have tq := (cq.mul_left (((Nat.coprime_primes hp hq).mpr pq).pow_left a)).pow_right f
  have tp := cp.pow_right a
  have pp := hp.pos
  have qp := hq.pos
  have b := OMA.Abundance245212.balance (show h*p^a*q^f≠0 by positivity) eqn
  rw [w_mult.map_mul_of_coprime tq,w_mult.map_mul_of_coprime tp,
    isMultiplicative_sigma.map_mul_of_coprime tq,isMultiplicative_sigma.map_mul_of_coprime tp,
    isMultiplicative_sigma.map_mul_of_coprime tq,isMultiplicative_sigma.map_mul_of_coprime tp,
    sigma_zero_apply_prime_pow hp,sigma_zero_apply_prime_pow hq] at b
  zify at b
  linear_combination b

/-- P=the smaller-prime power, U=its ordinary moment and W=its weighted
moment. No bound on the exponents or on the second prime enters. -/
theorem pole {A S T p B C P Q U W V Z : ℤ}
    (res : A*p=2*T*(p-1)) (wt : (p-1)*W+U=p*B*P)
    (eqn : A*W*V+S*U*Z=2*T*B*C*P*Q) :
    Q*(C*A-S*(p-1))*U =
      (p-1)*(A*W*(V-C*Q)+S*U*(Z-Q)) := by
  linear_combination -(p-1)*eqn+(A*C*Q)*wt+(B*C*P*Q)*res

theorem slope {p B P U W : ℤ} (sig : (p-1)*U=p*P-1)
    (wt : (p-1)*W+U=p*B*P) :
    (p-1)*W=(B*(p-1)-1)*U+B := by linear_combination wt-B*sig

/-- Integral versions of the bounds from the first omitted divisor. -/
theorem last_tail {q : ℕ} (hq : q.Prime) (odd : 3≤q) (d : ℕ) :
    let Q : ℤ := (q:ℤ)^(d+1)
    let C : ℤ := (d:ℤ)+2
    let V : ℤ := W (q^(d+1))
    let Z : ℤ := σ 1 (q^(d+1))
    (C-1)*Q≤q*(V-C*Q) ∧ q*(V-C*Q)≤2*C*Q ∧
      0≤Z-Q ∧ q*(Z-Q)≤2*Q := by
  dsimp only
  have ends := OMA.ComplementaryLocal245212.last hq odd d
  have b := OMA.ComplementaryLocal245212.bounds hq odd d
  have w : (W (q^(d+1)):ℤ)=((d:ℤ)+2)*(q:ℤ)^(d+1)+W (q^d) := by exact_mod_cast ends.1
  have s : (σ 1 (q^(d+1)):ℤ)=(q:ℤ)^(d+1)+σ 1 (q^d) := by exact_mod_cast ends.2.1
  have lb : ((d:ℤ)+1)*q^d≤W (q^d) := by exact_mod_cast b.2.2.1
  have ub : 2*(W (q^d):ℤ)≤3*((d:ℤ)+1)*q^d := by exact_mod_cast b.2.1
  have us : 2*(σ 1 (q^d):ℤ)≤3*(q:ℤ)^d := by exact_mod_cast b.1
  rw [w,s,pow_succ]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left lb (Int.natCast_nonneg q)]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left ub (Int.natCast_nonneg q),
      mul_nonneg (Int.natCast_nonneg q) (pow_nonneg (Int.natCast_nonneg q) d),
      mul_nonneg (Int.natCast_nonneg d) (mul_nonneg (Int.natCast_nonneg q)
        (pow_nonneg (Int.natCast_nonneg q) d))]
  constructor
  · linarith only [Int.natCast_nonneg (σ 1 (q^d))]
  · nlinarith only [mul_le_mul_of_nonneg_left us (Int.natCast_nonneg q),
      mul_nonneg (Int.natCast_nonneg q) (pow_nonneg (Int.natCast_nonneg q) d)]

/-- Under the exact Euler resonance the moving prime exceeds the
exponent length B once its own exponent is at least two. -/
theorem larger_than_length {A S u B C U W q : ℤ} (ap : 0<A) (sp : 0≤S)
    (up : 2≤u) (bp : 2≤B) (cp : 3≤C) (pos : 0<U) (qp : 0<q)
    (weight : u*W=(B*u-1)*U+B)
    (first : u*A*W*(C-1)≤q*(C*A-S*u)*U) : B<q := by
  have mid : B*C ≤ (B*u-1)*(C-1) := by
    nlinarith only [mul_nonneg (by omega : 0≤B-2) (by omega : 0≤C-2),
      mul_nonneg (by omega : 0≤C-3) (by omega : 0≤(1:ℤ)),
      mul_nonneg (mul_nonneg (by omega : 0≤B) (by omega : 0≤u-2)) (by omega : 0≤C-1)]
  by_contra! small
  have lhs := mul_le_mul_of_nonneg_right mid (mul_nonneg ap.le pos.le)
  have rhs := mul_le_mul_of_nonneg_right small (mul_nonneg (mul_nonneg (by omega : 0≤C) ap.le) pos.le)
  have spill := mul_nonneg (mul_nonneg qp.le (mul_nonneg sp (by omega : 0≤u))) pos.le
  have extra := mul_pos (mul_pos ap (by omega : 0<B)) (by omega : 0<C-1)
  nlinarith only [first,lhs,rhs,spill,extra,congrArg (fun z:ℤ => z*A*(C-1)) weight]

/-- A positive integral deficit gives a linear upper bound on the
moving prime, uniformly in both exponents. -/
theorem linear_upper {A S u B C q : ℤ} (ap : 1≤A) (sp : 0≤S) (up : 0<u)
    (bp : 1≤B) (cp : 1≤C) (gap : 0<C*A-S*u)
    (upper : q*(C*A-S*u)≤2*u*(A*B*C+S)) :
    q≤2*u*(A+S)*(S*u+1)*B := by
  let D := C*A-S*u
  have dp : 1≤D := by dsimp [D]; omega
  have len : C≤(S*u+1)*D := by
    have a := mul_nonneg (by omega : 0≤C) (by omega : 0≤A-1)
    have b := mul_nonneg (mul_nonneg sp up.le) (sub_nonneg.mpr dp)
    dsimp [D] at *; nlinarith only [a,b]
  have bc : 1≤B*C := by nlinarith only [mul_nonneg (by omega : 0≤B-1) (by omega : 0≤C),cp]
  have cost := mul_nonneg sp (sub_nonneg.mpr bc)
  have bound := mul_le_mul_of_nonneg_left len (show 0≤(A+S)*B by positivity)
  apply le_of_mul_le_mul_right (a:=D) _ (by omega : 0<D)
  calc
    q*D ≤ 2*u*(A*B*C+S) := upper
    _ ≤ 2*u*((A+S)*B*((S*u+1)*D)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [bound,cost]
    _ = _ := by ring

/-- Extract the two scalar inequalities from the exact identity before
cancelling the positive last prime power. -/
theorem sandwich {A S u B C U W V Z Q q : ℤ}
    (ap : 0<A) (sp : 0≤S) (up : 0<u) (wp : 0<W) (pos : 0<U) (qp : 0<q)
    (big : 0<Q) (len : 1<C) (wt : W≤B*U)
    (id : Q*(C*A-S*u)*U=u*(A*W*(V-C*Q)+S*U*(Z-Q)))
    (wl : (C-1)*Q≤q*(V-C*Q)) (wh : q*(V-C*Q)≤2*C*Q)
    (sl : 0≤Z-Q) (sh : q*(Z-Q)≤2*Q) :
    0<C*A-S*u ∧ u*A*W*(C-1)≤q*(C*A-S*u)*U ∧
      q*(C*A-S*u)≤2*u*(A*B*C+S) := by
  have a0 := mul_nonneg up.le (mul_nonneg ap.le wp.le)
  have s0 := mul_nonneg up.le (mul_nonneg sp pos.le)
  have first : u*A*W*(C-1)≤q*(C*A-S*u)*U := by
    apply le_of_mul_le_mul_right (a:=Q) _ big
    nlinarith only [congrArg (fun z:ℤ => q*z) id,mul_le_mul_of_nonneg_left wl a0,
      mul_nonneg (mul_nonneg s0 qp.le) sl]
  refine ⟨?_,first,?_⟩
  · by_contra! bad
    nlinarith only [first,mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos qp.le bad) pos.le,
      mul_pos (mul_pos (mul_pos up ap) wp) (by omega : 0<C-1)]
  · apply le_of_mul_le_mul_right (a:=U*Q) _ (mul_pos pos big)
    have weight := mul_le_mul_of_nonneg_right wt (show 0≤2*u*A*C*Q by positivity)
    nlinarith only [congrArg (fun z:ℤ => q*z) id,mul_le_mul_of_nonneg_left wh a0,
      mul_le_mul_of_nonneg_left sh s0,weight]

def defect (A S T p q B C : ℤ) :=
  2*T*B*C*(p-1)^2*(q-1)^2 -
    p*q*(A*(B*(p-1)-1)*(C*(q-1)-1)+S*(p-1)*(q-1))

/-- At resonance the last base is at most a fixed multiple of the first
exponent length. From last exponent two on, it is strictly above that length. -/
theorem original_slope {h p q a d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (op : 3≤p) (oq : 3≤q) (cp : h.Coprime p) (cq : h.Coprime q) (pq : p≠q)
    (res : (W h:ℤ)*p=2*((h:ℤ)*σ 0 h)*(p-1))
    (eqn : OeisA245212.a (h*p^a*q^(d+1))=(σ 1 (h*p^a*q^(d+1)):ℤ)) :
    (q:ℤ) ≤ 2*((p:ℤ)-1)*(W h+((σ 1 h:ℕ):ℤ))*((σ 1 h:ℤ)*(p-1)+1)*(a+1) ∧
    (0<a → 0<d → a+1<q) := by
  let U : ℤ := σ 1 (p^a)
  let Wp : ℤ := W (p^a)
  let B : ℤ := a+1
  let C : ℤ := d+2
  have up : 0<U := by dsimp [U]; exact_mod_cast sigma_pos 1 (p^a) (pow_ne_zero _ hp.ne_zero)
  have wp : 0<Wp := by
    have r := (OMA.ComplementaryLocal245212.bounds hp op a).2.2.2
    change (0:ℤ)<W (p^a)
    exact_mod_cast lt_of_lt_of_le (sigma_pos 1 (p^a) (pow_ne_zero _ hp.ne_zero)) r
  have ap : (0:ℤ)<W h := by
    have base : h∈h.divisors := Nat.mem_divisors.mpr ⟨dvd_refl h,hh.ne'⟩
    rw [w_apply]
    exact_mod_cast Finset.sum_pos' (f:=fun i : ℕ => i*i.divisors.card) (fun i _=>Nat.zero_le _) ⟨h,base,
      Nat.mul_pos hh (Finset.card_pos.mpr ⟨h,base⟩)⟩
  have wt := OMA.PrimePowerDiv245212.weighted hp a
  zify [Nat.cast_sub hp.pos] at wt
  have w : ((p:ℤ)-1)*Wp+U=p*B*(p:ℤ)^a := by dsimp [Wp,U,B];linear_combination wt
  have xy : Wp≤B*U := by
    change (W (p^a):ℤ)≤((a:ℤ)+1)*σ 1 (p^a)
    exact_mod_cast (show W (p^a)≤(a+1)*σ 1 (p^a) by
      rw [w_pow hp,sigma_one_apply_prime_pow hp,Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        rw [Nat.mul_comm (a+1)]
        exact Nat.mul_le_mul_left _ (by have := Finset.mem_range.mp hj; omega))
  have raw := balance hh hp hq cp cq pq eqn
  have id := pole (B:=B) (C:=C) (Q:=(q:ℤ)^(d+1)) res w
    (show (W h:ℤ)*Wp*W (q^(d+1))+(σ 1 h:ℤ)*U*σ 1 (q^(d+1))=
      2*((h:ℤ)*σ 0 h)*B*C*(p:ℤ)^a*(q:ℤ)^(d+1) by
      dsimp [B,C,Wp,U];push_cast at raw;linear_combination raw)
  obtain ⟨lo,hi,lo',hi'⟩ := last_tail hq oq d
  obtain ⟨gap,first,last⟩ := sandwich (B:=B) ap (Int.natCast_nonneg _)
    (by omega : (0:ℤ)<p-1) wp up (by omega : (0:ℤ)<q)
    (pow_pos (by omega : (0:ℤ)<q) _) (by dsimp [C]; omega) xy id lo hi lo' hi'
  refine ⟨linear_upper (B:=B) (C:=C) (by omega) (Int.natCast_nonneg _) (by omega)
    (by dsimp [B];omega) (by dsimp [C];omega) gap last,?_⟩
  intro ea ed
  have sl := slope (OMA.ComplementaryLocal245212.moments hp a).1 w
  have result := larger_than_length ap (Int.natCast_nonneg _) (by omega : (2:ℤ)≤p-1)
    (by dsimp [B];omega) (by dsimp [C];omega) up (by omega : (0:ℤ)<q) sl first
  dsimp [B] at result
  exact_mod_cast result

theorem tails (A S T p q B C P Q W V U Z : ℤ)
    (pw : (p-1)^2*W=p*(B*(p-1)-1)*P+1)
    (qw : (q-1)^2*V=q*(C*(q-1)-1)*Q+1)
    (ps : (p-1)*U=p*P-1) (qs : (q-1)*Z=q*Q-1)
    (eqn : A*W*V+S*U*Z=2*T*B*C*P*Q) :
    defect A S T p q B C*P*Q =
      q*(A*(C*(q-1)-1)-S*(p-1)*(q-1))*Q+
      p*(A*(B*(p-1)-1)-S*(p-1)*(q-1))*P+A+S*(p-1)*(q-1) := by
  unfold defect
  linear_combination A*((q-1)^2*V)*pw+A*(p*(B*(p-1)-1)*P+1)*qw+
    S*(p-1)*(q-1)*((q-1)*Z)*ps+S*(p-1)*(q-1)*(p*P-1)*qs-
    ((p-1)^2*(q-1)^2)*eqn

/-- The rounded integer cannot vanish when q is above the two lengths
and the fixed cofactor; no ordering between the two powers is needed. -/
theorem separated {A S T p q B C : ℕ} (hq : q.Prime) (op : 2≤p) (pq : p<q)
    (ht : 0<T) (hb : 0<B) (hc : 0<C) (qt : 2*T<q) (qb : B<q) (qc : C<q) :
    defect A S T p q B C≠0 := by
  intro zero
  let : Fact q.Prime := ⟨hq⟩
  have h := congrArg (fun n:ℤ => (n:ZMod q)) zero
  unfold defect at h
  push_cast at h
  simp only [ZMod.natCast_self] at h
  have eq : ((2*T:ℕ):ZMod q)*B*C*((p:ZMod q)-1)^2=0 := by
    push_cast
    linear_combination h
  have nz (n : ℕ) (lo : 0<n) (hi : n<q) : (n:ZMod q)≠0 :=
    fun zero => Nat.not_dvd_of_pos_of_lt lo hi ((ZMod.natCast_eq_zero_iff n q).mp zero)
  have pn : (p:ZMod q)-1≠0 := by
    rw [←Nat.cast_one,←Nat.cast_sub (by omega : 1≤p)]
    exact nz _ (by omega) (by omega)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ (by omega) qt) (nz _ hb qb)) (nz _ hc qc))
    (pow_ne_zero _ pn)) eq

end OMA.CofactorPairPole245212

end

section

/- A fixed pair with a tiny Euler excess can give a very loose exponent
bound. Replace that bound by a logarithmic integer-rounding test before
enumerating any exponents. -/
namespace OMA.CofactorPairRounding245212
open Nat ArithmeticFunction OMA.Smooth245212
open scoped ArithmeticFunction.sigma
open OMA.PairHeight245212 (moment_bound)

def bits (n : ℕ) := Nat.log 2 n+1
def ceiling (h q E : ℕ) := 2+3*(bits h+E*bits q)
def cost (A S q M : ℕ) := 2*A*(M+1)*q^2+A+S*q^2
def threshold (h A S p q E : ℕ) :=
  max (S*q/A+1) (Nat.log p (cost A S q (ceiling h q E))+1)

private theorem bits_bound (n : ℕ) : n≤2^bits n := (lt_pow_succ_log_self (by decide) n).le

private theorem degree {h p q a d E z : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (oq : q≠2) (cq : h.Coprime q) (pq : p≠q) (pz : p≤z) (ae : a≤E) (dp : 0<d)
    (eqn : OeisA245212.a (h*p^a*q^d)=(σ 1 (h*p^a*q^d):ℤ)) : d≤ceiling h z E := by
  let b:=h*p^a
  have pp:=hp.pos
  have pos : 0<b := by dsimp [b];positivity
  have bound := OMA.PairExtension245212.last_log pos hq oq
    (cq.mul_left (((coprime_primes hp hq).mpr pq).pow_left _)) dp eqn
  let N:=bits h+E*bits z
  have tiny : b≤2^N := by
    dsimp [b,N]
    rw [pow_add,Nat.mul_comm E,pow_mul]
    apply Nat.mul_le_mul (bits_bound h)
    exact (Nat.pow_le_pow_left (pz.trans (bits_bound z)) a).trans
      (Nat.pow_le_pow_right (by positivity) ae)
  have weight : W b+σ 1 b≤2^(1+3*N) := by
    rw [pow_add,pow_one,Nat.mul_comm 3,pow_mul]
    exact (OMA.PairHeight245212.moment_bound pos).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left tiny 3))
  rw [Nat.log2_eq_log_two] at bound
  have logs := Nat.log_mono_right (b:=2) weight
  rw [Nat.log_pow (by decide)] at logs
  change d≤2+3*N
  omega

private theorem squeeze {u v A S p q B C P Q M N : ℤ}
    (pq : p≤q) (u0 : u=p-1) (v0 : v=q-1)
    (A0 : 0<A) (S0 : 0≤S) (P0 : 1≤P) (Q0 : 1≤Q)
    (bp : 1≤B) (bm : B≤M+1) (cm : C≤M+1)
    (bu : S*q≤A*(B-1)) (cv : S*q≤A*(C-1)) (pr : 2≤p)
    (pbig : 2*A*(M+1)*q^2+A+S*q^2<P) (qbig : 2*A*(M+1)*q^2+A+S*q^2<Q)
    (identity : N*P*Q=q*(A*(C*v-1)-S*u*v)*Q+p*(A*(B*u-1)-S*u*v)*P+A+S*u*v) : False := by
  let x:=q*(A*(C*v-1)-S*u*v)
  let y:=p*(A*(B*u-1)-S*u*v)
  let w:=A+S*u*v
  let t:=A*(M+1)*q^2
  have up : 1≤u := by omega
  have vp : 1≤v := by omega
  have uv : u≤q := by omega
  have vq : v≤q := by omega
  have q0 : 0≤q := by omega
  have x0 : 0≤x := by
    apply mul_nonneg q0
    nlinarith only [mul_le_mul_of_nonneg_right cv (by omega : 0≤v),
      mul_nonneg (mul_nonneg S0 (by omega : 0≤v)) (sub_nonneg.mpr uv),
      mul_nonneg A0.le (by omega : 0≤v-1)]
  have y0 : 0≤y := by
    apply mul_nonneg (by omega)
    nlinarith only [mul_le_mul_of_nonneg_right bu (by omega : 0≤u),
      mul_nonneg (mul_nonneg S0 (by omega : 0≤u)) (sub_nonneg.mpr vq),
      mul_nonneg A0.le (by omega : 0≤u-1)]
  have w0 : 0<w := by dsimp [w];have := mul_nonneg (mul_nonneg S0 (by omega : 0≤u)) (by omega : 0≤v);omega
  have wmax : w≤A+S*q^2 := by
    dsimp [w]; nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul uv vq (by omega) q0) S0]
  have xx : x≤t := by
    dsimp [x,t]
    have cBound := mul_le_mul cm vq (by omega) (by omega : 0≤M+1)
    nlinarith only [mul_le_mul_of_nonneg_left cBound (mul_nonneg q0 A0.le),
      mul_nonneg (mul_nonneg (mul_nonneg q0 S0) (by omega : 0≤u)) (by omega : 0≤v),mul_nonneg q0 A0.le]
  have yy : y≤t := by
    dsimp [y,t]
    have bBound := mul_le_mul bm uv (by omega) (by omega : 0≤M+1)
    have allBound := mul_le_mul pq bBound (mul_nonneg (by omega) (by omega)) q0
    nlinarith only [mul_le_mul_of_nonneg_left allBound A0.le,
      mul_nonneg (mul_nonneg (mul_nonneg (by omega : 0≤p) S0) (by omega : 0≤u)) (by omega : 0≤v),
      mul_nonneg (by omega : 0≤p) A0.le]
  rw [add_assoc (q*_ *Q+p*_ *P) A] at identity
  change N*P*Q=x*Q+y*P+w at identity
  have high : 1≤N := by
    by_contra! off
    have v := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by omega : N≤0) (by omega : 0≤P)) (by omega : 0≤Q)
    nlinarith only [identity,v,mul_nonneg x0 (by omega : 0≤Q),mul_nonneg y0 (by omega : 0≤P),w0]
  have lhs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right high (by omega : 0≤P)) (by omega : 0≤Q)
  have pcap : 2*t+w<P := by dsimp [t];linarith only [pbig,wmax]
  have qcap : 2*t+w<Q := by dsimp [t];linarith only [qbig,wmax]
  rcases le_total P Q with l|l
  · nlinarith only [identity,lhs,mul_le_mul_of_nonneg_right xx (by omega : 0≤Q),
      mul_le_mul yy l (by omega : 0≤P) (x0.trans xx),mul_le_mul_of_nonneg_left Q0 w0.le,
      mul_lt_mul_of_pos_right pcap (by omega : 0<Q)]
  · nlinarith only [identity,lhs,mul_le_mul xx l (by omega : 0≤Q) (y0.trans yy),
      mul_le_mul_of_nonneg_right yy (by omega : 0≤P),mul_le_mul_of_nonneg_left P0 w0.le,
      mul_lt_mul_of_pos_right qcap (by omega : 0<P)]

theorem shortened {h p q a d E : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (op : 3≤p) (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (aa : 0<a) (dd : 0<d)
    (small : min a d≤E) (eqn : OeisA245212.a (h*p^a*q^d)=(σ 1 (h*p^a*q^d):ℤ)) :
    min a d < threshold h (W h) (σ 1 h) p q E := by
  let A:=W h
  let S:=σ 1 h
  let M:=ceiling h q E
  let L:=threshold h A S p q E
  have a0 : 0<A := by
    dsimp [A]; rw [w_apply]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1,Nat.one_mem_divisors.mpr hh.ne',by simp⟩
  have bound : a≤M ∧ d≤M := by
    have z : E≤M := by
      have qt := bits_bound q
      have qb : 1≤bits q := by dsimp [bits];omega
      dsimp [M,ceiling]
      nlinarith only [Nat.mul_le_mul_left E qb,Nat.zero_le (bits h)]
    rcases le_total a d with order|order
    · rw [min_eq_left order] at small
      exact ⟨small.trans z,degree hh hp hq (by omega) cq pq.ne pq.le small dd eqn⟩
    · rw [min_eq_right order] at small
      have flipped : OeisA245212.a (h*q^d*p^a)=(σ 1 (h*q^d*p^a):ℤ) := by rwa [mul_right_comm]
      exact ⟨degree hh hq hp (by omega) cp pq.ne.symm le_rfl small aa flipped,small.trans z⟩
  by_contra! bad
  change L ≤ min a d at bad
  have la := bad.trans (min_le_left a d)
  have ld := bad.trans (min_le_right a d)
  have mass : S*q≤A*L := by
    have floor := Nat.lt_mul_div_succ (S*q) a0
    have lim : S*q/A+1≤L := le_max_left _ _
    exact floor.le.trans (by simpa [mul_comm] using Nat.mul_le_mul_left A lim)
  have power : cost A S q M < p^L :=
    (Nat.lt_pow_succ_log_self hp.one_lt _).trans_le
      (Nat.pow_le_pow_right hp.pos (le_max_right _ _))
  have pa := power.trans_le (Nat.pow_le_pow_right hp.pos la)
  have qd := (power.trans_le (Nat.pow_le_pow_right hp.pos ld)).trans_le (Nat.pow_le_pow_left pq.le _)
  have locp:=OMA.ComplementaryLocal245212.moments hp a
  have locq:=OMA.ComplementaryLocal245212.moments hq d
  have ident:=OMA.CofactorPairPole245212.tails (W h) (σ 1 h) ((h:ℤ)*σ 0 h) p q
    (a+1) (d+1) ((p:ℤ)^a) ((q:ℤ)^d) (W (p^a)) (W (q^d)) (σ 1 (p^a)) (σ 1 (q^d))
    locp.2 locq.2 locp.1 locq.1 (OMA.CofactorPairPole245212.balance hh hp hq cp cq pq.ne eqn)
  apply squeeze (p:=(p:ℤ)) (q:=(q:ℤ)) (M:=(M:ℤ)) (by exact_mod_cast pq.le)
    rfl rfl (by exact_mod_cast a0) (by positivity) (by exact_mod_cast Nat.one_le_pow a p hp.pos)
    (by exact_mod_cast Nat.one_le_pow d q hq.pos) (by omega)
    (by exact_mod_cast Nat.succ_le_succ bound.1) (by exact_mod_cast Nat.succ_le_succ bound.2)
    _ _ (by omega) _ _ ident
  · simp only [add_sub_cancel_right];exact_mod_cast mass.trans (Nat.mul_le_mul_left A la)
  · simp only [add_sub_cancel_right];exact_mod_cast mass.trans (Nat.mul_le_mul_left A ld)
  · dsimp [cost] at pa;exact_mod_cast pa
  · dsimp [cost] at qd;exact_mod_cast qd

end OMA.CofactorPairRounding245212

end

section

/- A complete positive certificate runs finite integer tables for the
shape h·p^a·q^d. A zero Euler denominator is left unresolved. No bound
on the exponents or primes is an input to the resulting theorem. -/
namespace OMA.CofactorEulerPair245212
open Nat ArithmeticFunction OMA.Smooth245212
open scoped ArithmeticFunction.sigma
open OMA.Large245212 (moments)

def every (l r : ℕ) (f : ℕ→Bool) := (List.range' l (r+1-l)).all f

theorem checked {l r i : ℕ} {f : ℕ→Bool} (yes : every l r f=true)
    (lo : l ≤ i) (hi : i ≤ r) : f i=true :=
  List.all_eq_true.mp yes i (List.mem_range'_1.mpr ⟨lo,by omega⟩)

def movingRow (A S T p e : ℕ) := OMA.PairExtension245212.free (p+1)
  (A*OMA.Large245212.wt p e) (S*OMA.Large245212.sig p e) (T*OMA.Large245212.tax p e)

theorem moving_row_sound {h p q a d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (oq : q≠2) (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (dp : 0<d)
    (yes : movingRow (W h) (σ 1 h) (h*σ 0 h) p a=true) :
    OeisA245212.a (h*p^a*q^d)≠(σ 1 (h*p^a*q^d):ℤ) := by
  obtain ⟨ys,xw⟩ := OMA.Large245212.moments hp a
  have pp:=hp.pos
  have cop:=cp.pow_right a
  apply OMA.PairExtension245212.free_sound (by positivity) hq oq
    (cq.mul_left (((coprime_primes hp hq).mpr pq.ne).pow_left a)) dp pq
  rw [w_mult.map_mul_of_coprime cop,isMultiplicative_sigma.map_mul_of_coprime cop,
    isMultiplicative_sigma.map_mul_of_coprime cop,sigma_zero_apply_prime_pow hp]
  simpa only [movingRow,ys,xw,OMA.Large245212.tax,mul_assoc,mul_left_comm,mul_comm] using yes

def finitePair (h A S T p q : ℕ) : Bool :=
  let floor:=2*T*(p-1)*(q-1)
  let top:=A*p*q
  if ¬q.Prime ∨ ¬h.Coprime q ∨ top<floor then true else
  if top=floor then false else
  let E:=2*A*(p+q)/(top-floor)
  let endAt:=min E (OMA.CofactorPairRounding245212.threshold h A S p q E)
  table A S T p q endAt && table A S T q p endAt

def nextPrime (h A S T p : ℕ) : Bool :=
  if ¬p.Prime ∨ ¬h.Coprime p then true else
  let c:=2*T*(p-1)
  let b:=A*p
  if c<b then every 1 (2*A/(b-c)) (movingRow A S T p) else
  if b<c then every (p+1) (c/(c-b)) (finitePair h A S T p) else false

def decidePair (h A S T : ℕ) :=
  every 3 (1+3*A/(2*T-A)) (nextPrime h A S T)

theorem original_at_prime {h p q a d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (op : 3≤p) (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q)
    (ap : 0<a) (dp : 0<d) (sub : W h+σ 1 h≤2*(h*σ 0 h))
    (row : nextPrime h (W h) (σ 1 h) (h*σ 0 h) p=true) :
    OeisA245212.a (h*p^a*q^d)≠(σ 1 (h*p^a*q^d):ℤ) := by
  intro eqn
  let A:=W h
  let S:=σ 1 h
  let T:=h*σ 0 h
  change A+S≤2*T at sub
  obtain ⟨c,b⟩:=original_cap hh hp hq cp cq pq.ne ap sub eqn
  change 2*T*(p-1)*(q-1)≤A*p*q at c
  change (A:ℚ)*(X p (some a)*X q (some d))<2*(T:ℚ) at b
  have bcast : (A:ℚ)*(X p (some a)*X q (some d))<((2*T:ℕ):ℚ) := by simpa using b
  change nextPrime h A S T p=true at row
  have valid : ¬(¬p.Prime ∨ ¬h.Coprime p) := by tauto
  rw [nextPrime,if_neg valid] at row
  by_cases l : 2*T*(p-1)<A*p
  · rw [if_pos l] at row
    have e := short_first hp hq l bcast
    exact moving_row_sound hh hp hq (by omega) cp cq pq dp (checked row ap (by omega)) eqn
  · rw [if_neg l] at row
    by_cases r : A*p<2*T*(p-1)
    · rw [if_pos r] at row
      have capQ := second_bound hq.one_lt r c
      have point := checked row pq capQ
      have eligible : ¬(¬q.Prime ∨ ¬h.Coprime q ∨ A*p*q<2*T*(p-1)*(q-1)) := by
        have bound := not_lt_of_ge c
        tauto
      rw [finitePair,if_neg eligible] at point
      by_cases same : A*p*q=2*T*(p-1)*(q-1)
      · simp [same] at point
      · rw [if_neg same,Bool.and_eq_true] at point
        have fit := short_pair hp hq (lt_of_le_of_ne c (Ne.symm same)) bcast
        have bounded := Nat.le_trans (Nat.le_succ _) fit
        have smaller := OMA.CofactorPairRounding245212.shortened hh hp hq op cp cq pq ap dp bounded eqn
        exact table_sound hh hp hq (by omega) (by omega) cp cq pq.ne ap dp
          (le_min bounded smaller.le) point.1 point.2 eqn
    · simp [r] at row

theorem original_of_decision {h p q a d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (op : 3≤p) (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q)
    (ap : 0<a) (dp : 0<d) (sub : W h+σ 1 h≤2*(h*σ 0 h))
    (yes : decidePair h (W h) (σ 1 h) (h*σ 0 h)=true) :
    OeisA245212.a (h*p^a*q^d)≠(σ 1 (h*p^a*q^d):ℤ) := by
  intro eqn
  have bound := (original_cap hh hp hq cp cq pq.ne ap sub eqn).1
  have sp := sigma_pos 1 h hh.ne'
  have small := first_bound hp.one_lt pq.le (by omega : W h<2*(h*σ 0 h)) bound
  exact original_at_prime hh hp hq op cp cq pq ap dp sub (checked yes op small) eqn

end OMA.CofactorEulerPair245212

end

section

/- A two-prime certificate for a supercritical divisor cofactor. -/
namespace OMA.RankThreeFourSmallBounds245212
open Nat OMA.Smooth245212
open OMA.PairHeight245212 (scaledX)
open OMA.FixedExponents245212 (y_pos)

def Bal (A S H p q a d : ℕ) :=
  (A:ℚ)*(X p (some a)*X q (some d))+(S:ℚ)*(Y p (some a)*Y q (some d))=H

theorem strict {A S H p q a d : ℕ} (hp : p.Prime) (hq : q.Prime) (sp : 0<S)
    (eq : Bal A S H p q a d) : (A:ℚ)*(X p (some a)*X q (some d))<H := by
  have pos := mul_pos (by exact_mod_cast sp : (0:ℚ)<S)
    (mul_pos (OMA.FixedExponents245212.y_pos hp a) (OMA.FixedExponents245212.y_pos hq d))
  unfold Bal at eq
  linarith

/-- On the low side of the fixed pair's Euler limit, the second exponent
is bounded even if the two integer Euler numerators agree. -/
theorem under_pair {A S H p q a d : ℕ} (hp : p.Prime) (hq : q.Prime) (ap : 0<A)
    (eq : Bal A S H p q a d) (under : A*p*q≤H*(p-1)*(q-1)) :
    d+1≤2*(A+S*(p-1)*(q-1))/(A*q) := by
  let u:=p-1
  let v:=q-1
  let y:=Y p (some a)
  let z:=Y q (some d)
  have y0 : 0<y := OMA.FixedExponents245212.y_pos hp _
  have z0 : 0<z := OMA.FixedExponents245212.y_pos hq _
  have id := congrArg₂ (·*·) (OMA.PairHeight245212.scaledX p hp.one_lt (some a))
    (OMA.PairHeight245212.scaledX q hq.one_lt (some d))
  change X p (some a)*u*(X q (some d)*v)=((p:ℚ)-y)*((q:ℚ)-z) at id
  unfold Bal at eq
  change (A:ℚ)*_+S*(y*z)=H at eq
  have bound : (A:ℚ)*p*q≤H*u*v := by exact_mod_cast under
  have first : (A:ℚ)*q*y≤(A+S*u*v)*z*y := by
    nlinarith only [bound,congrArg (fun t:ℚ=>t*u*v) eq,congrArg ((A:ℚ)*·) id,
      mul_nonneg (show (0:ℚ)≤A*p by positivity) z0.le]
  have one := le_of_mul_le_mul_right first y0
  have two : z*((d:ℚ)+1)≤2 := (OMA.CapOrder245212.y_short hq d).le
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos ap hq.pos)).mpr
  change (d+1)*(A*q)≤2*(A+S*u*v)
  exact_mod_cast (show ((d:ℚ)+1)*(A*q)≤2*(A+S*u*v) by
    nlinarith only [mul_le_mul_of_nonneg_right one (show (0:ℚ)≤d+1 by positivity),
      mul_le_mul_of_nonneg_left two (show (0:ℚ)≤A+S*u*v by positivity)])

/-- On the low side of the one-prime limit, separate a short first
exponent from a bounded second prime. -/
theorem under_first {A S H p q a d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (eq : Bal A S H p q a d) (under : A*p<H*(p-1)) :
    a+1≤4*S*(p-1)/(H*(p-1)-A*p) ∨ q≤1+2*A*p/(H*(p-1)-A*p) := by
  let u:=p-1
  let v:=q-1
  let G:=H*u-A*p
  let y:=Y p (some a)
  let z:=Y q (some d)
  have y0 : 0≤y := y_nonneg hp.one_lt _
  have z0 : 0≤z := y_nonneg hq.one_lt _
  have u0 : 0<u := Nat.sub_pos_of_lt hp.one_lt
  have v0 : 0<v := Nat.sub_pos_of_lt hq.one_lt
  have g0 : 0<G := Nat.sub_pos_of_lt under
  have gs : (G:ℚ)+A*p=H*u := by exact_mod_cast Nat.sub_add_cancel under.le
  have y2 : y*((a:ℚ)+1)≤2 := (OMA.CapOrder245212.y_short hp a).le
  have z1 : z≤1 := y_one hq.one_lt _
  have id := congrArg₂ (·*·) (OMA.PairHeight245212.scaledX p hp.one_lt (some a))
    (OMA.PairHeight245212.scaledX q hq.one_lt (some d))
  change X p (some a)*u*(X q (some d)*v)=((p:ℚ)-y)*((q:ℚ)-z) at id
  have xx : ((p:ℚ)-y)*(q-z)≤p*q := mul_le_mul (by linarith) (by linarith)
    (sub_nonneg.mpr (z1.trans (by exact_mod_cast hq.one_le : (1:ℚ)≤q)))
    (Nat.cast_nonneg _)
  have yz : y*z≤y := mul_le_of_le_one_right y0 z1
  have qv : (q:ℚ)=(v:ℚ)+1 := by exact_mod_cast (show q=v+1 by dsimp [v];omega)
  unfold Bal at eq
  change (A:ℚ)*_+S*(y*z)=H at eq
  have sum : (G:ℚ)*v≤A*p+S*y*u*v := by
    nlinarith only [congrArg (fun t:ℚ=>t*u*v) eq,congrArg ((A:ℚ)*·) id,
      mul_le_mul_of_nonneg_left xx (Nat.cast_nonneg A : (0:ℚ)≤A),
      mul_le_mul_of_nonneg_left yz (show (0:ℚ)≤S*u*v by positivity),
      congrArg (fun t:ℚ => t*v) gs,congrArg (fun t:ℚ => A*p*t) qv]
  by_cases b : (a+1)*G≤4*S*u
  · exact Or.inl ((Nat.le_div_iff_mul_le g0).mpr b)
  right
  have neg : 4*(S:ℚ)*u<((a:ℚ)+1)*G := by exact_mod_cast lt_of_not_ge b
  have sy : 2*(S:ℚ)*y*u≤G := by
    apply le_of_mul_le_mul_right (a:=(a:ℚ)+1) _ (by positivity)
    nlinarith only [neg,mul_le_mul_of_nonneg_left y2 (show (0:ℚ)≤2*S*u by positivity)]
  have cap : v*G≤2*A*p := by
    exact_mod_cast (show (v:ℚ)*G≤2*A*p by
      nlinarith only [sum,mul_le_mul_of_nonneg_right sy (Nat.cast_nonneg v)])
  have low := (Nat.le_div_iff_mul_le g0).mpr cap
  change q≤1+2*A*p/G
  dsimp [v] at low
  omega

end OMA.RankThreeFourSmallBounds245212

end

section

/- Check short intervals separately and join them without reducing the
boolean arithmetic again. All endpoints are checked in the kernel. -/
namespace OMA.RankThreeMiddle245212
open OMA.CofactorEulerPair245212

theorem joinEvery {f : ℕ→Bool} {a b c : ℕ}
    (left : every a b f=true) (right : every (b+1) c f=true) :
    every a c f=true := by
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨lo,up⟩:=List.mem_range'_1.mp hi
  by_cases e : i≤b
  · exact List.all_eq_true.mp left i (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  · exact List.all_eq_true.mp right i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end OMA.RankThreeMiddle245212

end

section

/- Exact replacement for huge reverse-digit powers. A prime-power
congruence rejects an impossible exponent before evaluating the power. -/
namespace OMA.CofactorGuardFast245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.CofactorEulerPair245212 OMA.PairExtension245212
open OMA.Large245212 (moments)
open scoped ArithmeticFunction.sigma

def magnitude (A S q : ℕ) := ((A:ℤ)-((q:ℤ)-1)*(S:ℤ)).natAbs

private theorem divides {A S T p f : ℕ} (hp : p.Prime) (ok : permitted A S T p f=true) :
    p^f ∣ magnitude A S p := by
  obtain ⟨sval,wval⟩:=OMA.Large245212.moments hp f
  simp only [permitted,Bool.and_eq_true,decide_eq_true_eq] at ok
  have balance:=ok.2
  rw [sval,wval] at balance
  have van : (p:ZMod (p^f))^f=0 := by rw [←Nat.cast_pow];exact ZMod.natCast_self _
  have w:=congrArg (fun n:ℕ=>(n:ZMod (p^f))) (OMA.PrimePowerDiv245212.weighted hp f)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hp.pos,Nat.cast_one,Nat.cast_pow,van,mul_zero] at w
  have s : ((p:ZMod (p^f))-1)*(σ 1 (p^f):ℕ) = -1 := by
    rw [sigma_one_apply_prime_pow hp]
    simp only [Nat.cast_sum,Nat.cast_pow]
    rw [mul_comm,geom_sum_mul,pow_succ,van,zero_mul,zero_sub]
  have bb:=congrArg (fun n:ℕ=>(n:ZMod (p^f))) balance
  simp only [OMA.Large245212.tax,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,van,mul_zero] at bb
  have iv : ((p^f:ℕ):ℤ) ∣ (A:ℤ)-((p:ℤ)-1)*(S:ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^f)).mp
    push_cast
    linear_combination ((p:ZMod (p^f))-1)^2*bb - (A:ZMod (p^f))*((p:ZMod (p^f))-1)*w +
      ((A:ZMod (p^f))-((p:ZMod (p^f))-1)*(S:ZMod (p^f)))*s
  simpa [magnitude] using Int.natAbs_dvd_natAbs.mpr iv

def fastKnown (A S T q : ℕ) : Bool :=
  let C:=OMA.ReverseDigit245212.numerator q A S
  let D:=OMA.ReverseDigit245212.denominator q A T
  if ¬q∣A+S ∨ D=0 then true else
    let f:=(⌊C/D⌋-1).toNat
    let N:=magnitude A S q
    decide (0<N ∧ N.log2<f) || !permitted A S T q f

theorem fastKnown_eq {A S T q : ℕ} (hq : q.Prime) : fastKnown A S T q=known A S T q := by
  simp only [fastKnown,known]
  split
  · rfl
  · let f:=(⌊OMA.ReverseDigit245212.numerator q A S / OMA.ReverseDigit245212.denominator q A T⌋-1).toNat
    let N:=magnitude A S q
    change (decide (0<N ∧ N.log2<f) || !permitted A S T q f)=(!permitted A S T q f)
    by_cases yes : permitted A S T q f=true
    · have impossible : ¬(0<N ∧ N.log2<f) := by
        rintro ⟨pos,small⟩
        have bound := Nat.le_of_dvd pos (divides hq yes)
        have two := (Nat.pow_le_pow_left hq.two_le f).trans bound
        have low := (Nat.le_log_iff_pow_le (by decide : 1<2) pos.ne').mpr two
        rw [Nat.log2_eq_log_two] at small
        omega
      simp [impossible]
    · simp [Bool.eq_false_iff.mpr yes]

def fastRow (A S T p q e : ℕ) := fastKnown (A*OMA.Large245212.wt p e)
  (S*OMA.Large245212.sig p e) (T*OMA.Large245212.tax p e) q

def fastTable (A S T p q E : ℕ) := (List.range E).all fun i=>fastRow A S T p q (i+1)

theorem tables {A S T p q E : ℕ} (hq : q.Prime) : fastTable A S T p q E=table A S T p q E := by
  simp only [fastTable,table,fastRow,row,fastKnown_eq hq]

def fastPair (h A S T p q : ℕ) : Bool :=
  let floor:=2*T*(p-1)*(q-1)
  let top:=A*p*q
  if ¬q.Prime ∨ ¬h.Coprime q ∨ top<floor then true else
  if top=floor then false else
  let E:=2*A*(p+q)/(top-floor)
  let endAt:=min E (OMA.CofactorPairRounding245212.threshold h A S p q E)
  fastTable A S T p q endAt && fastTable A S T q p endAt

theorem pairs {h A S T p : ℕ} (hp : p.Prime) : fastPair h A S T p=finitePair h A S T p := by
  funext q
  by_cases hq : q.Prime
  · simp only [fastPair,finitePair,tables hp,tables hq]
  · simp [fastPair,finitePair,hq]

theorem restore {l r h A S T p : ℕ} (hp : p.Prime)
    (yes : every l r (fastPair h A S T p)=true) : every l r (finitePair h A S T p)=true := by
  simpa only [pairs hp] using yes

end OMA.CofactorGuardFast245212

end

section

/- All integer checks for two new odd primes after a fixed weighted cofactor. -/
namespace OMA.RankThreeFourSmallDecision245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.CofactorEulerPair245212
open OMA.RankThreeFourSmallBounds245212 OMA.CofactorGuardFast245212
open scoped ArithmeticFunction.sigma
open OMA.Large245212 (force)
open OMA.Large245212 (moments)
open OMA.PairExtension245212 (fit)
open OMA.CofactorGuardFast245212 (tables)
open OMA.CofactorEulerPair245212 (checked)

def fixedPair (h A S T p q : ℕ) : Bool :=
  if ¬q.Prime ∨ ¬h.Coprime q then true else
  if 2*T*(p-1)*(q-1)<A*p*q then fastPair h A S T p q else
    fastTable A S T q p (2*(A+S*(p-1)*(q-1))/(A*q))

theorem pair_sound {h p q a d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime) (op : 3≤p)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (ap : 0<a) (dp : 0<d)
    (ck : fixedPair h (W h) (σ 1 h) (h*σ 0 h) p q=true) :
    OeisA245212.a (h*p^a*q^d)≠(σ 1 (h*p^a*q^d):ℤ) := by
  intro eqn
  let A:=W h
  let S:=σ 1 h
  let T:=h*σ 0 h
  have b : Bal A S (2*T) p q a d := by
    simpa [A,S,T,Bal] using normalized hh hp hq cp cq pq.ne eqn
  have az : 0<A := by
    dsimp [A];rw [w_apply]
    exact Finset.sum_pos' (fun _ _=>Nat.zero_le _) ⟨1,Nat.one_mem_divisors.mpr hh.ne',by simp⟩
  have sz : 0<S := sigma_pos 1 h hh.ne'
  change fixedPair h A S T p q=true at ck
  have eligible : ¬(¬q.Prime ∨ ¬h.Coprime q) := by tauto
  rw [fixedPair,if_neg eligible] at ck
  by_cases pos : 2*T*(p-1)*(q-1)<A*p*q
  · rw [if_pos pos,pairs hp] at ck
    have elig : ¬(¬q.Prime ∨ ¬h.Coprime q ∨ A*p*q<2*T*(p-1)*(q-1)) := by
      have n := not_lt.mpr pos.le;tauto
    rw [finitePair,if_neg elig,if_neg pos.ne.symm,Bool.and_eq_true] at ck
    have e:=short_pair hp hq pos (strict hp hq sz b)
    have raw := (Nat.le_succ _).trans e
    have l := OMA.CofactorPairRounding245212.shortened hh hp hq op cp cq pq ap dp raw eqn
    exact table_sound hh hp hq (by omega) (by omega) cp cq pq.ne ap dp (le_min raw l.le) ck.1 ck.2 eqn
  · rw [if_neg pos,OMA.CofactorGuardFast245212.tables hp] at ck
    have ed:=under_pair hp hq az b (by omega)
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero dp.ne'
    have one:=List.all_eq_true.mp ck j (List.mem_range.mpr (by omega))
    have kill:=row_sound hh hq hp (by omega) cq cp pq.ne.symm ap one
    exact kill (by rwa [mul_right_comm h])

def freeTo (R A S T D : ℕ) : Bool := every 1 D fun d=>
  let q:=OMA.Large245212.candidate A S T d
  decide (OMA.LastDigit245212.denom A S T d=0 ∨ q<R) || !OMA.PairExtension245212.permitted A S T q d

theorem freeTo_sound {m q d R D : ℕ} (mp : 0 < m) (hq : q.Prime) (cop : m.Coprime q)
    (dp : 0<d) (lo : R≤q) (hi : d≤D) (eqn : OeisA245212.a (m*q^d)=(σ 1 (m*q^d):ℤ)) :
    freeTo R (W m) (σ 1 m) (m*σ 0 m) D≠true := by
  intro ck
  obtain ⟨pos,low,high,_⟩:=OMA.LastDigit245212.balance_digits mp hq cop dp eqn
  have val := OMA.Large245212.force (sigma_pos 1 m mp.ne') hq.one_lt pos low high
  have done_ := OMA.CofactorEulerPair245212.checked ck dp hi
  simp [val,pos.ne',Nat.not_lt_of_ge lo,OMA.PairExtension245212.fit mp hq cop dp eqn] at done_

def moving (R D A S T p b : ℕ) := freeTo R (A*OMA.Large245212.wt p b)
  (S*OMA.Large245212.sig p b) (T*OMA.Large245212.tax p b) D

theorem moving_sound {h p q a d R D : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q)
    (dp : 0<d) (lo : R≤q) (hi : d≤D)
    (ck : moving R D (W h) (σ 1 h) (h*σ 0 h) p a=true) :
    OeisA245212.a (h*p^a*q^d)≠(σ 1 (h*p^a*q^d):ℤ) := by
  intro eqn
  obtain ⟨sg,wt⟩:=OMA.Large245212.moments hp a
  have cop:=cp.pow_right a
  have pp:=hp.pos
  apply freeTo_sound (by positivity : 0<h*p^a) hq
    (cq.mul_left (((coprime_primes hp hq).mpr pq.ne).pow_left a)) dp lo hi eqn
  rw [w_mult.map_mul_of_coprime cop,isMultiplicative_sigma.map_mul_of_coprime cop,
    isMultiplicative_sigma.map_mul_of_coprime cop,sigma_zero_apply_prime_pow hp]
  simpa only [moving,wt,sg,OMA.Large245212.tax,mul_assoc,mul_comm,mul_left_comm] using ck

def lenD (A S p : ℕ) := 2*(A+S*(p-1))/A
def lenB (A S T p : ℕ) := 4*S*(p-1)/(2*T*(p-1)-A*p)
def capQ (A T p : ℕ) := 1+2*A*p/(2*T*(p-1)-A*p)
def atPrime (h A S T p : ℕ) : Bool :=
  if ¬p.Prime ∨ ¬h.Coprime p then true else
  if 2*T*(p-1)<A*p then every 1 (2*A/(A*p-2*T*(p-1))) (movingRow A S T p) else
  if A*p<2*T*(p-1) then
    every (p+1) (capQ A T p) (fixedPair h A S T p) &&
    every 1 (lenB A S T p) (moving (max (p+1) (capQ A T p+1)) (lenD A S p) A S T p)
  else false

theorem prime_sound {h p q a d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime) (op : 3≤p)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (ap : 0<a) (dp : 0<d)
    (ck : atPrime h (W h) (σ 1 h) (h*σ 0 h) p=true) :
    OeisA245212.a (h*p^a*q^d)≠(σ 1 (h*p^a*q^d):ℤ) := by
  intro eqn
  let A:=W h
  let S:=σ 1 h
  let T:=h*σ 0 h
  have b : Bal A S (2*T) p q a d := by
    simpa [A,S,T,Bal] using normalized hh hp hq cp cq pq.ne eqn
  have az : 0<A := by
    dsimp [A];rw [w_apply]
    exact Finset.sum_pos' (fun _ _=>Nat.zero_le _) ⟨1,Nat.one_mem_divisors.mpr hh.ne',by simp⟩
  have sz : 0<S := sigma_pos 1 h hh.ne'
  change atPrime h A S T p=true at ck
  have elig : ¬(¬p.Prime ∨ ¬h.Coprime p) := by tauto
  rw [atPrime,if_neg elig] at ck
  by_cases high : 2*T*(p-1)<A*p
  · rw [if_pos high] at ck
    have sh:=short_first hp hq high (strict hp hq sz b)
    exact moving_row_sound hh hp hq (by omega) cp cq pq dp (OMA.CofactorEulerPair245212.checked ck ap (by omega)) eqn
  rw [if_neg high] at ck
  by_cases under : A*p<2*T*(p-1)
  · rw [if_pos under,Bool.and_eq_true] at ck
    by_cases qr : q≤capQ A T p
    · exact pair_sound hh hp hq op cp cq pq ap dp (OMA.CofactorEulerPair245212.checked ck.1 pq qr) eqn
    have sh := under_first hp hq b under
    have eb : a≤lenB A S T p := by change a≤4*S*(p-1)/_; change ¬q≤1+2*A*p/_ at qr; omega
    have low : A*p*q≤2*T*(p-1)*(q-1) := by
      let G:=2*T*(p-1)-A*p
      have val:=Nat.sub_add_cancel under.le
      have gs : 0<G := Nat.sub_pos_of_lt under
      have qq : 2*A*p/G+1≤q-1 := by change ¬q≤1+2*A*p/G at qr;omega
      have less := (Nat.div_lt_iff_lt_mul gs).mp (by omega : 2*A*p/G<q-1)
      have v:=Nat.sub_add_cancel (by omega : 1≤q)
      nlinarith only [less,congrArg (·*(q-1)) val,congrArg (A*p*·) v,Nat.zero_le (A*p)]
    have ed:=(Nat.le_div_iff_mul_le (Nat.mul_pos az hq.pos)).mp (under_pair hp hq az b low)
    have grow : (d+1)*(A*q)≤(2*(A+S*(p-1)))*q := by
      nlinarith only [ed,Nat.mul_le_mul_left (S*(p-1)) (Nat.sub_le q 1),
        Nat.le_mul_of_pos_right A hq.pos]
    have e0 : (d+1)*A≤2*(A+S*(p-1)) := Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using grow) hq.pos
    have small : d≤lenD A S p := (Nat.le_succ _).trans ((Nat.le_div_iff_mul_le az).mpr e0)
    exact moving_sound hh hp hq cp cq pq dp (max_le pq (by omega)) small
      (OMA.CofactorEulerPair245212.checked ck.2 ap eb) eqn
  · simp [under] at ck

end OMA.RankThreeFourSmallDecision245212

end

section

/- A logarithmic upper bound for both complementary exponents, using
the smaller actual prime as logarithm base. -/
namespace OMA.RankThreeFourSmallDegree245212
open Nat Finset ArithmeticFunction OMA.Smooth245212
open scoped ArithmeticFunction.sigma
open OMA.CapOrder245212 (geom)

def degree (A S base z E : ℕ) :=
  (Nat.log base z+1)*E+Nat.log base (2*(A*(E+1)+S))+2

theorem one {h p q e f E base z : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p≠q) (oq : q≠2) (fp : 0<f)
    (bp : 1<base) (bq : base≤q) (pz : p≤z) (small : e≤E)
    (eqn : OeisA245212.a (h*p^e*q^f)=(σ 1 (h*p^e*q^f):ℤ)) :
    f≤degree (W h) (σ 1 h) base z E := by
  let A:=W h
  let S:=σ 1 h
  let J:=Nat.log base z+1
  let C:=2*(A*(E+1)+S)
  have pp:=hp.pos
  have pos : 0<h*p^e := by positivity
  have eb := OMA.PairExtension245212.last_log_base pos hq oq
    (cq.mul_left (((coprime_primes hp hq).mpr pq).pow_left _)) bp bq fp eqn
  have norm : σ 1 (p^e)<2*p^e := by
    rw [sigma_one_apply_prime_pow hp]
    exact OMA.CapOrder245212.geom p hp.one_lt e
  have w : W (p^e)≤(e+1)*(σ 1 (p^e)) := by
    rw [w_pow hp,sigma_one_apply_prime_pow hp,Finset.mul_sum]
    exact sum_le_sum fun j hj => by
      have le:=show j+1≤e+1 by have := mem_range.mp hj;omega
      simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (p^j) le
  have c:=cp.pow_right e
  have mass : W (h*p^e)+σ 1 (h*p^e)≤C*p^e := by
    rw [w_mult.map_mul_of_coprime c,isMultiplicative_sigma.map_mul_of_coprime c]
    change A*W (p^e)+S*(σ 1 (p^e))≤2*(A*(E+1)+S)*p^e
    nlinarith only [Nat.mul_le_mul_left A w,Nat.mul_le_mul_left (A*(e+1)+S) norm.le,
      Nat.mul_le_mul_right (2*A*p^e) (Nat.succ_le_succ small)]
  have under := Nat.lt_pow_succ_log_self bp C
  have zlim : z≤base^J := (Nat.lt_pow_succ_log_self bp _).le
  have pmax : p^e≤base^(J*E) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (pz.trans zlim) e).trans (Nat.pow_le_pow_right (by positivity) small)
  have upper : W (h*p^e)+σ 1 (h*p^e)<base^(J*E+(Nat.log base C+1)) := by
    rw [pow_add,mul_comm (base^(J*E))]
    exact mass.trans_lt (Nat.mul_lt_mul_of_lt_of_le under pmax (pow_pos (by omega) _))
  have plus : 0<W (h*p^e)+σ 1 (h*p^e) := by have := sigma_pos 1 _ pos.ne';omega
  have cap:=(Nat.log_lt_iff_lt_pow bp plus.ne').mpr upper
  change f≤J*E+Nat.log base C+2
  omega

theorem both {h p q a d E : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime) (op : 3≤p)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (ap : 0<a) (dp : 0<d)
    (small : min a d≤E) (eqn : OeisA245212.a (h*p^a*q^d)=(σ 1 (h*p^a*q^d):ℤ)) :
    a≤degree (W h) (σ 1 h) p q E ∧ d≤degree (W h) (σ 1 h) p q E := by
  have ee : E≤degree (W h) (σ 1 h) p q E := by
    unfold degree; rw [Nat.add_mul,one_mul];omega
  rcases le_total a d with ha|hd
  · rw [min_eq_left ha] at small
    exact ⟨small.trans ee,one hh hp hq cp cq pq.ne (by omega) dp hp.one_lt pq.le pq.le small eqn⟩
  · rw [min_eq_right hd] at small
    have flip : OeisA245212.a (h*q^d*p^a)=(σ 1 (h*q^d*p^a):ℤ) := by rwa [mul_right_comm]
    exact ⟨one hh hq hp cq cp pq.ne.symm (by omega) ap hp.one_lt le_rfl le_rfl small flip,small.trans ee⟩
end OMA.RankThreeFourSmallDegree245212

end

section

/- A nonzero rounded integer forces a logarithmic small exponent, even
when the two first-order coefficients have opposite signs. -/
namespace OMA.RankThreeFourSmallSeparation245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.CofactorPairPole245212
open scoped ArithmeticFunction.sigma

def cost (A S z M : ℕ) := 2*(A*(M+1)*z^2+z*(A+S*z^2))+A+S*z^2

theorem separated' {A S T p q B C : ℕ} (hq : q.Prime) (op : 2≤p) (pq : p<q)
    (hb : 0<B) (hc : 0<C) (qt : ¬q∣2*T) (qb : B<q) (qc : C<q) :
    defect A S T p q B C≠0 := by
  intro zero
  let : Fact q.Prime := ⟨hq⟩
  have congr := congrArg (fun n:ℤ=>(n:ZMod q)) zero
  unfold defect at congr
  push_cast at congr
  simp only [ZMod.natCast_self] at congr
  have eq : ((2*T:ℕ):ZMod q)*B*C*((p:ZMod q)-1)^2=0 := by push_cast;linear_combination congr
  have nz (n : ℕ) (lo : 0<n) (hi : n<q) : (n:ZMod q)≠0 :=
    fun h=>Nat.not_dvd_of_pos_of_lt lo hi ((ZMod.natCast_eq_zero_iff n q).mp h)
  have pn : (p:ZMod q)-1≠0 := by
    rw [←Nat.cast_one,←Nat.cast_sub (by omega : 1≤p)];exact nz _ (by omega) (by omega)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero ((ZMod.natCast_eq_zero_iff _ _).not.mpr qt)
    (nz _ hb qb)) (nz _ hc qc)) (pow_ne_zero _ pn)) eq

private theorem squeeze {N x y w P Q X L : ℤ} (nz : N≠0) (p : 1≤P) (q : 1≤Q)
    (a : |x|≤X) (b : |y|≤X) (w0 : 0≤w) (wl : w≤L) (ident : N*P*Q=x*Q+y*P+w) :
    min P Q≤2*X+L := by
  have n : 1≤|N| := by have := abs_pos.mpr nz;omega
  have size : P*Q≤|x| * Q+|y| * P+w := calc
    _ ≤ |N*P*Q| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by omega : 0≤P),abs_of_nonneg (by omega : 0≤Q)]
      nlinarith only [mul_le_mul_of_nonneg_right n (mul_nonneg (by omega : 0≤P) (by omega : 0≤Q))]
    _ = |x*Q+y*P+w| := congrArg abs ident
    _ ≤ |x*Q+y*P| + |w| := abs_add_le _ _
    _ ≤ |x| * Q+|y| * P+w := by
      have u:=abs_add_le (x*Q) (y*P)
      rw [abs_mul,abs_mul,abs_of_nonneg (by omega : 0≤Q),abs_of_nonneg (by omega : 0≤P)] at u
      rw [abs_of_nonneg w0];omega
  have x0 : 0≤X := (abs_nonneg _).trans a
  have l0 : 0≤L := w0.trans wl
  have big : P*Q≤X*Q+X*P+L := by
    nlinarith only [size,mul_le_mul_of_nonneg_right a (by omega : 0≤Q),
      mul_le_mul_of_nonneg_right b (by omega : 0≤P),wl]
  rcases le_total P Q with pq|qp
  · rw [min_eq_left pq]
    apply le_of_mul_le_mul_right (a:=Q) _ (by omega)
    nlinarith only [big,mul_le_mul_of_nonneg_left pq x0,mul_le_mul_of_nonneg_left q l0]
  · rw [min_eq_right qp]
    apply le_of_mul_le_mul_right (a:=P) _ (by omega)
    nlinarith only [big,mul_le_mul_of_nonneg_left qp x0,mul_le_mul_of_nonneg_left p l0]

private theorem coeff {A S p q B M z : ℤ} (a : 0≤A) (s : 0≤S)
    (pp : 2≤p) (qp : 2≤q) (pz : p≤z) (qz : q≤z) (bp : 1≤B) (bm : B≤M+1) :
    |p*(A*(B*(p-1)-1)-S*(p-1)*(q-1))| ≤ A*(M+1)*z^2+z*(A+S*z^2) := by
  have prod : (p-1)*(q-1)≤z*z :=
    mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have pe : B*(p-1)≤(M+1)*z :=
    mul_le_mul bm (by omega) (by omega) (by omega)
  have pv : 1≤B*(p-1) := by nlinarith only [mul_nonneg (by omega : 0≤B-1) (by omega : 0≤p-2),pp,bp]
  have h : |A*(B*(p-1)-1)-S*(p-1)*(q-1)|≤A*(M+1)*z+(A+S*z^2) := by
    apply abs_le.mpr
    constructor <;> nlinarith only [
      mul_nonneg a (by omega : 0≤B*(p-1)-1),
      mul_le_mul_of_nonneg_left prod s, mul_le_mul_of_nonneg_left pe a,
      mul_nonneg s (mul_nonneg (by omega : 0≤p-1) (by omega : 0≤q-1)),
      mul_nonneg s (sq_nonneg z),mul_nonneg (mul_nonneg a (by omega : 0≤M+1)) (by omega : 0≤z),a]
  rw [abs_mul,abs_of_nonneg (by omega : 0≤p)]
  have g:=mul_le_mul pz h (abs_nonneg _) (by omega : 0≤z)
  exact g.trans_eq (by ring)

theorem small {h p q a d M : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q)
    (am : a≤M) (dm : d≤M) (qm : M+1<q) (qt : ¬q∣2*(h*σ 0 h))
    (eqn : OeisA245212.a (h*p^a*q^d)=(σ 1 (h*p^a*q^d):ℤ)) :
    min a d≤Nat.log p (cost (W h) (σ 1 h) q M) := by
  let A:=W h
  let S:=σ 1 h
  let T:=h*σ 0 h
  have nt:=separated' (A:=A) (S:=S) (T:=T) hq hp.two_le pq (Nat.succ_pos a)
    (Nat.succ_pos d) qt (by omega) (by omega)
  have f:=OMA.ComplementaryLocal245212.moments hp a
  have g:=OMA.ComplementaryLocal245212.moments hq d
  have id:=tails A S T p q (a+1) (d+1) ((p:ℤ)^a) ((q:ℤ)^d)
    (W (p^a)) (W (q^d)) (σ 1 (p^a)) (σ 1 (q^d)) f.2 g.2 f.1 g.1
    (balance hh hp hq cp cq pq.ne eqn)
  have x:=coeff (p:=(q:ℤ)) (q:=(p:ℤ)) (z:=(q:ℤ)) (A:=(A:ℤ)) (S:=(S:ℤ)) (M:=(M:ℤ)) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by exact_mod_cast hq.two_le) (by exact_mod_cast hp.two_le) (by rfl : (q:ℤ)≤q)
    (by exact_mod_cast pq.le) (by omega : 1≤(d:ℤ)+1) (by omega)
  have y:=coeff (p:=(p:ℤ)) (q:=(q:ℤ)) (z:=(q:ℤ)) (A:=(A:ℤ)) (S:=(S:ℤ)) (M:=(M:ℤ)) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by exact_mod_cast hp.two_le) (by exact_mod_cast hq.two_le) (by exact_mod_cast pq.le)
    (by rfl : (q:ℤ)≤q) (by omega : 1≤(a:ℤ)+1) (by omega)
  have ip : (2:ℤ)≤p := by exact_mod_cast hp.two_le
  have iq : (2:ℤ)≤q := by exact_mod_cast hq.two_le
  have ord : (p:ℤ)≤q := by exact_mod_cast pq.le
  have u : ((p:ℤ)-1)*(q-1)≤(q:ℤ)*q :=
    mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have wle : (A:ℤ)+(S:ℤ)*((p:ℤ)-1)*((q:ℤ)-1)≤A+S*(q:ℤ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left u (Int.natCast_nonneg S)]
  have n : defect A S T p q ((a:ℤ)+1) ((d:ℤ)+1)≠0 := by exact_mod_cast nt
  rw [mul_right_comm (S:ℤ) ((q:ℤ)-1) ((p:ℤ)-1)] at x
  have w0 : (0:ℤ)≤(A:ℤ)+(S:ℤ)*((p:ℤ)-1)*((q:ℤ)-1) := add_nonneg (Int.natCast_nonneg A)
    (mul_nonneg (mul_nonneg (Int.natCast_nonneg S) (by omega)) (by omega))
  have k:=squeeze (P:=(p:ℤ)^a) (Q:=(q:ℤ)^d) n (by exact_mod_cast Nat.one_le_pow a p hp.pos)
    (by exact_mod_cast Nat.one_le_pow d q hq.pos) x y w0 wle (by simpa only [add_assoc] using id)
  have result : min (p^a) (q^d)≤cost A S q M := by unfold cost;rw [Nat.add_assoc];exact_mod_cast k
  have pmin : p^(min a d)≤ min (p^a) (q^d) := le_min
    (Nat.pow_le_pow_right hp.pos (min_le_left _ _))
    ((Nat.pow_le_pow_right hp.pos (min_le_right _ _)).trans (Nat.pow_le_pow_left pq.le d))
  exact Nat.le_log_of_pow_le hp.one_lt (pmin.trans result)

end OMA.RankThreeFourSmallSeparation245212

end

section

/- Finite prime pairs need only a short exponent interval. A previously
excluded initial range of exponents may be skipped in the forward table. -/
namespace OMA.RankThreeFourSmallCut245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.CofactorEulerPair245212
open OMA.CofactorGuardFast245212 OMA.RankThreeFourSmallBounds245212
open scoped ArithmeticFunction.sigma
open OMA.CofactorEulerPair245212 (checked)

def initial (h A S T p q : ℕ) :=
  let E:=2*A*(p+q)/(A*p*q-2*T*(p-1)*(q-1))
  min E (OMA.CofactorPairRounding245212.threshold h A S p q E)

def horizon (h A S T p q : ℕ) :=
  let E:=initial h A S T p q
  let M:=OMA.RankThreeFourSmallDegree245212.degree A S p q E
  if M+1<q ∧ ¬q∣2*T then min E (Nat.log p (OMA.RankThreeFourSmallSeparation245212.cost A S q M)) else E

theorem horizon_sound {h p q a d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime) (op : 3≤p)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (ap : 0<a) (dp : 0<d)
    (big : 2*(h*σ 0 h)*(p-1)*(q-1)<W h*p*q)
    (eqn : OeisA245212.a (h*p^a*q^d)=(σ 1 (h*p^a*q^d):ℤ)) :
    min a d≤horizon h (W h) (σ 1 h) (h*σ 0 h) p q := by
  let A:=W h
  let S:=σ 1 h
  let T:=h*σ 0 h
  have b : Bal A S (2*T) p q a d := by simpa [A,S,T,Bal] using normalized hh hp hq cp cq pq.ne eqn
  have e:=short_pair hp hq big (strict hp hq (sigma_pos 1 h hh.ne') b)
  have raw:=(Nat.le_succ _).trans e
  have bound:=OMA.CofactorPairRounding245212.shortened hh hp hq op cp cq pq ap dp raw eqn
  have lo : min a d≤ initial h A S T p q := le_min raw bound.le
  obtain ⟨ab,db⟩:=OMA.RankThreeFourSmallDegree245212.both hh hp hq op cp cq pq ap dp lo eqn
  change min a d≤horizon h A S T p q
  unfold horizon
  dsimp only
  split
  next yes => exact le_min lo (OMA.RankThreeFourSmallSeparation245212.small hh hp hq cp cq pq ab db yes.1 yes.2 eqn)
  next _ => exact lo

def fixed (F h A S T p q : ℕ) :=
  if ¬q.Prime ∨ ¬h.Coprime q then true else
  if 2*T*(p-1)*(q-1)<A*p*q then
    let E:=horizon h A S T p q
    every (F+1) E (fastRow A S T p q) && every 1 E (fastRow A S T q p)
  else every 1 (2*(A+S*(p-1)*(q-1))/(A*q)) (fastRow A S T q p)

theorem fixed_sound {F h p q a d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime) (op : 3≤p)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (ap : F<a) (dp : 0<d)
    (ck : fixed F h (W h) (σ 1 h) (h*σ 0 h) p q=true) :
    OeisA245212.a (h*p^a*q^d)≠(σ 1 (h*p^a*q^d):ℤ) := by
  intro eqn
  let A:=W h
  let S:=σ 1 h
  let T:=h*σ 0 h
  have eligible : ¬(¬q.Prime ∨ ¬h.Coprime q) := by tauto
  have flip : OeisA245212.a (h*q^d*p^a)=(σ 1 (h*q^d*p^a):ℤ) := by rwa [mul_right_comm]
  have eqtable {x y e : ℕ} (pr : y.Prime) : fastRow A S T x y e=row A S T x y e := fastKnown_eq pr
  change fixed F h A S T p q=true at ck
  rw [fixed,if_neg eligible] at ck
  by_cases b : 2*T*(p-1)*(q-1)<A*p*q
  · rw [if_pos b,Bool.and_eq_true] at ck
    have bound:=horizon_sound hh hp hq op cp cq pq (by omega) dp b eqn
    rcases le_total a d with ad|da
    · rw [min_eq_left ad] at bound
      have z:=OMA.CofactorEulerPair245212.checked ck.1 ap bound
      exact row_sound hh hp hq (by omega) cp cq pq.ne dp ((eqtable hq) ▸ z) eqn
    · rw [min_eq_right da] at bound
      have z:=OMA.CofactorEulerPair245212.checked ck.2 dp bound
      exact row_sound hh hq hp (by omega) cq cp pq.ne.symm (by omega) ((eqtable hp) ▸ z) flip
  · rw [if_neg b] at ck
    have bal : Bal A S (2*T) p q a d := by simpa [A,S,T,Bal] using normalized hh hp hq cp cq pq.ne eqn
    have wp : 0<A := by
      dsimp [A];rw [w_apply]
      exact Finset.sum_pos' (fun _ _=>Nat.zero_le _) ⟨1,Nat.one_mem_divisors.mpr hh.ne',by simp⟩
    have lim:=under_pair hp hq wp bal (le_of_not_gt b)
    have z:=OMA.CofactorEulerPair245212.checked ck dp (Nat.le_trans (Nat.le_succ _) lim)
    exact row_sound hh hq hp (by omega) cq cp pq.ne.symm (by omega) ((eqtable hp) ▸ z) flip

end OMA.RankThreeFourSmallCut245212

end

section

/- Last-prime digit inequalities after separating the common large power
P=p^b. The two leading coefficients are affine in b+1. -/
namespace OMA.RankThreeFourSmallAffine245212
open Nat ArithmeticFunction OMA.Smooth245212
open scoped ArithmeticFunction.sigma

def du (A H p d : ℤ) := (d+1)*(p-1)*(H*(p-1)-A*p)
def dc (A S p d : ℤ) := p*((d+1)*A-S*(p-1))
def dr (A S p d : ℤ) := S*(p-1)-(d+1)*A
def nu (A p d : ℤ) := p*d*A*(p-1)
def nc (A S p d : ℤ) := p*(S*(p-1)-d*A)
def nr (A S p d : ℤ) := d*A-S*(p-1)

def starts (A S p R d : ℕ) :=
  Nat.log p (max (dr A S p d).natAbs (nr A S p d-((R:ℤ)-1)*dr A S p d).natAbs)+1

theorem inequalities {h p q b d R : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (dp : 0<d) (rq : R≤q)
    (big : starts (W h) (σ 1 h) p R d≤b)
    (eqn : OeisA245212.a (h*p^b*q^d)=(σ 1 (h*p^b*q^d):ℤ)) :
    let A:ℤ:=W h
    let S:ℤ:=σ 1 h
    let H:ℤ:=2*(h*σ 0 h:ℕ)
    let D:=du A H p d*(b+1)+dc A S p d
    let N:=nu A p d*(b+1)+nc A S p d
    0≤D ∧ ((R:ℤ)-1)*D≤N := by
  let A:ℤ:=W h
  let S:ℤ:=σ 1 h
  let H:ℤ:=2*(h*σ 0 h:ℕ)
  let P:ℤ:=(p:ℤ)^b
  let v:ℤ:=(p:ℤ)-1
  let D:=du A H p d*(b+1)+dc A S p d
  let N:=nu A p d*(b+1)+nc A S p d
  let D1:=dr A S p d
  let N1:=nr A S p d
  let V:=W (h*p^b)
  let Y:=σ 1 (h*p^b)
  let T:=(h*p^b)*σ 0 (h*p^b)
  let delta:=OMA.LastDigit245212.denom V Y T d
  have pp:=hp.pos
  have pos : 0<h*p^b := by positivity
  have cop:=(cq.mul_left (((coprime_primes hp hq).mpr pq.ne).pow_left b))
  obtain ⟨dpos,dlo,_,_⟩:=OMA.LastDigit245212.balance_digits pos hq cop dp eqn
  change 0<delta at dpos
  change delta*(q-1)<V*d+Y at dlo
  have subtract : delta+(V*(d+1)+Y)=2*T*(d+1) := Nat.sub_add_cancel
    (Nat.sub_pos_iff_lt.mp dpos).le
  have w : (V:ℤ)=A*W (p^b) := by
    simp only [V,A,w_mult.map_mul_of_coprime (cp.pow_right b),Nat.cast_mul]
  have s : (Y:ℤ)=S*σ 1 (p^b) := by
    simp only [Y,S,isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right b),Nat.cast_mul]
  have t : (2:ℤ)*T=H*(b+1)*P := by
    dsimp [T,H,P]
    rw [isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right b),sigma_zero_apply_prime_pow hp]
    push_cast;ring
  have loc:=OMA.ComplementaryLocal245212.moments hp b
  have sub : (delta:ℤ)+((V:ℤ)*(d+1)+Y)=2*T*(d+1) := by exact_mod_cast subtract
  have de : v^2*(delta:ℤ)=D*P+D1 := by
    rw [w,s,t] at sub
    dsimp [D,P,D1,v,du,dc,dr] at *
    linear_combination ((p:ℤ)-1)^2*sub - A*((d:ℤ)+1)*loc.2 - S*((p:ℤ)-1)*loc.1
  have ne : v^2*((V:ℤ)*d+Y)=N*P+N1 := by
    rw [w,s]
    dsimp [N,P,N1,v,nu,nc,nr]
    linear_combination A*(d:ℤ)*loc.2 + S*((p:ℤ)-1)*loc.1
  have qpos:=hq.pos
  have lower : (delta:ℤ)*((q:ℤ)-1)<V*d+Y := by
    zify [Nat.sub_le_sub_left qpos 0] at dlo
    simpa only [Nat.cast_sub (by omega : 1≤q),Nat.cast_one] using dlo
  have vpos : 0<v := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have gap : ((R:ℤ)-1)*(D*P+D1)<N*P+N1 := by
    have low := mul_lt_mul_of_pos_left lower (pow_pos vpos 2)
    have le := mul_le_mul_of_nonneg_right (by exact_mod_cast rq : (R:ℤ)≤q)
      (show 0≤v^2*(delta:ℤ) from mul_nonneg (sq_nonneg _) (Int.natCast_nonneg _))
    nlinarith only [low,le,congrArg (((R:ℤ)-1)*·) de,ne]
  have lowD : 0<D*P+D1 := by rw [←de]; exact mul_pos (sq_pos_of_pos
    (by dsimp [v]; exact sub_pos.mpr (by exact_mod_cast hp.one_lt))) (by exact_mod_cast dpos)
  have ppow : max D1.natAbs (N1-((R:ℤ)-1)*D1).natAbs<p^b :=
    (Nat.lt_pow_succ_log_self hp.one_lt _).trans_le (Nat.pow_le_pow_right hp.pos big)
  have vd : |D1|<P := by simpa [P] using (show (D1.natAbs:ℤ)<(p:ℤ)^b by
    exact_mod_cast (le_max_left _ _).trans_lt ppow)
  have vn : |N1-((R:ℤ)-1)*D1|<P := by simpa [P] using
    (show (((N1-((R:ℤ)-1)*D1).natAbs):ℤ)<(p:ℤ)^b by exact_mod_cast (le_max_right _ _).trans_lt ppow)
  change 0≤D ∧ ((R:ℤ)-1)*D≤N
  have pp' : 0<P := by dsimp [P];positivity
  constructor
  · by_contra! neg
    have := mul_le_mul_of_nonneg_right (show D≤ -1 by omega) pp'.le
    linarith only [this,lowD,(le_abs_self D1).trans_lt vd]
  · by_contra! neg
    have := mul_le_mul_of_nonneg_right (show N+1≤((R:ℤ)-1)*D by omega) pp'.le
    linarith only [this,gap,(le_abs_self _).trans_lt vn]
end OMA.RankThreeFourSmallAffine245212

end

section

/- A uniform effective restriction on every coprime part of a putative
solution, without assuming that its prime bases or exponents are fixed. -/
namespace OMA.CofactorHarmonic245212
open Nat Finset ArithmeticFunction OMA.Smooth245212
open scoped ArithmeticFunction.sigma
open OMA.LastDigit245212 (geom)

theorem phi_sigma (m : ℕ) : m.totient * σ 1 m ≤ m^2 := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp =>
    cases e with
    | zero => simp
    | succ e =>
      rw [totient_prime_pow_succ hp,sigma_one_apply_prime_pow hp]
      have g := OMA.LastDigit245212.geom p (e+2) hp.pos
      have z := Nat.mul_le_mul_left (p^e)
        (show (∑ j∈range (e+2),p^j)*(p-1)≤p^(e+2) by omega)
      calc
        _ = p^e*((∑ j∈range (e+2),p^j)*(p-1)) := by ring
        _ ≤ _ := z
        _ = _ := by simp only [pow_succ];ring
  | coprime a b _ _ cop ia ib =>
    rw [totient_mul cop,isMultiplicative_sigma.map_mul_of_coprime cop,mul_pow]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul ia ib

private theorem divisor_bounds {m : ℕ} (hm : 1 < m) :
    m*(σ 0 m)≤W m ∧ m<σ 1 m ∧ W m≤(σ 0 m)*(σ 1 m) := by
  have nz : m≠0 := by omega
  constructor
  · rw [w_apply,sigma_zero_apply]
    exact single_le_sum (f:=fun d : ℕ => d*d.divisors.card)
      (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ nz)
  constructor
  · rw [sigma_one_apply,←Nat.insert_self_properDivisors nz,sum_insert Nat.self_notMem_properDivisors]
    have h := single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hm)
    omega
  · rw [w_apply,sigma_zero_apply,sigma_one_apply,mul_sum]
    exact sum_le_sum fun d hd => by
      rw [mul_comm m.divisors.card d]
      exact Nat.mul_le_mul_left d (Finset.card_le_card
        (Nat.divisors_subset_of_dvd nz (Nat.mem_divisors.mp hd).1))

/-- If h·m is a solution, the gap at the largest divisor of m is a
positive integer. The totient bound limits how much its other divisors
can contribute. -/
theorem gap {h m : ℕ} (hh : 0<h) (hm : 1 < m) (cop : h.Coprime m)
    (eqn : OeisA245212.a (h*m)=(σ 1 (h*m):ℤ)) :
    W h*(σ 0 m)+σ 1 h < 2*(h*σ 0 h)*(σ 0 m) ∧
    2*(h*σ 0 h)*(σ 0 m)*m.totient ≤ (W h*σ 0 m+σ 1 h)*m := by
  have mp : 0 < m := by omega
  have s := sigma_pos 1 h hh.ne'
  have b := OMA.Abundance245212.balance (mul_ne_zero hh.ne' mp.ne') eqn
  rw [w_mult.map_mul_of_coprime cop,isMultiplicative_sigma.map_mul_of_coprime cop,
    isMultiplicative_sigma.map_mul_of_coprime cop] at b
  obtain ⟨l,r,u⟩ := divisor_bounds hm
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=m)
    nlinarith only [b,Nat.mul_le_mul_left (W h) l,Nat.mul_lt_mul_of_pos_left r s]
  · apply Nat.le_of_mul_le_mul_right _ mp
    have v := Nat.mul_le_mul_right m.totient (Nat.mul_le_mul_left (W h) u)
    have w := Nat.mul_le_mul_left (W h*σ 0 m+σ 1 h) (phi_sigma m)
    nlinarith only [congrArg (fun t : ℕ => t*m.totient) b,v,w]

/-- Uniform bound independent of the prime exponents inside m. -/
theorem totient_gap {h m : ℕ} (hh : 0<h) (hm : 1 < m) (cop : h.Coprime m)
    (eqn : OeisA245212.a (h*m)=(σ 1 (h*m):ℤ)) :
    (2*(h*σ 0 h)-W h)*m ≤ 2*(h*σ 0 h)*(σ 1 h+1)*(m-m.totient) := by
  obtain ⟨strict,cap⟩ := gap hh hm cop eqn
  let H := 2*(h*σ 0 h)
  let A := W h
  let S := σ 1 h
  let L := σ 0 m
  change A*L+S < H*L at strict
  change H*L*m.totient ≤ (A*L+S)*m at cap
  change (H-A)*m ≤ H*(S+1)*(m-m.totient)
  have al : A≤H := by
    by_contra! no
    exact (not_le_of_gt strict) ((Nat.mul_le_mul_right L no.le).trans (Nat.le_add_right _ _))
  have D := Nat.sub_add_cancel al
  have E : S+1≤(H-A)*L := by nlinarith only [strict,congrArg (·*L) D]
  have mu := Nat.sub_add_cancel m.totient_le
  have bound : ((H-A)*L-S)*m≤H*L*(m-m.totient) := by
    have diff := Nat.sub_add_cancel (show S≤(H-A)*L by omega)
    nlinarith only [cap,congrArg (·*m*L) D,congrArg (·*m) diff,congrArg (H*L*·) mu]
  have low : (H-A)*L ≤ (S+1)*((H-A)*L-S) := by
    have diff := Nat.sub_add_cancel (show S≤(H-A)*L by omega)
    have one : 1≤(H-A)*L-S := by omega
    nlinarith only [diff,Nat.mul_le_mul_left S one]
  apply Nat.le_of_mul_le_mul_right _ (sigma_pos 0 m (by omega : m≠0))
  nlinarith only [Nat.mul_le_mul_right m low,Nat.mul_le_mul_left (S+1) bound]

private theorem union_bound (s : Finset ℕ) (hp : ∀ p∈s,0 < p) :
    1-(∏ p∈s,(1-(p:ℚ)⁻¹)) ≤ ∑ p∈s,(p:ℚ)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s out ih =>
    have pp : 0<p := hp p (mem_insert_self ..)
    have tail (q : ℕ) (hq : q∈s) := hp q (mem_insert_of_mem hq)
    have unit (q : ℕ) (hq : q∈s) : 0≤1-(q:ℚ)⁻¹ := by
      have pos : (1:ℚ)≤q := by exact_mod_cast tail q hq
      have v := (inv_le_one₀ (by linarith : (0:ℚ)<q)).mpr pos
      linarith
    have bound : (∏ q∈s,(1-(q:ℚ)⁻¹))≤1 :=
      prod_le_one (fun q hq => unit q hq) (fun _ _ => by simp)
    have p0 : (0:ℚ)≤(p:ℚ)⁻¹ := by positivity
    rw [prod_insert out,sum_insert out]
    nlinarith only [ih tail,mul_le_mul_of_nonneg_left bound p0]

private theorem to_mass {m D scale : ℕ} (hm : 0 < m) (gap : D*m ≤ scale*(m-m.totient)) :
    (D:ℚ) ≤ (scale:ℚ) * ∑ p∈m.primeFactors,(p:ℚ)⁻¹ := by
  have rat : (D:ℚ)*m≤(scale:ℚ)*((m:ℚ)-(m.totient:ℚ)) := by
    rw [←Nat.cast_sub m.totient_le]
    exact_mod_cast gap
  rw [Nat.totient_eq_mul_prod_factors m] at rat
  have mass := union_bound m.primeFactors (fun _ hp => Nat.pos_of_mem_primeFactors hp)
  change (D:ℚ)≤(scale:ℚ)*_
  apply le_of_mul_le_mul_left (a:=(m:ℚ)) _ (by exact_mod_cast (show 0 < m by omega))
  nlinarith only [rat,mul_le_mul_of_nonneg_left mass (by positivity : 0≤(m:ℚ)*scale)]

/-- The distinct new primes must contribute a positive, explicit total
reciprocal mass determined solely by the known factor h. -/
theorem reciprocals {h m : ℕ} (hh : 0<h) (hm : 1 < m) (cop : h.Coprime m)
    (eqn : OeisA245212.a (h*m)=(σ 1 (h*m):ℤ)) :
    ((2*(h*σ 0 h)-W h:ℕ):ℚ) ≤
      (2*(h*σ 0 h)*(σ 1 h+1):ℕ) * ∑ p∈m.primeFactors,(p:ℚ)⁻¹ :=
  to_mass (by omega) (totient_gap hh hm cop eqn)

/-- If the remaining exponents are prescribed, use their actual divisor
count to sharpen the lower bound. Its numerator is a positive integer. -/
theorem count_sensitive {h m : ℕ} (hh : 0<h) (hm : 1 < m) (cop : h.Coprime m)
    (eqn : OeisA245212.a (h*m)=(σ 1 (h*m):ℤ)) :
    let H := 2*(h*σ 0 h)*(σ 0 m)
    let A := W h*σ 0 m+σ 1 h
    0<H-A ∧ ((H-A:ℕ):ℚ) ≤ (H:ℚ)*∑ p∈m.primeFactors,(p:ℚ)⁻¹ := by
  obtain ⟨l,c⟩:=gap hh hm cop eqn
  dsimp only
  refine ⟨by omega,to_mass (by omega) ?_⟩
  have d := Nat.sub_add_cancel l.le
  have f := Nat.sub_add_cancel m.totient_le
  nlinarith only [c,congrArg (·*m) d,congrArg ((2*(h*σ 0 h)*(σ 0 m))*·) f]

theorem from_mass {r H D m : ℕ} (lower : ∀ p∈m.primeFactors,r≤p)
    (mass : (D:ℚ)≤(H:ℚ)*∑ p∈m.primeFactors,(p:ℚ)⁻¹) : r*D ≤ m.primeFactors.card*H := by
  have per (p : ℕ) (hp : p∈m.primeFactors) : (r:ℚ)*(p:ℚ)⁻¹≤1 := by
    rw [←div_eq_mul_inv,div_le_one (by exact_mod_cast Nat.pos_of_mem_primeFactors hp : (0:ℚ)<p)]
    exact_mod_cast lower p hp
  have cap := sum_le_sum per
  simp only [←mul_sum,sum_const,nsmul_eq_mul,mul_one] at cap
  exact_mod_cast (show (r:ℚ)*D≤(m.primeFactors.card:ℚ)*H by
    nlinarith only [mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg r),
      mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg H)])

/-- Taking r to be the least new prime gives an integer bound linear
in the number of remaining prime factors and independent of all exponents. -/
theorem least_prime {h m r : ℕ} (hh : 0<h) (hm : 1 < m) (cop : h.Coprime m)
    (lower : ∀ p∈m.primeFactors,r≤p) (eqn : OeisA245212.a (h*m)=(σ 1 (h*m):ℤ)) :
    r*(2*(h*σ 0 h)-W h) ≤ m.primeFactors.card*(2*(h*σ 0 h)*(σ 1 h+1)) :=
  from_mass lower (reciprocals hh hm cop eqn)

end OMA.CofactorHarmonic245212

end

section

/- A uniform first-prime bound with the remaining divisor count retained. -/
namespace OMA.RankThreeFourSmallHarmonic245212
open Nat Finset ArithmeticFunction OMA.Smooth245212
open scoped ArithmeticFunction.sigma
open OMA.CofactorHarmonic245212 (from_mass)

def lengthCut (A S H : ℕ) := max 4 (S/(H-A)+1)
def primeCut (A S H : ℕ) :=
  let L:=lengthCut A S H
  2*H*L/((H-A)*L-S)

theorem count_cap {h p q a d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (ap : 0<a) (dp : 0<d)
    (eqn : OeisA245212.a (h*p^a*q^d)=(σ 1 (h*p^a*q^d):ℤ)) :
    let H:=2*(h*σ 0 h)
    let A:=W h
    let S:=σ 1 h
    let n:=(a+1)*(d+1)
    (H-A)*n>S ∧ p*((H-A)*n-S)≤2*H*n := by
  let A:=W h
  let S:=σ 1 h
  let H:=2*(h*σ 0 h)
  let m:=p^a*q^d
  let n:=(a+1)*(d+1)
  let D:=H-A
  have fact : m.primeFactors={p,q} := by
    simp [m,Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.primeFactors_pow _ ap.ne',Nat.primeFactors_pow _ dp.ne',hp.primeFactors,hq.primeFactors]
  have low : ∀ x∈m.primeFactors,p≤x := by rw [fact];simp [pq.le]
  have card : m.primeFactors.card=2 := by rw [fact];simp [pq.ne]
  have dcnt : (σ 0 m:ℕ)=n := by
    have cop := (((coprime_primes hp hq).mpr pq.ne).pow_left a).pow_right d
    simp [m,n,isMultiplicative_sigma.map_mul_of_coprime cop,sigma_zero_apply_prime_pow,hp,hq]
  have m1 : 1 < m := (Nat.one_lt_pow ap.ne' hp.one_lt).trans_le (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
  have eq := OMA.CofactorHarmonic245212.count_sensitive hh m1
    ((cp.pow_right a).mul_right (cq.pow_right d)) (by simpa [m,mul_assoc] using eqn)
  dsimp only at eq
  rw [dcnt] at eq
  have cap:=OMA.CofactorHarmonic245212.from_mass low eq.2
  rw [card] at cap
  change p*(H*n-(A*n+S))≤2*(H*n) at cap
  have sign : A*n+S<H*n := by exact Nat.sub_pos_iff_lt.mp eq.1
  have dh : A<H := by
    by_contra! bad
    have := Nat.mul_le_mul_right n bad
    omega
  have dt : D+A=H := Nat.sub_add_cancel dh.le
  have key : (H*n-(A*n+S))+S=D*n := by
    have z := Nat.sub_add_cancel sign.le
    nlinarith only [z,congrArg (·*n) dt]
  have dn : S<D*n := by
    have z := Nat.sub_pos_iff_lt.mpr sign
    omega
  have dpos : 0<D := Nat.sub_pos_of_lt dh
  change D*n>S ∧ p*(D*n-S)≤2*H*n
  refine ⟨dn,?_⟩
  rw [←key,Nat.add_sub_cancel]
  simpa only [mul_assoc] using cap

theorem first_prime {h p q a d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (ap : 0<a) (dp : 0<d)
    (eqn : OeisA245212.a (h*p^a*q^d)=(σ 1 (h*p^a*q^d):ℤ)) :
    p≤primeCut (W h) (σ 1 h) (2*(h*σ 0 h)) := by
  let A:=W h
  let S:=σ 1 h
  let H:=2*(h*σ 0 h)
  let m:=p^a*q^d
  let n:=(a+1)*(d+1)
  let D:=H-A
  let L:=lengthCut A S H
  have fact : m.primeFactors={p,q} := by
    simp [m,Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.primeFactors_pow _ ap.ne',Nat.primeFactors_pow _ dp.ne',hp.primeFactors,hq.primeFactors]
  have low : ∀ x∈m.primeFactors,p≤x := by rw [fact];simp [pq.le]
  have card : m.primeFactors.card=2 := by rw [fact];simp [pq.ne]
  have dcnt : (σ 0 m:ℕ)=n := by
    have cop := (((coprime_primes hp hq).mpr pq.ne).pow_left a).pow_right d
    simp [m,n,isMultiplicative_sigma.map_mul_of_coprime cop,sigma_zero_apply_prime_pow,hp,hq]
  have m1 : 1 < m := (Nat.one_lt_pow ap.ne' hp.one_lt).trans_le (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
  have eq := OMA.CofactorHarmonic245212.count_sensitive hh m1
    ((cp.pow_right a).mul_right (cq.pow_right d)) (by simpa [m,mul_assoc] using eqn)
  dsimp only at eq
  rw [dcnt] at eq
  have cap:=OMA.CofactorHarmonic245212.from_mass low eq.2
  rw [card] at cap
  change p*(H*n-(A*n+S))≤2*(H*n) at cap
  have sign : A*n+S<H*n := by exact Nat.sub_pos_iff_lt.mp eq.1
  have dh : A<H := by
    by_contra! bad
    have := Nat.mul_le_mul_right n bad
    omega
  have dt : D+A=H := Nat.sub_add_cancel dh.le
  have key : (H*n-(A*n+S))+S=D*n := by
    have z := Nat.sub_add_cancel sign.le
    nlinarith only [z,congrArg (·*n) dt]
  have dn : S<D*n := by
    have z := Nat.sub_pos_iff_lt.mpr sign
    omega
  have dpos : 0<D := Nat.sub_pos_of_lt dh
  have n4 : 4≤n := Nat.mul_le_mul (by omega : 2≤a+1) (by omega : 2≤d+1)
  have ls : S/D+1≤n := by
    have := (Nat.div_lt_iff_lt_mul dpos).mpr (by simpa only [Nat.mul_comm] using dn)
    omega
  have ln : L≤n := max_le n4 ls
  have divpos := Nat.lt_mul_div_succ S dpos
  have ld : S<D*L := divpos.trans_le (Nat.mul_le_mul_left D (le_max_right _ _))
  have subtract := Nat.sub_add_cancel ld.le
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt ld)).mpr
  change p*(D*L-S)≤2*H*L
  have np : 0<n := by omega
  apply Nat.le_of_mul_le_mul_right (c:=n) _ np
  have scale := Nat.mul_le_mul_right L cap
  have shift := Nat.mul_le_mul_left (p*S) ln
  nlinarith only [scale,shift,congrArg (fun t:ℕ=>p*t*L) key,
    congrArg (fun t:ℕ=>p*t*n) subtract]
end OMA.RankThreeFourSmallHarmonic245212

end

section

/- Direct digit replay on the interval of exponents allowed by the
two affine leading coefficients. -/
namespace OMA.RankThreeFourSmallBand245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.CofactorEulerPair245212
open OMA.RankThreeFourSmallAffine245212
open scoped ArithmeticFunction.sigma
open OMA.CofactorEulerPair245212 (checked)
open OMA.Large245212 (force)
open OMA.Large245212 (moments)
open OMA.PairExtension245212 (fit)

def bit (A S T p R d b : ℕ) : Bool :=
  let V:=A*OMA.Large245212.wt p b
  let Y:=S*OMA.Large245212.sig p b
  let J:=T*OMA.Large245212.tax p b
  let den:=OMA.LastDigit245212.denom V Y J d
  let q:=OMA.Large245212.candidate V Y J d
  decide (den=0 ∨ q<R) || !OMA.PairExtension245212.permitted V Y J q d

theorem bit_sound {h p q b d R : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (dp : 0<d) (rq : R≤q)
    (eqn : OeisA245212.a (h*p^b*q^d)=(σ 1 (h*p^b*q^d):ℤ)) :
    bit (W h) (σ 1 h) (h*σ 0 h) p R d b≠true := by
  have pp:=hp.pos
  have mp : 0<h*p^b := by positivity
  have cop:=(cq.mul_left (((coprime_primes hp hq).mpr pq.ne).pow_left b))
  have z:=OMA.LastDigit245212.balance_digits mp hq cop dp eqn
  have val:=OMA.Large245212.force (sigma_pos 1 _ mp.ne') hq.one_lt z.1 z.2.1 z.2.2.1
  have fit:=OMA.PairExtension245212.fit mp hq cop dp eqn
  have cc:=cp.pow_right b
  obtain ⟨sg,ww⟩:=OMA.Large245212.moments hp b
  have sz:=(show 0<OMA.LastDigit245212.denom (W (h*p^b)) (σ 1 (h*p^b))
    ((h*p^b)*σ 0 (h*p^b)) d from z.1)
  rw [w_mult.map_mul_of_coprime cc,isMultiplicative_sigma.map_mul_of_coprime cc,
    isMultiplicative_sigma.map_mul_of_coprime cc,sigma_zero_apply_prime_pow hp,←sg,←ww] at sz val fit
  have t : (h*p^b)*(σ 0 h*(b+1))=h*σ 0 h*OMA.Large245212.tax p b := by unfold OMA.Large245212.tax;ring
  rw [t] at sz val fit
  simp [bit,sz.ne',val,not_lt.mpr rq,fit]

def slope (A _S H p R d : ℕ) := ((R:ℤ)-1)*du A H p d-nu A p d
def intercept (A S p R d : ℕ) := nc A S p d-((R:ℤ)-1)*dc A S p d
def lower (A S H p d : ℕ) := ((-dc A S p d)/du A H p d).toNat-1
def upper (A S H p R d : ℕ) := (intercept A S p R d/slope A S H p R d).toNat

def band (A S T p R BB d : ℕ) :=
  let J:=starts A S p R d
  let hi:=min BB (upper A S (2*T) p R d)
  (decide (0<du A (2*T) p d ∧ 0<slope A S (2*T) p R d)) &&
    every 1 (min BB (J-1)) (bit A S T p R d) &&
    every (max J (lower A S (2*T) p d)) hi (bit A S T p R d)

theorem band_sound {h p q b d R BB : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (bp : 0<b) (dp : 0<d)
    (rq : R≤q) (maxb : b≤BB) (ck : band (W h) (σ 1 h) (h*σ 0 h) p R BB d=true)
    (eqn : OeisA245212.a (h*p^b*q^d)=(σ 1 (h*p^b*q^d):ℤ)) : False := by
  let A:=W h
  let S:=σ 1 h
  let T:=h*σ 0 h
  let H:=2*T
  let J:=starts A S p R d
  change band A S T p R BB d=true at ck
  simp only [band,Bool.and_eq_true,decide_eq_true_eq] at ck
  apply bit_sound hh hp hq cp cq pq dp rq eqn
  by_cases short : b<J
  · exact OMA.CofactorEulerPair245212.checked ck.1.2 bp (le_min maxb (by omega))
  obtain ⟨lo,hi⟩:=inequalities hh hp hq cp cq pq dp rq (le_of_not_gt short) eqn
  change 0≤du A H p d*((b:ℤ)+1)+dc A S p d at lo
  change ((R:ℤ)-1)*(du A H p d*((b:ℤ)+1)+dc A S p d)≤nu A p d*((b:ℤ)+1)+nc A S p d at hi
  have u0 := ck.1.1.1
  have v0 := ck.1.1.2
  change 0<du A H p d at u0
  change 0<slope A S H p R d at v0
  have ll : -dc A S p d/du A H p d≤(b:ℤ)+1 := by
    apply Int.ediv_le_of_le_mul u0
    nlinarith only [lo]
  have uu : (b:ℤ)+1≤ intercept A S p R d/slope A S H p R d := by
    apply (Int.le_ediv_iff_mul_le v0).mpr
    dsimp [intercept,slope]
    linarith only [hi]
  have lb : lower A S H p d≤b := by unfold lower;omega
  have ub : b≤upper A S H p R d := by unfold upper;omega
  exact OMA.CofactorEulerPair245212.checked ck.2 (max_le (by omega) lb) (le_min maxb ub)

def budget (A S H p d BB : ℕ) :=
  if 2*H<p*(H-A) then min BB (p*S/(p*(H-A)-2*H)/(d+1)-1) else BB

theorem budget_ge {h p q b d BB : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (bp : 0<b) (dp : 0<d) (maxb : b≤BB)
    (eqn : OeisA245212.a (h*p^b*q^d)=(σ 1 (h*p^b*q^d):ℤ)) :
    b≤budget (W h) (σ 1 h) (2*(h*σ 0 h)) p d BB := by
  let A:=W h
  let S:=σ 1 h
  let H:=2*(h*σ 0 h)
  let L:=(b+1)*(d+1)
  obtain ⟨pos,cut⟩:=OMA.RankThreeFourSmallHarmonic245212.count_cap hh hp hq cp cq pq bp dp eqn
  change S<(H-A)*L at pos
  change p*((H-A)*L-S)≤2*H*L at cut
  change b≤budget A S H p d BB
  unfold budget
  split
  next high =>
    have diff := Nat.sub_add_cancel high.le
    have rest := Nat.sub_add_cancel pos.le
    have x : L*(p*(H-A)-2*H)≤p*S := by
      nlinarith only [cut,congrArg (fun x:ℕ=>L*x) diff,congrArg (fun x:ℕ=>p*x) rest]
    have l := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt high)).mpr x
    have zb : b+1≤p*S/(p*(H-A)-2*H)/(d+1) := (Nat.le_div_iff_mul_le (by omega)).mpr l
    exact le_min maxb (by omega)
  next _ => exact maxb

end OMA.RankThreeFourSmallBand245212

end

section

/- Dyadic exponent two, with three odd bases. Keeping one actual
Euler factor also gives a lower bound for each exponent near the cap. -/
namespace OMA.RankThreeFourLargeCap245212
open Finset Nat OMA.Smooth245212 OMA.OddFaces245212
open scoped ArithmeticFunction.sigma
open OMA.OddFaces245212 (envelope)

theorem norm {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (po : 2<p) (pq : p<q) (qr : q<r)
    (eq : OeisA245212.a (4*p^a*q^b*r^c)=(σ 1 (4*p^a*q^b*r^c):ℤ)) :
    17*(X p (some a)*X q (some b)*X r (some c))+
      7*(Y p (some a)*Y q (some b)*Y r (some c))=24 := by
  let P : Fin 4 → ℕ := ![2,p,q,r]
  let E : Fin 4 → ℕ := ![2,a,b,c]
  have pr (i : Fin 4) : (P i).Prime := by fin_cases i <;> simp [P,hp,hq,hr,prime_two]
  have inj : P.Injective := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [P] <;> omega
  have repr : total P E=4*p^a*q^b*r^c := by simp [total,Fin.prod_univ_four,P,E,mul_assoc]
  have n := normalized_of_eq P pr inj E (repr ▸ eq)
  have x : X 2 (some 2)=17/12 := by decide +kernel
  have y : Y 2 (some 2)=7/12 := by decide +kernel
  simp [normalized,Fin.prod_univ_four,P,E,x,y] at n
  linarith

theorem caps {p q r a b c : ℕ} (hp : 1<p) (hq : 1<q) (hr : 1<r) (ap : 0<a)
    (eq : 17*(X p (some a)*X q (some b)*X r (some c))+
      7*(Y p (some a)*Y q (some b)*Y r (some c))=24) :
    24≤17*(limitX p*limitX q*limitX r) := by
  let P : Fin 3 → ℕ := ![p,q,r]
  let E : Fin 3 → ℕ := ![a,b,c]
  have pr (i : Fin 3) : 1<P i := by fin_cases i <;> simp [P,hp,hq,hr]
  have x : X 2 (some 2)=17/12 := by decide +kernel
  have y : Y 2 (some 2)=7/12 := by decide +kernel
  have val : X 2 (some 2)*(∏ i,X (P i) (some (E i)))+
      Y 2 (some 2)*(∏ i,Y (P i) (some (E i)))=2 := by
    rw [x,y]; simp [Fin.prod_univ_three,P,E]; linarith
  have t := OMA.DyadicEuler245212.cap_needed_at_two 2 P E pr 0 ap val
  simp [Fin.prod_univ_three,P,x] at t
  linarith

theorem one_cap {p q r a b c : ℕ} (hp : 5≤p) (hq : 1<q) (hr : 1<r) (bp : 0<b)
    (eq : 17*(X p (some a)*X q (some b)*X r (some c))+
      7*(Y p (some a)*Y q (some b)*Y r (some c))=24) :
    24≤17*X p (some a)*(limitX q*limitX r) := by
  have pg : 1<p := by omega
  have p' : (5:ℚ)≤p := by exact_mod_cast hp
  have sp : (0:ℚ)<p-1 := by linarith
  have yp := y_one pg (some a)
  have sum_bound : 17*X p (some a)+7*Y p (some a)≤24 := by
    unfold X; apply (le_of_mul_le_mul_right · sp)
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr (show (24:ℚ)≤7*p by linarith)) (sub_nonneg.mpr yp)]
  let P : Fin 2 → ℕ := ![q,r]
  let E : Fin 2 → ℕ := ![b,c]
  have pr (i : Fin 2) : 1<P i := by fin_cases i <;> simp [P,hq,hr]
  have env := OMA.OddFaces245212.envelope univ P E pr
  simp [Fin.prod_univ_two,P,E] at env
  let T := Y q (some b)*Y r (some c)
  let U := limitX q*limitX r
  change X q (some b)*X r (some c)≤T+(1-T)*U at env
  have qb : Y q (some b)<1 := by simpa [y_avg hq] using OMA.Abundance245212.y_strict hq bp
  have ltT : T<1 := (mul_le_of_le_one_right (y_nonneg hq _) (y_one hr _)).trans_lt qb
  have T0 : 0≤T := mul_nonneg (y_nonneg hq _) (y_nonneg hr _)
  have W := mul_le_mul_of_nonneg_left env (mul_nonneg (by decide : (0:ℚ)≤17) (x_nonneg pg (some a)))
  change 24≤17*X p (some a)*U
  by_contra! bad
  have h : 17*(X p (some a)*(X q (some b)*X r (some c)))+7*(Y p (some a)*T)=24 := by
    simpa only [T,mul_assoc] using eq
  nlinarith only [W,h,mul_le_mul_of_nonneg_right sum_bound T0,mul_pos (sub_pos.mpr ltT) (sub_pos.mpr bad)]

end OMA.RankThreeFourLargeCap245212

end

section

/- Recover the bounded initial power of three and the cofactor moments. -/
namespace OMA.RankThreeFourSmallOriginal245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.CofactorEulerPair245212
open OMA.RankThreeFourSmallHarmonic245212 OMA.RankThreeFourSmallDecision245212
open scoped ArithmeticFunction.sigma
open OMA.CofactorEulerPair245212 (checked)
open OMA.FixedExponents245212 (y_pos)
open OMA.Large245212 (moments)

def cert (a : ℕ) :=
  let A:=17*OMA.Large245212.wt 3 a
  let S:=7*OMA.Large245212.sig 3 a
  let T:=12*OMA.Large245212.tax 3 a
  every 5 (primeCut A S (2*T)) (atPrime (4*3^a) A S T)

theorem checked_row {p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 5≤p) (pq : p<q)
    (bp : 0<b) (cp : 0<c) (ok : cert a=true) :
    OeisA245212.a (4*3^a*p^b*q^c)≠(σ 1 (4*3^a*p^b*q^c):ℤ) := by
  intro eqn
  have cop (r : ℕ) (hr : r.Prime) (low : 5≤r) : (4*3^a).Coprime r :=
    (((coprime_primes prime_two hr).mpr (by omega)).pow_left 2).mul_left
      (((coprime_primes (by decide : Nat.Prime 3) hr).mpr (by omega)).pow_left a)
  have c3 : (4:ℕ).Coprime (3^a) := (by decide : Nat.Coprime 4 3).pow_right a
  have base : W 4=17 ∧ σ 1 4=7 ∧ σ 0 4=3 := by decide +kernel
  obtain ⟨y,x⟩:=OMA.Large245212.moments (by decide : Nat.Prime 3) a
  have w : W (4*3^a)=17*OMA.Large245212.wt 3 a := by rw [w_mult.map_mul_of_coprime c3,base.1,x]
  have s : σ 1 (4*3^a)=7*OMA.Large245212.sig 3 a := by rw [isMultiplicative_sigma.map_mul_of_coprime c3,base.2.1,y]
  have t : (4*3^a)*σ 0 (4*3^a)=12*OMA.Large245212.tax 3 a := by
    rw [isMultiplicative_sigma.map_mul_of_coprime c3,base.2.2,sigma_zero_apply_prime_pow (by decide : Nat.Prime 3)]
    unfold OMA.Large245212.tax;ring
  have good:=cop p hp lo
  have other:=cop q hq (by omega)
  have pos : 0<4*3^a := by positivity
  have pm:=first_prime pos hp hq good other pq bp cp eqn
  apply prime_sound pos hp hq (by omega) good other pq bp cp _ eqn
  apply OMA.CofactorEulerPair245212.checked _ lo pm
  simpa only [cert,w,s,t] using ok

theorem exponent {p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 5≤p) (pq : p<q)
    (eqn : OeisA245212.a (4*3^a*p^b*q^c)=(σ 1 (4*3^a*p^b*q^c):ℤ)) : a≤7 := by
  have e:=OMA.RankThreeFourLargeCap245212.norm (by decide : Nat.Prime 3) hp hq
    (by decide) (by omega) pq eqn
  have yz := mul_pos (OMA.FixedExponents245212.y_pos (by decide : Nat.Prime 3) a)
    (mul_pos (OMA.FixedExponents245212.y_pos hp b) (OMA.FixedExponents245212.y_pos hq c))
  have one (r d : ℕ) (pr : r.Prime) : 1≤X r (some d) :=
    le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (y_one pr.one_lt _))
      (sub_nonneg.mpr (by exact_mod_cast pr.one_le)))
  have xz := mul_le_mul (one p b hp) (one q c hq) (by decide : (0:ℚ)≤1) (x_nonneg hp.one_lt _)
  by_contra! la
  have y:=y_anti (by decide : 1<3) (by omega : 8≤a)
  have xx : X 3 (some 8) ≤ X 3 (some a) := add_le_add_right
    (div_le_div_of_nonneg_right (sub_le_sub_left y 1) (by norm_num)) 1
  have start : 24≤17*X 3 (some 8) := by decide +kernel
  nlinarith only [e,yz,start,xx,mul_le_mul_of_nonneg_left xz (x_nonneg (by decide : 1<3) (some a))]

end OMA.RankThreeFourSmallOriginal245212

end

section

/- Fast arithmetic certificate with logarithmic finite-pair bounds and
an affine interval for each last exponent in the infinite-prime range. -/
namespace OMA.RankThreeFourSmallFast245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.CofactorEulerPair245212
open OMA.RankThreeFourSmallBounds245212 OMA.RankThreeFourSmallDecision245212
open OMA.RankThreeFourSmallCut245212 OMA.RankThreeFourSmallBand245212
open OMA.RankThreeFourSmallHarmonic245212 OMA.CofactorGuardFast245212
open scoped ArithmeticFunction.sigma
open OMA.CofactorEulerPair245212 (checked)

def raw (h A S T p q : ℕ) :=
  if 2*T*(p-1)*(q-1)<A*p*q then
    let E:=horizon h A S T p q
    every 1 E (fastRow A S T p q) && every 1 E (fastRow A S T q p)
  else every 1 (2*(A+S*(p-1)*(q-1))/(A*q)) (fastRow A S T q p)

def quick (h A S T p q : ℕ) :=
  if 37<q ∧ q.gcd (37!)≠1 then true else raw h A S T p q || !decide q.Prime

theorem quick_sound {h p q a d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime) (op : 3≤p)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (ap : 0<a) (dp : 0<d)
    (ck : quick h (W h) (σ 1 h) (h*σ 0 h) p q=true)
    (eqn : OeisA245212.a (h*p^a*q^d)=(σ 1 (h*p^a*q^d):ℤ)) : False := by
  have gc : ¬(37<q ∧ q.gcd (37!)≠1) := fun h=>h.2 (hq.coprime_factorial_of_lt h.1)
  rw [quick,if_neg gc] at ck
  simp only [hq,decide_true,Bool.not_true,Bool.or_false] at ck
  have possible : ¬(¬q.Prime ∨ ¬h.Coprime q) := by tauto
  apply fixed_sound (F:=0) hh hp hq op cp cq pq ap dp _ eqn
  simpa only [raw,fixed,if_neg possible] using ck

def far (_h A S T p R BB d : ℕ) :=
  let B:=budget A S (2*T) p d BB
  if B=0 then true else band A S T p R B d

def run (h A S T p : ℕ) :=
  if ¬p.Prime ∨ ¬h.Coprime p then true else
  if 2*T*(p-1)<A*p then every 1 (2*A/(A*p-2*T*(p-1))) (movingRow A S T p) else
  if A*p<2*T*(p-1) then
    every (p+1) (capQ A T p) (quick h A S T p) &&
    every 1 (lenD A S p) (far h A S T p (max (p+1) (capQ A T p+1)) (lenB A S T p))
  else false

theorem sound {h p q a d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime) (op : 3≤p)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (ap : 0<a) (dp : 0<d)
    (ck : run h (W h) (σ 1 h) (h*σ 0 h) p=true) :
    OeisA245212.a (h*p^a*q^d)≠(σ 1 (h*p^a*q^d):ℤ) := by
  intro eqn
  let A:=W h
  let S:=σ 1 h
  let T:=h*σ 0 h
  have b : Bal A S (2*T) p q a d := by simpa [A,S,T,Bal] using normalized hh hp hq cp cq pq.ne eqn
  have wp : 0<A := by
    dsimp [A];rw [w_apply]
    exact Finset.sum_pos' (fun _ _=>Nat.zero_le _) ⟨1,Nat.one_mem_divisors.mpr hh.ne',by simp⟩
  have eligible : ¬(¬p.Prime ∨ ¬h.Coprime p) := by tauto
  change run h A S T p=true at ck
  rw [run,if_neg eligible] at ck
  by_cases high : 2*T*(p-1)<A*p
  · rw [if_pos high] at ck
    have sh:=short_first hp hq high (strict hp hq (sigma_pos 1 h hh.ne') b)
    exact moving_row_sound hh hp hq (by omega) cp cq pq dp (OMA.CofactorEulerPair245212.checked ck ap (by omega)) eqn
  rw [if_neg high] at ck
  by_cases under : A*p<2*T*(p-1)
  · rw [if_pos under,Bool.and_eq_true] at ck
    by_cases qr : q≤capQ A T p
    · exact quick_sound hh hp hq op cp cq pq ap dp (OMA.CofactorEulerPair245212.checked ck.1 pq qr) eqn
    have sh := under_first hp hq b under
    have eb : a≤lenB A S T p := by change a≤4*S*(p-1)/_; change ¬q≤1+2*A*p/_ at qr; omega
    have low : A*p*q≤2*T*(p-1)*(q-1) := by
      let G:=2*T*(p-1)-A*p
      have val:=Nat.sub_add_cancel under.le
      have gs : 0<G := Nat.sub_pos_of_lt under
      have qq : 2*A*p/G+1≤q-1 := by change ¬q≤1+2*A*p/G at qr;omega
      have less := (Nat.div_lt_iff_lt_mul gs).mp (by omega : 2*A*p/G<q-1)
      have v:=Nat.sub_add_cancel (by omega : 1≤q)
      nlinarith only [less,congrArg (·*(q-1)) val,congrArg (A*p*·) v,Nat.zero_le (A*p)]
    have ed:=(Nat.le_div_iff_mul_le (Nat.mul_pos wp hq.pos)).mp (under_pair hp hq wp b low)
    have grow : (d+1)*(A*q)≤(2*(A+S*(p-1)))*q := by
      nlinarith only [ed,Nat.mul_le_mul_left (S*(p-1)) (Nat.sub_le q 1),Nat.le_mul_of_pos_right A hq.pos]
    have e0 : (d+1)*A≤2*(A+S*(p-1)) := Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using grow) hq.pos
    have small : d≤lenD A S p := (Nat.le_succ _).trans ((Nat.le_div_iff_mul_le wp).mpr e0)
    have atD:=OMA.CofactorEulerPair245212.checked ck.2 dp small
    have bounded:=budget_ge hh hp hq cp cq pq ap dp eb eqn
    change a≤budget A S (2*T) p d (lenB A S T p) at bounded
    rw [far,if_neg (Nat.ne_of_gt (ap.trans_le bounded))] at atD
    exact band_sound hh hp hq cp cq pq ap dp (max_le pq (by omega)) bounded atD eqn
  · simp [under] at ck

def cert (a : ℕ) :=
  let A:=17*OMA.Large245212.wt 3 a
  let S:=7*OMA.Large245212.sig 3 a
  let T:=12*OMA.Large245212.tax 3 a
  every 5 (primeCut A S (2*T)) (run (4*3^a) A S T)

end OMA.RankThreeFourSmallFast245212

end

section

/- Sharp lower and upper bounds for the normalized ordinary divisor sum
of a prime power, retaining the prime instead of replacing p/(p−1) by 2. -/
namespace OMA.RankThreeLocalLengths245212
open Nat Finset OMA.Smooth245212 OMA.Height245212

theorem lengths {p : ℕ} (hp : p.Prime) (a : ℕ) :
    1≤Y p (some a)*(a+1) ∧ Y p (some a)*((p-1:ℕ):ℚ)*(a+1)≤p := by
  have n : (0:ℚ)<(a:ℚ)+1 := by positivity
  have u : (0:ℚ)<(p:ℚ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  constructor
  · rw [y_avg hp.one_lt,div_mul_cancel₀ _ n.ne']
    calc
      1 = (p:ℚ)⁻¹^0 := by simp
      _ ≤ ∑ i∈range (a+1), (p:ℚ)⁻¹^i :=
        single_le_sum (fun j _=>by positivity) (mem_range.mpr (by omega))
  · have e:=localY hp.one_lt a
    have le : Y p (some a)≤yr p a := by linarith only [e,mul_nonneg u.le (err_pos hp.one_lt a).le]
    rw [yr,le_div_iff₀ (mul_pos u n)] at le
    push_cast [Nat.cast_sub hp.one_le] at *
    linarith only [le]

end OMA.RankThreeLocalLengths245212

end

section

/- Exact leading-coefficient cutoff for a fixed prefix and an
unrestricted terminal prime. -/
namespace OMA.RankThreePowerCut245212
open Nat OMA.Smooth245212
open OMA.PairHeight245212 (scaledX)
open OMA.RankThreeLocalLengths245212 (lengths)

theorem first {A H p q a d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (excess : H*(p-1)<A*p) (small : (A:ℚ)*(X p (some a)*X q (some d))<H) :
    (a+1)*((p-1)*(A*p-H*(p-1)))<A*p := by
  let u:=p-1
  let D:=A*p-H*u
  have diff : (D:ℚ)+(H:ℚ)*u=(A:ℚ)*p := by exact_mod_cast Nat.sub_add_cancel excess.le
  have up : (0:ℚ)<u := by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
  have inc : 1≤X q (some d) := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (y_one hq.one_lt _))
    (sub_nonneg.mpr (by exact_mod_cast hq.one_le)))
  have mid:= (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (x_nonneg hp.one_lt _) inc) (Nat.cast_nonneg A : (0:ℚ)≤A)).trans_lt small
  have id:=OMA.PairHeight245212.scaledX p hp.one_lt (some a)
  change X p (some a)*(u:ℚ)=(p:ℚ)-Y p (some a) at id
  have lower : (D:ℚ)<(A:ℚ)*Y p (some a) := by
    nlinarith only [mul_lt_mul_of_pos_right mid up,diff,congrArg ((A:ℚ)*·) id]
  have len:=lengths hp a
  have scaled:=mul_lt_mul_of_pos_right lower (mul_pos up (show 0<(a:ℚ)+1 by positivity))
  have top:=mul_le_mul_of_nonneg_left len.2 (Nat.cast_nonneg A : (0:ℚ)≤A)
  change (A:ℚ)*(Y p (some a)*u*((a:ℚ)+1))≤A*p at top
  exact_mod_cast (by linarith only [scaled,top] : ((a:ℚ)+1)*(u*D)<A*p)

def cutoff (A H p : ℕ) := (A*p-1)/((p-1)*(A*p-H*(p-1)))-1

theorem bounded {A H p q a d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (excess : H*(p-1)<A*p) (small : (A:ℚ)*(X p (some a)*X q (some d))<H) :
    a≤cutoff A H p := by
  have lt:=first hp hq excess small
  have num:=Nat.sub_pos_of_lt excess
  have den:=Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) num
  have res : a+1≤(A*p-1)/((p-1)*(A*p-H*(p-1))) :=
    (Nat.le_div_iff_mul_le den).mpr (by omega)
  unfold cutoff;omega

end OMA.RankThreePowerCut245212

end

section

/- Bound a whole interval of second primes by a single first-exponent table. -/
namespace OMA.RankThreeFourSmallNear245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.CofactorEulerPair245212
open OMA.RankThreeFourSmallBounds245212 OMA.RankThreeFourSmallDegree245212
open OMA.RankThreeFourSmallDecision245212
open scoped ArithmeticFunction.sigma


private theorem incD (A S p E : ℕ) {q u : ℕ} (le : q≤u) :
    degree A S p q E≤degree A S p u E := by
  unfold degree;gcongr

private theorem incR (h A S p E : ℕ) {q u : ℕ} (le : q≤u) :
    OMA.CofactorPairRounding245212.threshold h A S p q E≤OMA.CofactorPairRounding245212.threshold h A S p u E := by
  unfold OMA.CofactorPairRounding245212.threshold OMA.CofactorPairRounding245212.cost OMA.CofactorPairRounding245212.ceiling OMA.CofactorPairRounding245212.bits;gcongr

private theorem incC (A S M : ℕ) {q u : ℕ} (le : q≤u) :
    OMA.RankThreeFourSmallSeparation245212.cost A S q M≤OMA.RankThreeFourSmallSeparation245212.cost A S u M := by
  unfold OMA.RankThreeFourSmallSeparation245212.cost;gcongr

def slab (h A S p l u : ℕ) :=
  let E:=2*A*(p+u)
  let T:=OMA.CofactorPairRounding245212.threshold h A S p u E
  let M:=degree A S p u T
  let Z:=if M+1<l then Nat.log p (OMA.RankThreeFourSmallSeparation245212.cost A S u M) else T
  degree A S p u (max Z (lenD A S p))

theorem slab_sound {h p q a d l u : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (op : 3≤p) (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (ap : 0<a) (dp : 0<d)
    (ql : l≤q) (qu : q≤u) (good : ¬q∣2*(h*σ 0 h))
    (eqn : OeisA245212.a (h*p^a*q^d)=(σ 1 (h*p^a*q^d):ℤ)) :
    a ≤ slab h (W h) (σ 1 h) p l u := by
  let A:=W h
  let S:=σ 1 h
  let H:=2*(h*σ 0 h)
  let E:=2*A*(p+u)
  let T:=OMA.CofactorPairRounding245212.threshold h A S p u E
  let M:=degree A S p u T
  let Z:=if M+1<l then Nat.log p (OMA.RankThreeFourSmallSeparation245212.cost A S u M) else T
  let L:=max Z (lenD A S p)
  have bal : Bal A S H p q a d := by simpa [A,S,H,Bal] using normalized hh hp hq cp cq pq.ne eqn
  have wp : 0<A := by
    dsimp [A];rw [w_apply]
    exact Finset.sum_pos' (fun _ _=>Nat.zero_le _) ⟨1,Nat.one_mem_divisors.mpr hh.ne',by simp⟩
  suffices sm : min a d≤L by
    exact ((both hh hp hq op cp cq pq ap dp sm eqn).1).trans (incD _ _ _ _ qu)
  by_cases high : H*(p-1)*(q-1)<A*p*q
  · have e:=short_pair hp hq high (strict hp hq (sigma_pos 1 h hh.ne') bal)
    have leE : min a d≤E := le_trans ((Nat.le_succ _).trans e) ((Nat.div_le_self _ _).trans (by dsimp [E]; gcongr))
    have rt:=OMA.CofactorPairRounding245212.shortened hh hp hq op cp cq pq ap dp leE eqn
    have t : min a d≤T := rt.le.trans (incR _ _ _ _ _ qu)
    apply le_trans _ (le_max_left Z _)
    dsimp only [Z]
    split
    next inside =>
      obtain ⟨x,y⟩:=both hh hp hq op cp cq pq ap dp t eqn
      have inc:=incD A S p T qu
      exact (OMA.RankThreeFourSmallSeparation245212.small hh hp hq cp cq pq (x.trans inc) (y.trans inc) (inside.trans_le ql) good eqn).trans
        (Nat.log_mono_right (incC _ _ _ qu))
    next _ =>exact t
  · have ed:=(Nat.le_div_iff_mul_le (Nat.mul_pos wp hq.pos)).mp (under_pair hp hq wp bal (le_of_not_gt high))
    have grow : (d+1)*(A*q)≤(2*(A+S*(p-1)))*q := by
      nlinarith only [ed,Nat.mul_le_mul_left (S*(p-1)) (Nat.sub_le q 1),Nat.le_mul_of_pos_right A hq.pos]
    have e0 : (d+1)*A≤2*(A+S*(p-1)) := Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using grow) hq.pos
    exact (min_le_right a d).trans (((Nat.le_succ _).trans ((Nat.le_div_iff_mul_le wp).mpr e0)).trans (le_max_right _ _))


/-- A binary partition of the finite last-prime interval; only the largest
first exponent certified on one of its occupied components is needed. -/
def nearCap (h A S p Q : ℕ) :=
  (List.range (Nat.log 2 Q+1)).foldl (fun n i=>
    let l:=max (p+1) (2^i)
    let u:=min Q (2^(i+1))
    max n (if l≤u then slab h A S p l u else 0)) 0

private theorem all_le (l : List ℕ) (f : ℕ→ℕ) (z : ℕ) {i : ℕ} (mem : i∈l) :
    f i ≤ l.foldl (fun n j=>max n (f j)) z := by
  induction l generalizing z with
  | nil=>simp at mem
  | cons h t ih=>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp mem with rfl|rest
    · have keep (u : List ℕ) (x : ℕ) : x≤u.foldl (fun n j=>max n (f j)) x := by
        induction u generalizing x with
        | nil=>rfl
        | cons y u hyp=> exact (le_max_left _ _).trans (hyp _)
      exact (le_max_right _ _).trans (keep _ _)
    · exact ih _ rest

theorem near_bound {h p q a d Q : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (op : 3≤p) (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (ap : 0<a) (dp : 0<d)
    (qu : q≤Q) (good : ¬q∣2*(h*σ 0 h))
    (eqn : OeisA245212.a (h*p^a*q^d)=(σ 1 (h*p^a*q^d):ℤ)) :
    a≤nearCap h (W h) (σ 1 h) p Q := by
  let j:=Nat.log 2 q
  let l:=max (p+1) (2^j)
  let u:=min Q (2^(j+1))
  have low : l≤q:=max_le pq (Nat.pow_log_le_self _ hq.ne_zero)
  have high : q≤u:=le_min qu (Nat.lt_pow_succ_log_self (by decide) q).le
  let f (i : ℕ) := if max (p+1) (2^i) ≤ min Q (2^(i+1))
    then slab h (W h) (σ 1 h) p (max (p+1) (2^i)) (min Q (2^(i+1))) else 0
  have sm : a≤f j := by
    change a≤(if l≤u then slab _ _ _ _ l u else 0)
    rw [if_pos (low.trans high)]
    exact slab_sound hh hp hq op cp cq pq ap dp low high good eqn
  have mem : j∈List.range (Nat.log 2 Q+1) := List.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right qu))
  have last:=sm.trans (all_le _ f 0 mem)
  exact last

end OMA.RankThreeFourSmallNear245212

end

section

namespace OMA.PrefixLeaf245212
open OMA.Large245212 OMA.Smooth245212 ArithmeticFunction
open scoped ArithmeticFunction.sigma
open OMA.Large245212 (moments)
theorem triple {p q z : ℕ} (hp : p.Prime) (hq : q.Prime) (hz : z.Prime)
    (pq : p≠q) (pz : p≠z) (qz : q≠z) (i j k : ℕ) :
    let m := p^i*q^j*z^k
    W m=wt p i*wt q j*wt z k ∧ (σ 1 m)=sig p i*sig q j*sig z k ∧
      m*(σ 0 m)=OMA.Large245212.tax p i*OMA.Large245212.tax q j*OMA.Large245212.tax z k := by
  let m := p^i*q^j*z^k
  have c1 := (((Nat.coprime_primes hp hq).mpr pq).pow_left i).pow_right j
  have c2 := ((((Nat.coprime_primes hp hz).mpr pz).pow_left i).pow_right k).mul_left
    ((((Nat.coprime_primes hq hz).mpr qz).pow_left j).pow_right k)
  obtain ⟨s1,w1⟩ := OMA.Large245212.moments hp i
  obtain ⟨s2,w2⟩ := OMA.Large245212.moments hq j
  obtain ⟨s3,w3⟩ := OMA.Large245212.moments hz k
  dsimp only
  rw [w_mult.map_mul_of_coprime c2,w_mult.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2,isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2,isMultiplicative_sigma.map_mul_of_coprime c1]
  simp only [s1,s2,s3,w1,w2,w3,sigma_zero_apply_prime_pow hp,sigma_zero_apply_prime_pow hq,
    sigma_zero_apply_prime_pow hz,OMA.Large245212.tax,true_and]
  ring

end OMA.PrefixLeaf245212

end

section

/- Check all exponents at a fixed terminal prime using the signed
reverse digit. Arithmetic on the cofactor uses closed prime-power sums. -/
namespace OMA.RankThreeLast245212
open OMA.Smooth245212 OMA.Large245212 OMA.ReverseDigit245212
open scoped ArithmeticFunction.sigma

def floorQuot (x y : ℤ) := if y<0 then (-x)/(-y) else x/y

private theorem floor_correct (x y : ℤ) : ⌊(x:ℚ)/(y:ℚ)⌋=floorQuot x y := by
  cases y with
  | ofNat n => simp [floorQuot,Rat.floor_intCast_div_natCast]
  | negSucc n =>
    have h : (Int.negSucc n:ℤ)=-((n+1:ℕ):ℤ) := by omega
    rw [h]
    have y : (0:ℤ)<(n+1:ℕ) := by omega
    simp only [floorQuot,neg_lt_zero.mpr y,if_true,neg_neg]
    rw [Int.cast_neg,Int.cast_natCast,div_neg,← neg_div,← Int.cast_neg,Rat.floor_intCast_div_natCast]

def len (r A S T : ℕ) : ℕ := (floorQuot
  ((r:ℤ)*(((r:ℤ)-1)*S-A)) (((r:ℤ)-1)*(2*(T:ℤ)*((r:ℤ)-1)-r*A))).toNat

theorem length_eq {r m e : ℕ} (hm : 0 < m) (rp : r.Prime) (ro : r≠2) (cop : m.Coprime r)
    (hit : OeisA245212.a (m*r^e)=(σ 1 (m*r^e):ℤ)) :
    len r (W m) (σ 1 m) (m*(σ 0 m))=e+1 := by
  have fl := (recover hm rp ro cop hit).2.2
  let C : ℤ := (r:ℤ)*(((r:ℤ)-1)*(σ 1 m:ℤ)-W m)
  let D : ℤ := ((r:ℤ)-1)*(2*(m*(σ 0 m):ℕ)*((r:ℤ)-1)-r*(W m:ℤ))
  have c : (C:ℚ)=numerator r (W m) (σ 1 m) := by simp [C,numerator]
  have d : (D:ℚ)=denominator r (W m) (m*(σ 0 m:ℚ)) := by simp [D,denominator]
  change ⌊numerator r (W m) (σ 1 m)/denominator r (W m) (m*(σ 0 m:ℚ))⌋=_ at fl
  rw [← c,← d,floor_correct] at fl
  change (floorQuot C D).toNat=_
  omega

def reject (r A S T cap : ℕ) : Bool :=
  if (A+S)%r≠0 then true else
    let k := len r A S T
    if k<2 ∨ cap+1<k then true else
      let e := k-1
      if Nat.log 2 (A+r*S)<e then true else
        A*wt r e+S*sig r e != 2*T*OMA.Large245212.tax r e

open OMA.Large245212 (moments)

theorem reject_sound {r m e cap : ℕ} (hm : 0 < m) (rp : r.Prime) (ro : r≠2)
    (cop : m.Coprime r) (ep : 0<e) (bound : e≤cap)
    (hit : OeisA245212.a (m*r^e)=(σ 1 (m*r^e):ℤ)) :
    reject r (W m) (σ 1 m) (m*(σ 0 m)) cap=false := by
  have dv := OMA.OddCofactor245212.last_dvd hm rp cop ep hit
  have recovered := length_eq hm rp ro cop hit
  have d := OMA.PrimePowerDiv245212.cofactor_bound hm rp ro cop e hit
  have le := Int.natAbs_sub_le (W m:ℤ) (((r:ℤ)-1)*(σ 1 m:ℤ))
  rw [Int.natAbs_mul] at le
  have rg := rp.one_lt
  have sub : (r:ℤ)-1=((r-1:ℕ):ℤ) := by omega
  rw [sub] at le d
  simp only [Int.natAbs_natCast] at le
  have ub : r^e≤W m+r*(σ 1 m) := (d.trans le).trans (by gcongr; omega)
  have logb := Nat.le_log_of_pow_le (by decide : 1<2) ((Nat.pow_le_pow_left rp.two_le e).trans ub)
  have b := OMA.Abundance245212.balance (mul_ne_zero hm.ne' (pow_ne_zero _ rp.ne_zero)) hit
  rw [w_mult.map_mul_of_coprime (cop.pow_right e),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right e),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right e),
    ArithmeticFunction.sigma_zero_apply_prime_pow rp] at b
  obtain ⟨ss,ww⟩ := OMA.Large245212.moments rp e
  have match_eq : W m*wt r e+(σ 1 m)*sig r e=2*(m*(σ 0 m))*OMA.Large245212.tax r e := by
    rw [ss,ww,OMA.Large245212.tax]; nlinarith only [b]
  simp [reject,Nat.mod_eq_zero_of_dvd dv,recovered,show ¬ e+1<2 by omega,
    show ¬cap+1<e+1 by omega,not_lt.mpr logb,match_eq]

theorem prefix_false {p q r a b c cap : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (po : p≠2) (qo : q≠2) (ro : r≠2) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (cp : 0<c) (cb : c≤cap)
    (hit : OeisA245212.a (2*p^a*q^b*r^c)=(σ 1 (2*p^a*q^b*r^c):ℤ)) :
    reject r (5*wt p a*wt q b) (3*sig p a*sig q b) (4*OMA.Large245212.tax p a*OMA.Large245212.tax q b) cap=false := by
  have cop : (2*p^a*q^b).Coprime r :=
    (((Nat.coprime_primes Nat.prime_two rp).mpr ro.symm).mul_left
      (((Nat.coprime_primes pp rp).mpr pr).pow_left a)).mul_left
      (((Nat.coprime_primes qp rp).mpr qr).pow_left b)
  have pos : 0<2*p^a*q^b := by have := pp.pos; have := qp.pos; positivity
  have z := reject_sound pos rp ro cop cp cb hit
  have ⟨w,s,t⟩ := OMA.PrefixLeaf245212.triple Nat.prime_two pp qp po.symm qo.symm pq 1 a b
  simp only [pow_one] at w s t
  rw [w,s,t] at z
  exact z
end OMA.RankThreeLast245212

end

section

/- On an interval of exponents the candidate prime is a rounded linear
fraction. Its endpoint values bound all intermediate candidates. Scan the
shorter of the prime and exponent intervals. -/
namespace OMA.RankThreeEightSweep245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.CofactorEulerPair245212
open OMA.LastDigit245212 OMA.Large245212 OMA.PairExtension245212
open scoped ArithmeticFunction.sigma
open OMA.Large245212 (force)
open OMA.PairExtension245212 (fit)
open OMA.CofactorEulerPair245212 (checked)

private theorem ceil_bounds {x z : ℕ} (xp : 0<x) (zp : 0<z) :
    z*((x-1)/z)<x ∧ x≤z*((x-1)/z+1) := by
  have lo:=Nat.div_mul_le_self (x-1) z
  have hi:=(Nat.div_lt_iff_lt_mul zp).mp (Nat.lt_succ_self ((x-1)/z))
  change x-1<((x-1)/z+1)*z at hi
  simpa only [mul_comm z] using (show (x-1)/z*z<x ∧ x≤((x-1)/z+1)*z by omega)

private theorem between {A S D l u d q : ℕ} (sp : 0<S) (dl : S<D*(l+1)) (lo : l≤d) (hi : d≤u)
    (qpos : 0<q) (left : (D*(d+1)-S)*(q-1)<A*d+S) (right : A*d+S≤(D*(d+1)-S)*q) :
    let cand := fun j : ℕ=>(A*j+S-1)/(D*(j+1)-S)+1
    min (cand l) (cand u)≤q ∧ q ≤ max (cand l) (cand u) := by
  dsimp only
  have pe (j : ℕ) (lj : l≤j) : S<D*(j+1) :=
    dl.trans_le (Nat.mul_le_mul_left _ (by omega))
  have val (j : ℕ) (lj : l≤j) := Nat.sub_add_cancel (pe j lj).le
  have cl := ceil_bounds (x:=A*l+S) (by omega) (Nat.sub_pos_of_lt dl)
  have cu := ceil_bounds (x:=A*u+S) (by omega) (Nat.sub_pos_of_lt (pe u (lo.trans hi)))
  have rise (m j : ℕ) (lj : l≤j) (mj : m≤j) (lm : l ≤ m) :
      D*(j+1)-S=(D*(m+1)-S)+D*(j-m) := by
    nlinarith only [val m lm,val j lj,congrArg (D*·) (Nat.sub_add_cancel mj)]
  have idx {t : ℕ} (atL : (D*(l+1)-S)*t<A*l+S) (atU : (D*(u+1)-S)*t<A*u+S) :
      (D*(d+1)-S)*t<A*d+S := by
    by_cases k : D*t≤A
    · rw [rise l d lo lo le_rfl]
      nlinarith only [atL,Nat.mul_le_mul_right (d-l) k,congrArg (A*·) (Nat.sub_add_cancel lo)]
    · rw [rise d u (lo.trans hi) hi lo] at atU
      nlinarith only [atU,Nat.mul_le_mul_right (u-d) (Nat.le_of_not_ge k),congrArg (A*·) (Nat.sub_add_cancel hi)]
  have idx' {t : ℕ} (atL : A*l+S≤(D*(l+1)-S)*t) (atU : A*u+S≤(D*(u+1)-S)*t) :
      A*d+S≤(D*(d+1)-S)*t := by
    by_cases k : A≤D*t
    · rw [rise l d lo lo le_rfl]
      nlinarith only [atL,Nat.mul_le_mul_right (d-l) k,congrArg (A*·) (Nat.sub_add_cancel lo)]
    · rw [rise d u (lo.trans hi) hi lo] at atU
      nlinarith only [atU,Nat.mul_le_mul_right (u-d) (Nat.le_of_not_ge k),congrArg (A*·) (Nat.sub_add_cancel hi)]
  constructor
  · by_contra! bad
    rw [lt_min_iff] at bad
    have neg:=idx ((Nat.mul_le_mul_left (D*(l+1)-S) (show q≤_ by omega)).trans_lt cl.1)
      ((Nat.mul_le_mul_left (D*(u+1)-S) (show q≤_ by omega)).trans_lt cu.1)
    omega
  · by_contra! bad
    rw [max_lt_iff] at bad
    have yes:=idx' (cl.2.trans (Nat.mul_le_mul_left (D*(l+1)-S) (show _≤q-1 by omega)))
      (cu.2.trans (Nat.mul_le_mul_left (D*(u+1)-S) (show _≤q-1 by omega)))
    omega

def single (A S T R d : ℕ) :=
  let q:=candidate A S T d
  decide (q<R) || !permitted A S T q d

def block (A S T R l u : ℕ) : Bool :=
  if u<l then true else
  let x:=candidate A S T l
  let y:=candidate A S T u
  let lo:=max R (min x y)
  let hi:=max x y
  if hi-lo≤u-l then every lo hi (fun q=>OMA.RankThreeLast245212.reject q A S T u)
  else every l u (single A S T R)

private theorem block_sound {m q d R l u : ℕ} (hm : 0 < m) (pr : q.Prime) (oq : q≠2)
    (cop : m.Coprime q) (dp : 0<d) (rq : R≤q) (ld : l≤d) (du : d≤u)
    (first : 0<denom (W m) (σ 1 m) (m*σ 0 m) l)
    (ck : block (W m) (σ 1 m) (m*σ 0 m) R l u=true)
    (eqn : OeisA245212.a (m*q^d)=(σ 1 (m*q^d):ℤ)) : False := by
  let A:=W m
  let S:=σ 1 m
  let T:=m*σ 0 m
  let G:=2*T-A
  have sp : 0<S:=sigma_pos 1 m hm.ne'
  have digits:=balance_digits hm pr cop dp eqn
  have z:=OMA.Large245212.force sp pr.one_lt digits.1 digits.2.1 digits.2.2.1
  have id (j : ℕ) : denom A S T j=G*(j+1)-S := by simp only [denom,G,Nat.sub_mul];omega
  change 0<denom A S T l at first
  have pos:=Nat.sub_pos_iff_lt.mp ((id l) ▸ first)
  have lo:=digits.2.1
  have hi:=digits.2.2.1
  change denom A S T d*(q-1)<A*d+S at lo
  change A*d+S≤denom A S T d*q at hi
  rw [id] at lo hi
  have bounds := between sp pos ld du pr.pos lo hi
  change block A S T R l u=true at ck
  rw [block,if_neg (Nat.not_lt.mpr (ld.trans du))] at ck
  dsimp only at ck
  have spec (j : ℕ) : candidate A S T j=(A*j+S-1)/(G*(j+1)-S)+1 := by rw [candidate,id]
  split at ck
  · have br : min (candidate A S T l) (candidate A S T u)≤q ∧ q ≤ max (candidate A S T l) (candidate A S T u) := by
      simpa only [spec] using bounds
    have found:=OMA.CofactorEulerPair245212.checked ck (max_le rq br.1) br.2
    have no:=OMA.RankThreeLast245212.reject_sound hm pr oq cop dp du eqn
    rw [show OMA.RankThreeLast245212.reject q A S T u=false from no] at found
    contradiction
  · have found:=OMA.CofactorEulerPair245212.checked ck ld du
    change candidate A S T d=q at z
    simp [single,z,Nat.not_lt.mpr rq,show permitted A S T q d=true from OMA.PairExtension245212.fit hm pr cop dp eqn] at found

def sweep (R A S T : ℕ) : Bool :=
  let G:=2*T-A
  if G=0 then true else
  let lo:=max 1 (S/G)
  let hi:=Nat.log (lowerBase R A T) (A+S)+1
  every 0 (Nat.log 2 hi) fun j=>block A S T R (max lo (2^j)) (min hi (2^(j+1)-1))

theorem sweep_sound {m q d R : ℕ} (hm : 0 < m) (pr : q.Prime) (oq : q≠2) (cop : m.Coprime q)
    (dp : 0<d) (rq : R≤q) (ck : sweep R (W m) (σ 1 m) (m*σ 0 m)=true) :
    OeisA245212.a (m*q^d)≠(σ 1 (m*q^d):ℤ) := by
  intro eqn
  let A:=W m
  let S:=σ 1 m
  let T:=m*σ 0 m
  let G:=2*T-A
  let hi:=Nat.log (lowerBase R A T) (A+S)+1
  obtain ⟨positive,_,digit,_⟩:=balance_digits hm pr cop dp eqn
  have base:=lowerBase_le pr.two_le rq dp positive digit
  have top : d≤hi:=last_log_base hm pr oq cop ((by decide : 1<2).trans_le (le_max_left ..)) base dp eqn
  have den (j : ℕ) : denom A S T j=G*(j+1)-S := by simp only [denom,G,Nat.sub_mul];omega
  change 0<denom A S T d at positive
  have dl:=Nat.sub_pos_iff_lt.mp ((den d) ▸ positive)
  have gp : 0<G:=by
    by_contra! bad
    have z : G=0:=by omega
    simp [z] at dl
  have good:= (Nat.div_lt_iff_lt_mul gp).mpr (by simpa [mul_comm] using dl)
  let j:=Nat.log 2 d
  have below : max (max 1 (S/G)) (2^j)≤d := max_le (max_le dp (by omega)) (Nat.pow_log_le_self _ dp.ne')
  have above : d ≤ min hi (2^(j+1)-1) := by have:=Nat.lt_pow_succ_log_self (by decide : 1<2) d;dsimp [j];omega
  have low := (le_max_left (max 1 (S/G)) (2^j))
  have pl : 0<denom A S T (max (max 1 (S/G)) (2^j)) := by
    rw [den];apply Nat.sub_pos_of_lt
    rw [mul_comm G];apply (Nat.div_lt_iff_lt_mul gp).mp;omega
  change sweep R A S T=true at ck
  rw [sweep,if_neg (show 2*T-A≠0 from gp.ne')] at ck
  change every 0 (Nat.log 2 hi) (fun i=>block A S T R (max (max 1 (S/G)) (2^i)) (min hi (2^(i+1)-1)))=true at ck
  have selected:=OMA.CofactorEulerPair245212.checked ck (Nat.zero_le j) (Nat.log_mono_right top)
  exact block_sound hm pr oq cop dp rq below above pl selected eqn

end OMA.RankThreeEightSweep245212

end

section

/- A fixed odd prime and an unbounded last prime after an exact dyadic prefix.
Use the short-prime alternative below the two-prime Euler limit. Above it
the two-way terminal digit sweep bounds the candidate degrees and primes. -/
namespace OMA.RankThreeEightMoving245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.CofactorEulerPair245212
open OMA.RankThreeFourSmallFast245212 OMA.RankThreeFourSmallNear245212
open OMA.RankThreeEightSweep245212
open scoped ArithmeticFunction.sigma
open OMA.Large245212 (moments)
open OMA.CofactorEulerPair245212 (checked)

def line (A S T p R b : ℕ) := sweep R (A*OMA.Large245212.wt p b)
  (S*OMA.Large245212.sig p b) (T*OMA.Large245212.tax p b)

theorem line_sound {h p q b d R : ℕ} (hh : 0 < h) (pp : p.Prime) (qp : q.Prime)
    (op : 2<q) (pc : h.Coprime p) (qc : h.Coprime q) (ne : p≠q) (dp : 0<d) (rq : R≤q)
    (ck : line (W h) (σ 1 h) (h*σ 0 h) p R b=true) :
    OeisA245212.a (h*p^b*q^d)≠(σ 1 (h*p^b*q^d):ℤ) := by
  obtain ⟨y,w⟩:=OMA.Large245212.moments pp b
  have cop:=pc.pow_right b
  have hp:=pp.pos
  apply sweep_sound (by positivity) qp (by omega) (qc.mul_left (((coprime_primes pp qp).mpr ne).pow_left b)) dp rq
  rw [w_mult.map_mul_of_coprime cop,isMultiplicative_sigma.map_mul_of_coprime cop,
    isMultiplicative_sigma.map_mul_of_coprime cop,sigma_zero_apply_prime_pow pp]
  simpa only [line,OMA.Large245212.tax,mul_assoc,mul_left_comm,mul_comm,y,w] using ck

def low (h A S T p R Q : ℕ) : Bool :=
  if Q≤R+128 then every R Q (quick h A S T p) else
  ((2*T).primeFactorsList.all fun q=>decide (q<R ∨ ¬h.Coprime q) || quick h A S T p q) &&
  every 1 (nearCap h A S p Q) (line A S T p R)

theorem low_sound {h p q b d R Q : ℕ} (hh : 0 < h) (pp : p.Prime) (qp : q.Prime)
    (op : 2<p) (pc : h.Coprime p) (qc : h.Coprime q) (pq : p<q) (bp : 0<b) (dp : 0<d)
    (rq : R≤q) (cap : q≤Q) (ck : low h (W h) (σ 1 h) (h*σ 0 h) p R Q=true)
    (eqn : OeisA245212.a (h*p^b*q^d)=(σ 1 (h*p^b*q^d):ℤ)) : False := by
  unfold low at ck
  split at ck
  · exact quick_sound hh pp qp op pc qc pq bp dp (OMA.CofactorEulerPair245212.checked ck rq cap) eqn
  · rw [Bool.and_eq_true] at ck
    by_cases bad : q∣2*(h*σ 0 h)
    · have tau:=sigma_pos 0 h hh.ne'
      have mem:=Nat.mem_primeFactors_iff_mem_primeFactorsList.mp (qp.mem_primeFactors bad (by positivity))
      have z:=List.all_eq_true.mp ck.1 q mem
      have eligible : ¬(q<R ∨ ¬h.Coprime q) := by push Not;exact ⟨rq,qc⟩
      exact quick_sound hh pp qp op pc qc pq bp dp (by simpa [eligible] using z) eqn
    · have bb:=near_bound hh pp qp op pc qc pq bp dp cap bad eqn
      exact line_sound hh pp qp (by omega) pc qc pq.ne dp rq (OMA.CofactorEulerPair245212.checked ck.2 bp bb) eqn

def run (h A S T p R : ℕ) : Bool :=
  decide (A+S≤2*T) &&
  (if 2*T*(p-1)<A*p then every 1 (OMA.RankThreePowerCut245212.cutoff A (2*T) p) (line A S T p R)
   else if A*p<2*T*(p-1) then low h A S T p R (2*T*(p-1)/(2*T*(p-1)-A*p)) else false)

theorem run_sound {h p q a d R : ℕ} (hh : 0 < h) (pp : p.Prime) (qp : q.Prime)
    (op : 2<p) (pc : h.Coprime p) (qc : h.Coprime q) (pq : p<q) (ap : 0<a) (dp : 0<d)
    (rq : R≤q) (ck : run h (W h) (σ 1 h) (h*σ 0 h) p R=true) :
    OeisA245212.a (h*p^a*q^d)≠(σ 1 (h*p^a*q^d):ℤ) := by
  intro eqn
  rw [run,Bool.and_eq_true,decide_eq_true_eq] at ck
  obtain ⟨sub,ok⟩:=ck
  obtain ⟨limit,actual⟩:=original_cap hh pp qp pc qc pq.ne ap sub eqn
  split at ok
  next high =>
    have upper:=OMA.RankThreePowerCut245212.bounded (a:=a) (d:=d) pp qp high (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using actual)
    exact line_sound hh pp qp (by omega) pc qc pq.ne dp rq
      (OMA.CofactorEulerPair245212.checked ok ap upper) eqn
  next =>
    split at ok
    next under => exact low_sound hh pp qp op pc qc pq ap dp rq (second_bound qp.one_lt under limit) ok eqn
    next => contradiction


end OMA.RankThreeEightMoving245212

end

section

/- Switch the four local moments one at a time.  After clearing the
denominators, the score of every partially rounded model is an integer. -/
namespace OMA.Height245212
open OMA.Smooth245212 Finset
open scoped ArithmeticFunction.sigma

noncomputable section
variable (p e : Fin 4 → ℕ)
def xm (s : Finset (Fin 4)) (i : Fin 4) : ℚ :=
  if i∈s then xr (p i) (e i) else X (p i) (some (e i))
def ym (s : Finset (Fin 4)) (i : Fin 4) : ℚ :=
  if i∈s then yr (p i) (e i) else Y (p i) (some (e i))
def scoreM (s : Finset (Fin 4)) : ℚ := (∏ i,xm p e s i)+∏ i,ym p e s i
def localDen (s : Finset (Fin 4)) (i : Fin 4) : ℕ :=
  if i∈s then den (p i) (e i) else (e i+1)*p i^e i
def commonDen (s : Finset (Fin 4)) : ℕ := ∏ i,localDen p e s i

theorem integral (prime : ∀ i,(p i).Prime) (s : Finset (Fin 4)) :
    ∃ z : ℤ, (z:ℚ)=scoreM p e s*commonDen p e s := by
  have ints (i : Fin 4) : ∃ u v : ℤ,
      (u:ℚ)=xm p e s i*localDen p e s i ∧ (v:ℚ)=ym p e s i*localDen p e s i := by
    by_cases h : i∈s
    · simpa [xm,ym,localDen,h] using rounded_integers (prime i).one_lt (e i)
    · refine ⟨(W (p i^e i):ℕ),(σ 1 (p i^e i):ℕ),?_,?_⟩
      · simpa [xm,localDen,h] using (x_factor (prime i) (e i)).symm
      · simpa [ym,localDen,h] using (y_factor (prime i) (e i)).symm
  choose u v hu hv using ints
  refine ⟨(∏ i,u i)+∏ i,v i,?_⟩
  simp only [scoreM, commonDen,Int.cast_add,Int.cast_prod,Nat.cast_prod,hu,hv,
    prod_mul_distrib,add_mul]

theorem difference (great : ∀ i,1<p i) {s : Finset (Fin 4)} {i : Fin 4} (hi : i∉s) :
    scoreM p e s-scoreM p e (insert i s)=err (p i) (e i)*
      ((∏ j∈univ.erase i,xm p e s j)-((p i:ℚ)-1)*(∏ j∈univ.erase i,ym p e s j)) := by
  have extx : (∏ j∈univ.erase i,xm p e (insert i s) j)=∏ j∈univ.erase i,xm p e s j :=
    prod_congr rfl fun j hj => by simp [xm,(mem_erase.mp hj).1]
  have exty : (∏ j∈univ.erase i,ym p e (insert i s) j)=∏ j∈univ.erase i,ym p e s j :=
    prod_congr rfl fun j hj => by simp [ym,(mem_erase.mp hj).1]
  unfold scoreM
  rw [←prod_erase_mul _ (xm p e s) (mem_univ i),←prod_erase_mul _ (ym p e s) (mem_univ i),
    ←prod_erase_mul _ (xm p e (insert i s)) (mem_univ i),
    ←prod_erase_mul _ (ym p e (insert i s)) (mem_univ i),extx,exty]
  simp only [xm,ym,hi,if_false,mem_insert_self,if_true,localX (great i),localY (great i)]
  ring

theorem mixed_range (great : ∀ i,1<p i) (pos : ∀ i,0<e i) (s : Finset (Fin 4)) (i : Fin 4) :
    1≤xm p e s i ∧ xm p e s i≤2 ∧ 0≤ym p e s i ∧ ym p e s i≤1 ∧ ym p e s i≤yr (p i) (e i) := by
  have yb := y_range (great i) (pos i)
  have xb := x_range (great i) (pos i)
  have er := err_pos (great i) (e i)
  have pp : (1:ℚ)<p i := by exact_mod_cast great i
  have xle : xr (p i) (e i)≤X (p i) (some (e i)) := by rw [localX (great i)]; linarith
  have yle : Y (p i) (some (e i))≤yr (p i) (e i) := by
    rw [localY (great i)]; exact sub_le_self _ (mul_nonneg (by linarith) er.le)
  by_cases h : i∈s
  · simp only [xm,ym,h,if_true]
    exact ⟨xb.1,xle.trans xb.2,yb.1,yb.2.1,le_rfl⟩
  · simp only [xm,ym,h,if_false]
    exact ⟨xb.1.trans xle,xb.2,y_nonneg (great i) _,y_one (great i) _,yle⟩

theorem coefficient (great : ∀ i,1<p i) (pos : ∀ i,0<e i)
    (s : Finset (Fin 4)) (i : Fin 4) :
    let xx := ∏ j∈univ.erase i,xm p e s j
    let yy := ∏ j∈univ.erase i,ym p e s j
    1≤xx ∧ xx≤8 ∧ 0≤yy ∧ yy≤1 := by
  dsimp only
  have b := mixed_range p e great pos s
  have upper := Finset.prod_le_prod (s:=univ.erase i) (fun j _ => zero_le_one.trans (b j).1)
    (fun j _ => (b j).2.1)
  refine ⟨one_le_prod (fun j _ => (b j).1),?_,prod_nonneg (fun j _ => (b j).2.2.1),
    prod_le_one (fun j _ => (b j).2.2.1) (fun j _ => (b j).2.2.2.1)⟩
  norm_num at upper ⊢; exact upper

theorem step_abs (great : ∀ i,1<p i) (pos : ∀ i,0<e i)
    {s : Finset (Fin 4)} {i : Fin 4} (hi : i∉s) :
    |scoreM p e s-scoreM p e (insert i s)| ≤
        err (p i) (e i)*(8+((p i:ℚ)-1)) := by
  obtain ⟨hx,ux,hy,uy⟩ := coefficient p e great pos s i
  have pp : (1:ℚ)<p i := by exact_mod_cast great i
  have bypos := mul_nonneg (show 0≤(p i:ℚ)-1 by linarith) hy
  have byle := mul_le_mul_of_nonneg_left uy (show 0≤(p i:ℚ)-1 by linarith)
  rw [difference p e great hi,abs_mul,abs_of_pos (err_pos (great i) _)]
  apply mul_le_mul_of_nonneg_left _ (err_pos (great i) _).le
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Exact error budget, useful for either a local search box or a global height bound. -/
theorem telescope (great : ∀ i,1<p i) (pos : ∀ i,0<e i) (s : Finset (Fin 4)) :
    |normalized p e-scoreM p e s| ≤ ∑ i∈s,err (p i) (e i)*(8+((p i:ℚ)-1)) := by
  induction s using Finset.induction_on with
  | empty => simp [normalized,scoreM,xm,ym]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have tr := abs_sub_le (normalized p e) (scoreM p e s) (scoreM p e (insert i s))
    linarith only [tr, ih,step_abs p e great pos hi]

theorem step_strict (great : ∀ i,1<p i) (pos : ∀ i,0<e i)
    {s : Finset (Fin 4)} {i j : Fin 4} (hi : i∉s) (ij : j≠i)
    (small : ((p i:ℚ)-1)*yr (p j) (e j)<1) :
    scoreM p e (insert i s)<scoreM p e s := by
  obtain ⟨hx,_,_,_⟩ := coefficient p e great pos s i
  have b := mixed_range p e great pos s
  have pj : j∈univ.erase i := by simp [ij]
  have no := prod_le_one (s:=(univ.erase i).erase j) (f:=ym p e s)
    (fun z _ => (b z).2.2.1) (fun z _ => (b z).2.2.2.1)
  have full : (∏ z∈univ.erase i,ym p e s z)≤yr (p j) (e j) := by
    rw [←prod_erase_mul _ _ pj]
    exact (mul_le_of_le_one_left (b j).2.2.1 no).trans (b j).2.2.2.2
  have pp : (1:ℚ)<p i := by exact_mod_cast great i
  have strict := (mul_le_mul_of_nonneg_left full (show 0≤(p i:ℚ)-1 by linarith)).trans_lt small
  apply sub_pos.mp
  rw [difference p e great hi]
  exact mul_pos (err_pos (great i) _) (sub_pos.mpr (strict.trans_le hx))

theorem strict_rounding (great : ∀ i,1<p i) (pos : ∀ i,0<e i)
    (s : Finset (Fin 4)) (non : s.Nonempty)
    (controls : ∀ i∈s, ∃ j, j≠i ∧ ((p i:ℚ)-1)*yr (p j) (e j)<1) :
    scoreM p e s<normalized p e := by
  have go (t : Finset (Fin 4)) (ht : t⊆s) : scoreM p e t≤normalized p e ∧
      (t.Nonempty → scoreM p e t<normalized p e) := by
    induction t using Finset.induction_on with
    | empty => simp [normalized,scoreM,xm,ym]
    | @insert i t hi ih =>
      obtain ⟨j,jne,sl⟩ := controls i (ht (mem_insert_self i t))
      have lt := (step_strict p e great pos hi jne sl).trans_le
        (ih (fun _ h => ht (mem_insert_of_mem h))).1
      exact ⟨lt.le,fun _=>lt⟩
  exact (go s (fun _ h=>h)).2 non

end
end OMA.Height245212

end

section

/- Detect an impossible mixed score by integer separation; control its
denominator by the product of the unrounded prime powers. -/
namespace OMA.Height245212
open OMA.Smooth245212 Finset
open scoped ArithmeticFunction.sigma
noncomputable section
variable (p e : Fin 4 → ℕ)

theorem strict_prod (great : ∀ i,1<p i) (pos : ∀ i,0<e i)
    (s : Finset (Fin 4)) (non : s.Nonempty)
    (controls : ∀ i∈s, ((p i:ℚ)-1)*(∏ j∈univ.erase i,yr (p j) (e j))<1) :
    scoreM p e s<normalized p e := by
  have go (t : Finset (Fin 4)) (ht : t⊆s) : scoreM p e t≤normalized p e ∧
      (t.Nonempty → scoreM p e t<normalized p e) := by
    induction t using Finset.induction_on with
    | empty => simp [normalized,scoreM,xm,ym]
    | @insert i t hi ih =>
      have b := mixed_range p e great pos t
      have yy := prod_le_prod (s:=univ.erase i) (fun j _ => (b j).2.2.1) (fun j _ => (b j).2.2.2.2)
      have pp : (1:ℚ)<p i := by exact_mod_cast great i
      have ss := (mul_le_mul_of_nonneg_left yy (show 0≤(p i:ℚ)-1 by linarith)).trans_lt
        (controls i (ht (mem_insert_self i t)))
      have lt : scoreM p e (insert i t)<scoreM p e t := by
        apply sub_pos.mp
        rw [difference p e great hi]
        exact mul_pos (err_pos (great i) _) (sub_pos.mpr
          (ss.trans_le (coefficient p e great pos t i).1))
      have l := lt.trans_le (ih (fun _ h=>ht (mem_insert_of_mem h))).1
      exact ⟨l.le,fun _=>l⟩
  exact (go s (fun _ h=>h)).2 non

theorem common_pos (great : ∀ i,1<p i) (s : Finset (Fin 4)) : 0<commonDen p e s := by
  apply prod_pos
  intro i _
  unfold localDen
  split_ifs
  · exact den_pos (great i) _
  · exact Nat.mul_pos (by omega) (pow_pos ((Nat.zero_lt_one).trans (great i)) _)

theorem gap_eq (prime : ∀ i,(p i).Prime) (pos : ∀ i,0<e i) (s : Finset (Fin 4))
    (sol : normalized p e=2)
    (budget : (∑ i∈s,err (p i) (e i)*(8+((p i:ℚ)-1)))*commonDen p e s<1) :
    scoreM p e s=2 := by
  let D := commonDen p e s
  have positive : (0:ℚ)<D := by exact_mod_cast common_pos p e (fun i=>(prime i).one_lt) s
  obtain ⟨z,hz⟩ := integral p e prime s
  have fine := (mul_le_mul_of_nonneg_right
    (telescope p e (fun i=>(prime i).one_lt) pos s) positive.le).trans_lt budget
  rw [sol] at fine
  have zz : |(((2:ℤ)*D-z:ℤ):ℚ)|<1 := by
    push_cast
    rw [hz,←sub_mul,abs_mul,abs_of_pos positive]
    exact fine
  have zi : |(2:ℤ)*D-z|<1 := by exact_mod_cast zz
  have zero : (2:ℤ)*D-z=0 := by rw [abs_lt] at zi; omega
  have rat : (2:ℚ)*D=(z:ℚ) := by exact_mod_cast sub_eq_zero.mp zero
  exact mul_right_cancel₀ positive.ne' (hz.symm.trans rat.symm)

def outside (s : Finset (Fin 4)) : ℕ := ∏ i,if i∈s then 1 else p i^e i
def budgetDen (B E : ℕ) := (E+1)^4*B^8
def coefficientBound (B E : ℕ) := 64*B^9*(E+1)^4

theorem common_le {B E : ℕ} (great : ∀ i,1<p i) (bp : ∀ i,p i≤B) (be : ∀ i,e i≤E)
    (s : Finset (Fin 4)) : commonDen p e s≤budgetDen B E*outside p e s := by
  have B1 : 1≤B := by have := great 0; have := bp 0; omega
  have B2 : 1≤B^2 := Nat.one_le_pow _ _ B1
  have one (i : Fin 4) : localDen p e s i≤
      ((E+1)*B^2)*(if i∈s then 1 else p i^e i) := by
    by_cases h : i∈s
    · simp only [localDen,h,if_true,den,mul_one]
      exact Nat.mul_le_mul (by have:=be i; omega) (Nat.pow_le_pow_left (by have:=bp i; omega) _)
    · simp only [localDen,h,if_false]
      gcongr
      exact (Nat.succ_le_succ (be i)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have all := prod_le_prod' (s:=univ) (fun i _=>one i)
  rw [prod_mul_distrib] at all
  simpa only [commonDen,outside,budgetDen,prod_const,card_univ,Fintype.card_fin,mul_pow,
    ←pow_mul] using all

theorem enough {B E : ℕ} (prime : ∀ i,(p i).Prime)
    (bp : ∀ i,p i≤B) (be : ∀ i,e i≤E) (s : Finset (Fin 4))
    (large : ∀ i∈s, coefficientBound B E*outside p e s < p i^e i) :
    (∑ i∈s,err (p i) (e i)*(8+((p i:ℚ)-1)))*commonDen p e s<1 := by
  let M := outside p e s
  let D := commonDen p e s
  have gd (i) := (prime i).one_lt
  have B1 : 2≤B := by have:=gd 0; have:=bp 0; omega
  have BD : (2:ℚ)≤B := by exact_mod_cast B1
  have dp : (0:ℚ)<D := by exact_mod_cast common_pos p e gd s
  have bounds : 64*B*D≤coefficientBound B E*M := by
    have h := Nat.mul_le_mul_left (64*B) (common_le p e gd bp be s)
    dsimp only [D,M,coefficientBound,budgetDen] at *
    convert h using 1; ring
  have one (i) (hi : i∈s) : err (p i) (e i)*(8+((p i:ℚ)-1))*D ≤ 1/5 := by
    have powpos : (0:ℚ)<(p i:ℚ)^e i := pow_pos (by exact_mod_cast (prime i).pos) _
    have big : (64:ℚ)*B*D<(p i:ℚ)^e i := by exact_mod_cast bounds.trans_lt (large i hi)
    have den1 : (1:ℚ)≤den (p i) (e i) := by exact_mod_cast den_pos (gd i) (e i)
    have scale := mul_le_mul_of_nonneg_right den1 powpos.le
    have boundp : (p i:ℚ)≤B := by exact_mod_cast bp i
    have scale' := mul_le_mul_of_nonneg_right boundp dp.le
    have higher := mul_le_mul_of_nonneg_right BD dp.le
    unfold err
    rw [one_div,←div_eq_inv_mul,div_mul_eq_mul_div,div_le_iff₀
      (mul_pos (lt_of_lt_of_le zero_lt_one den1) powpos)]
    linarith
  rw [sum_mul]
  have h := sum_le_sum one
  have c : s.card≤4 := (card_le_univ s).trans_eq (by simp)
  have cq : (s.card:ℚ)≤4 := by exact_mod_cast c
  simp only [sum_const,nsmul_eq_mul] at h
  change (∑ i∈s,err (p i) (e i)*(8+((p i:ℚ)-1))*D)<1
  linarith

end
end OMA.Height245212

end

section

/- Rounding one local factor cannot preserve the exact score at an odd
solution.  Its derivative is the nonzero cofactor divisor moment. -/
namespace OMA.Height245212
open OMA.Smooth245212 Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma Function
noncomputable section
variable (p e : Fin 4 → ℕ)

theorem singleton_ne (hp : ∀ i,(p i).Prime) (odd : ∀ i,3≤p i)
    (inj : Function.Injective p) (sol : OeisA245212.a (total p e)=(σ 1 (total p e):ℤ))
    (i : Fin 4) : scoreM p e {i}≠normalized p e := by
  let s := (univ : Finset (Fin 4)).erase i
  let a (j : Fin 4) := p j^e j
  let m := ∏ j∈s,a j
  let t := ∏ j∈s,(((e j:ℕ):ℚ)+1)*(p j:ℚ)^e j
  have cop (j k : Fin 4) (ne : j≠k) : (p j).Coprime (p k) :=
    (Nat.coprime_primes (hp j) (hp k)).mpr (fun h=>ne (inj h))
  have pair : (↑s : Set (Fin 4)).Pairwise (Nat.Coprime on a) :=
    fun _ _ _ _ diff => ((cop _ _ diff).pow_left _).pow_right _
  have mpi : m.Coprime (p i) := Nat.Coprime.prod_left fun j hj =>
    (cop _ _ (mem_erase.mp hj).1).pow_left _
  have mpos : 0 < m := prod_pos fun j _=>pow_pos (hp j).pos _
  have rep : total p e=m*p i^e i := (prod_erase_mul _ a (mem_univ i)).symm
  have nz := OMA.PrimePowerDiv245212.nonzero mpos (hp i) (by have:=odd i; omega) mpi (e i) (rep ▸ sol)
  have wp : (∏ j∈s,X (p j) (some (e j)))*t=(W m:ℚ) := by
    rw [IsMultiplicative.map_prod a w_mult s pair]
    push_cast
    unfold t
    rw [←prod_mul_distrib]
    exact prod_congr rfl fun j _=>x_factor (hp j) (e j)
  have sp : (∏ j∈s,Y (p j) (some (e j)))*t=(σ 1 m:ℚ) := by
    rw [IsMultiplicative.map_prod a (isMultiplicative_sigma (k:=1)) s pair]
    push_cast
    unfold t
    rw [←prod_mul_distrib]
    exact prod_congr rfl fun j _=>y_factor (hp j) (e j)
  intro he
  have dif := difference p e (fun j=>(hp j).one_lt) (s:=∅) (i:=i) (notMem_empty i)
  have sc : scoreM p e ∅=normalized p e := by simp [scoreM,normalized,xm,ym]
  rw [sc,insert_empty_eq,he,sub_self] at dif
  have zero := (mul_eq_zero.mp dif.symm).resolve_left (err_pos (hp i).one_lt _).ne'
  simp only [xm,ym,notMem_empty,if_false] at zero
  have z := congrArg (fun q : ℚ=>q*t) (sub_eq_zero.mp zero)
  change (∏ j∈s,X (p j) (some (e j)))*t=
    ((p i:ℚ)-1)*(∏ j∈s,Y (p j) (some (e j)))*t at z
  rw [wp,mul_assoc,sp] at z
  apply nz
  exact_mod_cast sub_eq_zero.mpr z

end
end OMA.Height245212

end

section

/- From an odd solution, extract its least prime-power scale repeatedly.
Four removals bound its total size without an a priori bound on exponents. -/
namespace OMA.Height245212
open OMA.Smooth245212 Finset
open scoped ArithmeticFunction.sigma
noncomputable section
variable (p e : Fin 4 → ℕ)

theorem large_y {B : ℕ} (hp : ∀ i,1<p i) (positive : ∀ i,0<e i) (bp : ∀ i,p i≤B)
    (i j : Fin 4) (h : B^(2*B)<p j^e j) :
    ((p i:ℚ)-1)*yr (p j) (e j)<1 := by
  have Bpos : 0<B := (Nat.zero_lt_one.trans (hp i)).trans_le (bp i)
  have exp : 2*B<e j := by
    by_contra! fail
    exact (h.not_ge ((Nat.pow_le_pow_left (bp j) _).trans (Nat.pow_le_pow_right Bpos fail)))
  have ep : (2:ℚ)*B < e j := by exact_mod_cast exp
  have pb : (p i:ℚ)≤B := by exact_mod_cast bp i
  have scale : 2*((p i:ℚ)-1)<(e j:ℚ)+1 := by linarith
  have y := y_range (hp j) (positive j)
  by_cases eq : yr (p j) (e j)=0
  · simp [eq]
  · have v := mul_lt_mul_of_pos_right scale (lt_of_le_of_ne y.1 (Ne.symm eq))
    linarith only [v,y.2.2]

theorem peel {B E : ℕ} (prime : ∀ i,(p i).Prime) (odd : ∀ i,3≤p i)
    (pos : ∀ i,0<e i) (inj : Function.Injective p) (bp : ∀ i,p i≤B) (be : ∀ i,e i≤E)
    (sol : OeisA245212.a (total p e)=(σ 1 (total p e):ℤ))
    (s : Finset (Fin 4)) (non : s.Nonempty) :
    ∃ i∈s, p i^e i ≤ max (B^(2*B)) (coefficientBound B E*outside p e s) := by
  by_contra! fail
  have gd (i) := (prime i).one_lt
  have big (i) (h : i∈s) := lt_of_le_of_lt (le_max_right _ _) (fail i h)
  have norm := normalized_of_eq p prime inj e sol
  have same := gap_eq p e prime pos s norm (enough p e prime bp be s big)
  by_cases size : 1<s.card
  · have controls (i) (h : i∈s) : ∃ j, j≠i ∧ ((p i:ℚ)-1)*yr (p j) (e j)<1 := by
      have nn : (s.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem h]; omega)
      obtain ⟨j,hj⟩ := nn
      have jm := mem_erase.mp hj
      exact ⟨j,jm.1,large_y p e gd pos bp i j ((le_max_left _ _).trans_lt (fail j jm.2))⟩
    have strict := strict_rounding p e gd pos s non controls
    linarith only [same,norm,strict]
  · have eq : s.card=1 := by have := card_pos.mpr non; omega
    obtain ⟨i,rfl⟩ := card_eq_one.mp eq
    exact singleton_ne p e prime odd inj sol i (same.trans norm.symm)

theorem outside_erase {s : Finset (Fin 4)} {i : Fin 4} (hi : i∈s) :
    outside p e (s.erase i)=outside p e s*(p i^e i) := by
  let a (j : Fin 4) := if j∈s then 1 else p j^e j
  let b (j : Fin 4) := if j∈s.erase i then 1 else p j^e j
  have eq : (∏ j∈univ.erase i,b j)=∏ j∈univ.erase i,a j :=
    prod_congr rfl fun j hj=>by simp [a,b,(mem_erase.mp hj).1]
  change (∏ j,b j)=(∏ j,a j)*(p i^e i)
  rw [←prod_erase_mul _ b (mem_univ i),←prod_erase_mul _ a (mem_univ i),eq]
  simp [a,b,hi]

theorem total_bound {B E : ℕ} (prime : ∀ i,(p i).Prime) (odd : ∀ i,3≤p i)
    (pos : ∀ i,0<e i) (inj : Function.Injective p) (bp : ∀ i,p i≤B) (be : ∀ i,e i≤E)
    (sol : OeisA245212.a (total p e)=(σ 1 (total p e):ℤ)) :
    total p e≤(B^(2*B)*coefficientBound B E)^15 := by
  let V := B^(2*B)
  let C := coefficientBound B E
  let K := V*C
  have Bpos : 0<B := (prime 0).pos.trans_le (bp 0)
  have cp : 0<C := by dsimp [C,coefficientBound]; positivity
  have vp : 0<V := pow_pos Bpos _
  have kp : 0<K := Nat.mul_pos vp cp
  have steps (k : ℕ) (le : k≤4) :
      ∃ s : Finset (Fin 4), s.card=4-k ∧ outside p e s≤K^(2^k-1) := by
    induction k with
    | zero => exact ⟨univ,by simp,by simp [outside]⟩
    | succ k ih =>
      obtain ⟨s,hc,base⟩ := ih (by omega)
      obtain ⟨i,hi,sm⟩ := peel p e prime odd pos inj bp be sol s (card_pos.mp (by omega))
      let M := outside p e s
      have mp : 0<M := prod_pos fun j _ => by split_ifs <;> first | decide | exact pow_pos (prime j).pos _
      change p i^e i ≤ max V (C*M) at sm
      have a : p i^e i≤K*M := sm.trans (max_le
        (by dsimp [K]; nlinarith only [Nat.le_mul_of_pos_right V cp,Nat.le_mul_of_pos_right (V*C) mp])
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left C vp)))
      refine ⟨s.erase i,by rw [card_erase_of_mem hi]; omega,?_⟩
      rw [outside_erase p e hi]
      change M*(p i^e i)≤_
      calc
        M*(p i^e i)≤M*(K*M) := Nat.mul_le_mul_left _ a
        _ = K*M^2 := by ring
        _ ≤ K*(K^(2^k-1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 2)
        _ = K^(2^(k+1)-1) := by
          rw [←pow_mul,←pow_succ']
          congr 1; rw [pow_succ]; have := Nat.two_pow_pos k; omega
  obtain ⟨s,empty,bd⟩ := steps 4 (by decide)
  have es : s=∅ := card_eq_zero.mp (by omega)
  simpa [es,outside,total,K,V,C] using bd

/-- Numerical premise for the exponent-only calculation, with E the actual maximum. -/
theorem max_power {B : ℕ} (prime : ∀ i,(p i).Prime) (odd : ∀ i,3≤p i)
    (pos : ∀ i,0<e i) (inj : Function.Injective p) (bp : ∀ i,p i≤B)
    (sol : OeisA245212.a (total p e)=(σ 1 (total p e):ℤ)) :
    let E := univ.sup e
    2^E ≤ (B^(2*B)*(64*B^9*(E+1)^4))^15 := by
  dsimp only
  have be (i : Fin 4) : e i≤univ.sup e := le_sup (f:=e) (mem_univ i)
  obtain ⟨i,_,eq⟩ := exists_mem_eq_sup univ univ_nonempty e
  have one : p i^e i≤total p e := single_le_prod' (fun j _ => Nat.one_le_pow _ _ (prime j).pos) (mem_univ i)
  calc
    2^(univ.sup e) = 2^e i := by rw [eq]
    _ ≤ p i^e i := Nat.pow_le_pow_left (prime i).two_le _
    _ ≤ total p e := one
    _ ≤ _ := total_bound p e prime odd pos inj bp be sol

end
end OMA.Height245212

end

section

/- Integer-only final step in the A245212 exponent height bound. -/
namespace OMA.HeightLog245212

/-- The positive integer bit-length (also used for zero as an upper bound). -/
def bits (n : ℕ) := Nat.log 2 n+1
def slope (k : ℕ) := k*2^k
def offset (k B : ℕ) := 2^k*(k+bits k+(2*k+1+2*B)*bits B)
def start (k B : ℕ) := max (256*(slope k)^2) (2*offset k B+1)
def step (k B t : ℕ) := offset k B+slope k*bits t

private theorem upper (n : ℕ) : n+1≤2^bits n := Nat.lt_pow_succ_log_self (by decide : 1<2) n

private theorem bit_square {n : ℕ} (hn : 0<n) : (bits n)^2≤4*n := by
  have all (j : ℕ) : (j+1)^2≤4*2^j := by
    rcases j with _|_|j
    · decide
    · decide
    · induction j with
      | zero => decide
      | succ j ih =>
        rw [pow_succ 2]
        nlinarith only [ih,sq_nonneg (j:ℤ),Nat.zero_le j]
  exact (all (Nat.log 2 n)).trans (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 hn.ne'))

theorem self_bound {k B E : ℕ}
    (power : 2^E≤(B^(2*B)*(k*2^k*B^(2*k+1)*(E+1)^k))^(2^k-1)) :
    E ≤ step k B E := by
  have b := (Nat.le_succ B).trans (upper B)
  have h := (Nat.le_succ k).trans (upper k)
  let L := k+bits k+(2*k+1+2*B)*bits B+k*bits E
  have c : B^(2*B)*(k*2^k*B^(2*k+1)*(E+1)^k)≤2^L := by
    calc _ ≤ (2^bits B)^(2*B)*((2^bits k)*2^k*(2^bits B)^(2*k+1)*(2^bits E)^k) := by
               gcongr
               exact upper E
         _ = 2^L := by simp only [←pow_mul,←pow_add]; congr 1; dsimp only [L];ring
  have z := (Nat.pow_le_pow_left c (2^k-1)).trans (Nat.pow_le_pow_right (by positivity : 0<2^L)
    (Nat.sub_le (2^k) 1))
  have est := power.trans z
  rw [←pow_mul] at est
  have out := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp est
  convert out using 1
  dsimp [step,offset,slope,L];ring

theorem refinement {k B E : ℕ} (self : E ≤ step k B E) {t : ℕ} (prev : E≤t) : E ≤ step k B t := by
  exact self.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.log_mono_right prev) 1)) _)

theorem initial {k B E : ℕ} (pos : 0<E) (self : E ≤ step k B E) : E ≤ start k B := by
  by_contra! bad
  have s : 256*slope k^2<E := (le_max_left ..).trans_lt bad
  have a : 2*offset k B+1<E := (le_max_right ..).trans_lt bad
  have small : 2*slope k*bits E≤E := by
    by_cases h : bits E≤16*slope k
    · have t := Nat.mul_le_mul_left (2*slope k) h
      nlinarith only [t,s,sq_nonneg (slope k:ℤ)]
    · have t := Nat.mul_le_mul_right (bits E) (show 16*slope k≤bits E by omega)
      have bs := bit_square pos
      nlinarith only [t,bs,Nat.zero_le (slope k*bits E)]
  change E≤offset k B+slope k*bits E at self
  nlinarith only [small,self,a]

/-- Each round gives a certified bound; finite rounds are convenient for
    kernel reduction even when the starting exponent has 22 digits. -/
def rounds (k B t : ℕ) : ℕ→ℕ
  | 0 => t
  | n+1 => let v := rounds k B t n; min v (step k B v)

theorem rounds_bound {k B E : ℕ} (pos : 0<E)
    (power : 2^E≤(B^(2*B)*(k*2^k*B^(2*k+1)*(E+1)^k))^(2^k-1)) (n : ℕ) :
    E≤rounds k B (start k B) n := by
  have b := self_bound power
  induction n with
  | zero => exact initial pos b
  | succ n ih => exact le_min ih (refinement b ih)

/-- The decreasing loop in exponent_ceiling: iterate until another round
    no longer improves the upper endpoint. -/
def settle (k B t : ℕ) : ℕ :=
  if _h : step k B t<t then settle k B (step k B t) else t
termination_by t

def ceiling (k B : ℕ) := settle k B (start k B)

theorem settle_bound {k B E t : ℕ} (self : E ≤ step k B E) (ht : E≤t) :
    E ≤ settle k B t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [settle]
    split_ifs with h
    · exact ih _ h (refinement self ht)
    · exact ht

theorem bound {k B E : ℕ} (pos : 0<E)
    (power : 2^E≤(B^(2*B)*(k*2^k*B^(2*k+1)*(E+1)^k))^(2^k-1)) : E≤ceiling k B :=
  settle_bound (self_bound power) (initial pos (self_bound power))

theorem four {B E : ℕ} (pos : 0<E)
    (power : 2^E≤(B^(2*B)*(64*B^9*(E+1)^4))^15) : E≤ceiling 4 B :=
  bound pos power

end OMA.HeightLog245212

end

section

/- Effective four-factor height allowing a dyadic prime power of bounded size.
The singleton rounding proof only needs its selected prime to be odd. A small
dyadic power meets the peeling bound directly. -/
namespace OMA.GuardedHeight245212
open OMA.Smooth245212 OMA.Height245212 Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma Function
noncomputable section
variable (p e : Fin 4 → ℕ)

private theorem singleton_at (hp : ∀ i,(p i).Prime) 
    (inj : Function.Injective p) (sol : OeisA245212.a (total p e)=(σ 1 (total p e):ℤ))
    (i : Fin 4) (odd : p i ≠ 2) : scoreM p e {i}≠normalized p e := by
  let s := (univ : Finset (Fin 4)).erase i
  let a (j : Fin 4) := p j^e j
  let m := ∏ j∈s,a j
  let t := ∏ j∈s,(((e j:ℕ):ℚ)+1)*(p j:ℚ)^e j
  have cop (j k : Fin 4) (ne : j≠k) : (p j).Coprime (p k) :=
    (Nat.coprime_primes (hp j) (hp k)).mpr (fun h=>ne (inj h))
  have pair : (↑s : Set (Fin 4)).Pairwise (Nat.Coprime on a) :=
    fun _ _ _ _ diff => ((cop _ _ diff).pow_left _).pow_right _
  have mpi : m.Coprime (p i) := Nat.Coprime.prod_left fun j hj =>
    (cop _ _ (mem_erase.mp hj).1).pow_left _
  have mpos : 0 < m := prod_pos fun j _=>pow_pos (hp j).pos _
  have rep : total p e=m*p i^e i := (prod_erase_mul _ a (mem_univ i)).symm
  have nz := OMA.PrimePowerDiv245212.nonzero mpos (hp i) odd mpi (e i) (rep ▸ sol)
  have wp : (∏ j∈s,X (p j) (some (e j)))*t=(W m:ℚ) := by
    rw [IsMultiplicative.map_prod a w_mult s pair]
    push_cast
    unfold t
    rw [←prod_mul_distrib]
    exact prod_congr rfl fun j _=>x_factor (hp j) (e j)
  have sp : (∏ j∈s,Y (p j) (some (e j)))*t=(σ 1 m:ℚ) := by
    rw [IsMultiplicative.map_prod a (isMultiplicative_sigma (k:=1)) s pair]
    push_cast
    unfold t
    rw [←prod_mul_distrib]
    exact prod_congr rfl fun j _=>y_factor (hp j) (e j)
  intro he
  have dif := difference p e (fun j=>(hp j).one_lt) (s:=∅) (i:=i) (notMem_empty i)
  have sc : scoreM p e ∅=normalized p e := by simp [scoreM,normalized,xm,ym]
  rw [sc,insert_empty_eq,he,sub_self] at dif
  have zero := (mul_eq_zero.mp dif.symm).resolve_left (err_pos (hp i).one_lt _).ne'
  simp only [xm,ym,notMem_empty,if_false] at zero
  have z := congrArg (fun q : ℚ=>q*t) (sub_eq_zero.mp zero)
  change (∏ j∈s,X (p j) (some (e j)))*t=
    ((p i:ℚ)-1)*(∏ j∈s,Y (p j) (some (e j)))*t at z
  rw [wp,mul_assoc,sp] at z
  apply nz
  exact_mod_cast sub_eq_zero.mpr z


private theorem guarded_peel {B E : ℕ} (prime : ∀ i,(p i).Prime) (small_two : ∀ i, p i = 2 → p i^e i ≤ B^(2*B))
    (pos : ∀ i,0<e i) (inj : Function.Injective p) (bp : ∀ i,p i≤B) (be : ∀ i,e i≤E)
    (sol : OeisA245212.a (total p e)=(σ 1 (total p e):ℤ))
    (s : Finset (Fin 4)) (non : s.Nonempty) :
    ∃ i∈s, p i^e i ≤ max (B^(2*B)) (coefficientBound B E*outside p e s) := by
  by_contra! fail
  have gd (i) := (prime i).one_lt
  have big (i) (h : i∈s) := lt_of_le_of_lt (le_max_right _ _) (fail i h)
  have norm := normalized_of_eq p prime inj e sol
  have same := gap_eq p e prime pos s norm (enough p e prime bp be s big)
  by_cases size : 1<s.card
  · have controls (i) (h : i∈s) : ∃ j, j≠i ∧ ((p i:ℚ)-1)*yr (p j) (e j)<1 := by
      have nn : (s.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem h]; omega)
      obtain ⟨j,hj⟩ := nn
      have jm := mem_erase.mp hj
      exact ⟨j,jm.1,large_y p e gd pos bp i j ((le_max_left _ _).trans_lt (fail j jm.2))⟩
    have strict := strict_rounding p e gd pos s non controls
    linarith only [same,norm,strict]
  · have eq : s.card=1 := by have := card_pos.mpr non; omega
    obtain ⟨i,rfl⟩ := card_eq_one.mp eq
    have no : p i ≠ 2 := fun h => ((le_max_left _ _).trans_lt (fail i (mem_singleton_self i))).not_ge (small_two i h)
    exact singleton_at p e prime inj sol i no (same.trans norm.symm)


private theorem guarded_total {B E : ℕ} (prime : ∀ i,(p i).Prime) (small_two : ∀ i, p i = 2 → p i^e i ≤ B^(2*B))
    (pos : ∀ i,0<e i) (inj : Function.Injective p) (bp : ∀ i,p i≤B) (be : ∀ i,e i≤E)
    (sol : OeisA245212.a (total p e)=(σ 1 (total p e):ℤ)) :
    total p e≤(B^(2*B)*coefficientBound B E)^15 := by
  let V := B^(2*B)
  let C := coefficientBound B E
  let K := V*C
  have Bpos : 0<B := (prime 0).pos.trans_le (bp 0)
  have cp : 0<C := by dsimp [C,coefficientBound]; positivity
  have vp : 0<V := pow_pos Bpos _
  have kp : 0<K := Nat.mul_pos vp cp
  have steps (k : ℕ) (le : k≤4) :
      ∃ s : Finset (Fin 4), s.card=4-k ∧ outside p e s≤K^(2^k-1) := by
    induction k with
    | zero => exact ⟨univ,by simp,by simp [outside]⟩
    | succ k ih =>
      obtain ⟨s,hc,base⟩ := ih (by omega)
      obtain ⟨i,hi,sm⟩ := guarded_peel p e prime small_two pos inj bp be sol s (card_pos.mp (by omega))
      let M := outside p e s
      have mp : 0<M := prod_pos fun j _ => by split_ifs <;> first | decide | exact pow_pos (prime j).pos _
      change p i^e i ≤ max V (C*M) at sm
      have a : p i^e i≤K*M := sm.trans (max_le
        (by dsimp [K]; nlinarith only [Nat.le_mul_of_pos_right V cp,Nat.le_mul_of_pos_right (V*C) mp])
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left C vp)))
      refine ⟨s.erase i,by rw [card_erase_of_mem hi]; omega,?_⟩
      rw [outside_erase p e hi]
      change M*(p i^e i)≤_
      calc
        M*(p i^e i)≤M*(K*M) := Nat.mul_le_mul_left _ a
        _ = K*M^2 := by ring
        _ ≤ K*(K^(2^k-1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 2)
        _ = K^(2^(k+1)-1) := by
          rw [←pow_mul,←pow_succ']
          congr 1; rw [pow_succ]; have := Nat.two_pow_pos k; omega
  obtain ⟨s,empty,bd⟩ := steps 4 (by decide)
  have es : s=∅ := card_eq_zero.mp (by omega)
  simpa [es,outside,total,K,V,C] using bd



/-- The even prime is allowed when its power is at most the first peeling threshold. -/
theorem max_power {B : ℕ} (prime : ∀ i,(p i).Prime) (small_two : ∀ i, p i = 2 → p i^e i ≤ B^(2*B))
    (pos : ∀ i,0<e i) (inj : Function.Injective p) (bp : ∀ i,p i≤B)
    (sol : OeisA245212.a (total p e)=(σ 1 (total p e):ℤ)) :
    let E := univ.sup e
    2^E ≤ (B^(2*B)*(64*B^9*(E+1)^4))^15 := by
  dsimp only
  have be (i : Fin 4) : e i≤univ.sup e := le_sup (f:=e) (mem_univ i)
  obtain ⟨i,_,eq⟩ := exists_mem_eq_sup univ univ_nonempty e
  have one : p i^e i≤total p e := single_le_prod' (fun j _ => Nat.one_le_pow _ _ (prime j).pos) (mem_univ i)
  calc
    2^(univ.sup e) = 2^e i := by rw [eq]
    _ ≤ p i^e i := Nat.pow_le_pow_left (prime i).two_le _
    _ ≤ total p e := one
    _ ≤ _ := guarded_total p e prime small_two pos inj bp be sol


end
end OMA.GuardedHeight245212

end

section

namespace OMA.RankThreeFourLargeSmall245212
open Finset Nat OMA.Smooth245212 OMA.Height245212
private theorem control {p q r b c : ℕ} (pg : 1<p) (qg : 1<q) (rg : 1<r)
    (bp : 0<b) (cp : 0<c) (enough : 4*(p-1)<(b+1)*(c+1)) :
    ((p:ℚ)-1)*(yr q b*yr r c)<1 := by
  have h : (4:ℚ)*((p:ℚ)-1)<((b:ℚ)+1)*((c:ℚ)+1) := by
    simpa [Nat.cast_sub (show 1≤p by omega)] using
      (show (4:ℚ)*((p-1:ℕ):ℚ)<((b:ℚ)+1)*((c:ℚ)+1) by exact_mod_cast enough)
  obtain ⟨q0,_,q2⟩ := y_range qg bp
  obtain ⟨r0,_,r2⟩ := y_range rg cp
  have z := mul_le_mul q2 r2 (mul_nonneg r0 (by positivity)) (by norm_num : (0:ℚ)≤2)
  have pr : (1:ℚ)<p := by exact_mod_cast pg
  have m := mul_le_mul_of_nonneg_left z (sub_nonneg.mpr pr.le)
  apply (mul_lt_mul_iff_left₀ (show (0:ℚ)<((b:ℚ)+1)*((c:ℚ)+1) by positivity)).mp
  nlinarith only [m,h]

theorem erase0 (i : Fin 4) (z : Fin 4 → ℚ) :
    (∏ j∈univ.erase i,z j)=∏ j,if j=i then 1 else z j := by
  rw [← Finset.prod_erase_mul univ (fun j => if j=i then 1 else z j) (mem_univ i)]
  simp only [ite_true,mul_one]
  apply Finset.prod_congr rfl
  intro j hj
  rw [if_neg (mem_erase.mp hj).1]


end OMA.RankThreeFourLargeSmall245212

end

section

/- The two-prime cutoff and the unrestricted-prime certificates at an
arbitrary positive dyadic order k, with the cofactor moments kept symbolic. -/
namespace OMA.RankThreePowerPrefix245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.OddFaces245212 OMA.CofactorEulerPair245212
open OMA.RankThreeEightMoving245212 (line low run run_sound)
open scoped ArithmeticFunction.sigma
open OMA.Large245212 (moments)
open OMA.CofactorEulerPair245212 (checked)

def W2 (k : ℕ) := OMA.Large245212.wt 2 k
def S2 (k : ℕ) := OMA.Large245212.sig 2 k
def T2 (k : ℕ) := OMA.Large245212.tax 2 k

theorem necessary {k p q r a b c : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (op : 2<p) (pq : p<q) (qr : q<r) (ap : 0<a)
    (eq : OeisA245212.a (2^k*p^a*q^b*r^c)=(σ 1 (2^k*p^a*q^b*r^c):ℤ)) :
    2*(T2 k:ℚ)≤(W2 k:ℚ)*(limitX p*limitX q*limitX r) ∧
    (W2 k:ℚ)*(X p (some a)*X q (some b))<2*(T2 k:ℚ) := by
  let P : Fin 4→ℕ := ![2,p,q,r]
  let E : Fin 4→ℕ := ![k,a,b,c]
  have pr (i : Fin 4) : (P i).Prime := by fin_cases i <;> simp [P,pp,qp,rp,prime_two]
  have inj : P.Injective := by intro i j hit;fin_cases i <;> fin_cases j <;> simp_all [P] <;> omega
  have id : total P E=2^k*p^a*q^b*r^c := by simp [total,Fin.prod_univ_four,P,E,mul_assoc]
  have bal:=normalized_of_eq P pr inj E (id ▸ eq)
  let A : Fin 3→ℕ := ![p,q,r]
  let F : Fin 3→ℕ := ![a,b,c]
  have prime (i : Fin 3) : 1<A i := by fin_cases i <;> first | exact pp.one_lt | exact qp.one_lt | exact rp.one_lt
  have normalized : X 2 (some k)*(∏i,X (A i) (some (F i)))+Y 2 (some k)*(∏i,Y (A i) (some (F i)))=2 := by
    simpa [OMA.Smooth245212.normalized,Fin.prod_univ_four,Fin.prod_univ_three,P,E,A,F,mul_assoc] using bal
  have cap:=OMA.DyadicEuler245212.cap_needed_at_two k A F prime 0 ap normalized
  simp [Fin.prod_univ_three,A,F] at cap normalized
  have tt : (0:ℚ)<T2 k := by unfold T2 OMA.Large245212.tax;positivity
  obtain ⟨sg,wt⟩:=OMA.Large245212.moments Nat.prime_two k
  have x2 : X 2 (some k)*(T2 k:ℚ)=(W2 k:ℚ) := by simpa [T2,W2,OMA.Large245212.tax,wt] using x_factor Nat.prime_two k
  have y2 : Y 2 (some k)*(T2 k:ℚ)=(S2 k:ℚ) := by simpa [T2,S2,OMA.Large245212.tax,sg] using y_factor Nat.prime_two k
  have yp (s e : ℕ) (hs : s.Prime) : 0<Y s (some e) := by
    rw [y_avg hs.one_lt];exact div_pos (sum_pos' (fun _ _=>by positivity) ⟨0,mem_range.mpr (by omega),by simp⟩) (by positivity)
  have y:=mul_pos (yp 2 k Nat.prime_two) (mul_pos (mul_pos (yp p a pp) (yp q b qp)) (yp r c rp))
  have x : 1≤X r (some c) := le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr (y_one rp.one_lt _)) (sub_nonneg.mpr (by exact_mod_cast rp.one_le)))
  have growth:=mul_le_mul_of_nonneg_left x (mul_nonneg (x_nonneg pp.one_lt (some a)) (x_nonneg qp.one_lt (some b)))
  constructor
  · have hold:=mul_le_mul_of_nonneg_right cap tt.le
    rw [←x2];linarith only [hold]
  · have small : X 2 (some k)*(X p (some a)*X q (some b))<2 := by
      have cmp:=mul_le_mul_of_nonneg_left growth (x_nonneg (by decide : 1<2) (some k))
      linarith only [normalized,y,cmp]
    rw [←x2];linarith only [mul_lt_mul_of_pos_right small tt]

def atom (k s p e : ℕ) := run (2^k*s^e) (W2 k*OMA.Large245212.wt s e)
  (S2 k*OMA.Large245212.sig s e) (T2 k*OMA.Large245212.tax s e) p (max s p+1)

theorem single {f : ℕ→Bool} {e : ℕ} (h : f e=true) : every e e f=true := by
  apply List.all_eq_true.mpr
  intro j hj
  obtain ⟨lo,hi⟩:=List.mem_range'_1.mp hj
  simpa only [show j=e by omega] using h

theorem row_high {k s p e h A S T R B : ℕ}
    (vals : (2^k*s^e,W2 k*OMA.Large245212.wt s e,S2 k*OMA.Large245212.sig s e,T2 k*OMA.Large245212.tax s e,max s p+1)=(h,A,S,T,R))
    (sub : A+S≤2*T) (hi : 2*T*(p-1)<A*p) (cap : OMA.RankThreePowerCut245212.cutoff A (2*T) p=B)
    (rows : every 1 B (line A S T p R)=true) : atom k s p e=true := by
  simp only [Prod.mk.injEq] at vals
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=vals
  simpa only [atom,run,decide_eq_true sub,Bool.true_and,if_pos hi,cap] using rows

theorem row_low {k s p e h A S T R Q : ℕ}
    (vals : (2^k*s^e,W2 k*OMA.Large245212.wt s e,S2 k*OMA.Large245212.sig s e,T2 k*OMA.Large245212.tax s e,max s p+1)=(h,A,S,T,R))
    (sub : A+S≤2*T) (lo : A*p<2*T*(p-1)) (cap : 2*T*(p-1)/(2*T*(p-1)-A*p)=Q)
    (rows : low h A S T p R Q=true) : atom k s p e=true := by
  simp only [Prod.mk.injEq] at vals
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=vals
  simpa only [atom,run,decide_eq_true sub,Bool.true_and,if_neg lo.not_gt,if_pos lo,cap] using rows

theorem atom_sound {k s p q a b d : ℕ} (sp : s.Prime) (pp : p.Prime) (qp : q.Prime)
    (os : 2<s) (op : 2<p) (ps : s≠p) (sq : s<q) (pq : p<q)
    (bp : 0<b) (dp : 0<d) (ck : atom k s p a=true) :
    OeisA245212.a (2^k*s^a*p^b*q^d)≠(σ 1 (2^k*s^a*p^b*q^d):ℤ) := by
  obtain ⟨sg,wt⟩:=OMA.Large245212.moments sp a
  have cs : (2^k:ℕ).Coprime (s^a) := (((coprime_primes prime_two sp).mpr (by omega)).pow_left k).pow_right a
  have cop (t) (tp : t.Prime) (ot : 2<t) (st : s≠t) : (2^k*s^a).Coprime t :=
    (((coprime_primes prime_two tp).mpr (by omega)).pow_left k).mul_left (((coprime_primes sp tp).mpr st).pow_left a)
  have vals : W (2^k)=W2 k ∧ σ 1 (2^k)=S2 k ∧ σ 0 (2^k)=k+1 := by
    obtain ⟨y,x⟩:=OMA.Large245212.moments Nat.prime_two k
    exact ⟨x.symm,y.symm,sigma_zero_apply_prime_pow Nat.prime_two⟩
  have w : W (2^k*s^a)=W2 k*OMA.Large245212.wt s a := by rw [w_mult.map_mul_of_coprime cs,vals.1,wt]
  have y : σ 1 (2^k*s^a)=S2 k*OMA.Large245212.sig s a := by rw [isMultiplicative_sigma.map_mul_of_coprime cs,vals.2.1,sg]
  have t : 2^k*s^a*σ 0 (2^k*s^a)=T2 k*OMA.Large245212.tax s a := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cs,vals.2.2,sigma_zero_apply_prime_pow sp];simp only [T2,OMA.Large245212.tax];ring
  have hs:=sp.pos
  apply run_sound (by positivity) pp qp op (cop p pp op ps) (cop q qp (by omega) sq.ne) pq bp dp (show max s p+1≤q by omega)
  simpa only [w,y,t,atom] using ck

theorem close {k p q r a b d l u : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (op : 2<p) (pq : p<q) (qr : q<r) (ap : 0<a) (bp : 0<b) (dp : 0<d)
    (above : 2*(T2 k:ℚ)≤(W2 k:ℚ)*(X p (some l)*X q (some u)))
    (firsts : every 1 (l-1) (atom k p q)=true) (seconds : every 1 (u-1) (atom k q p)=true) :
    OeisA245212.a (2^k*p^a*q^b*r^d)≠(σ 1 (2^k*p^a*q^b*r^d):ℤ) := by
  intro eqn
  by_cases al : a<l
  · exact atom_sound pp qp rp op (by omega) pq.ne (pq.trans qr) qr bp dp (OMA.CofactorEulerPair245212.checked firsts ap (by omega)) eqn
  by_cases bu : b<u
  · exact atom_sound qp pp rp (by omega) op pq.ne.symm qr (pq.trans qr) ap dp
      (OMA.CofactorEulerPair245212.checked seconds bp (by omega)) (by rwa [mul_right_comm (2^k) (q^b) (p^a)])
  have rises {s n m : ℕ} (sp : s.Prime) (nm : n ≤ m) : X s (some n)≤X s (some m) :=
    add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_left (y_anti sp.one_lt nm) 1)
      (sub_nonneg.mpr (by exact_mod_cast sp.one_le))) 1
  have inc:=mul_le_mul (rises pp (Nat.le_of_not_gt al)) (rises qp (Nat.le_of_not_gt bu))
    (x_nonneg qp.one_lt _) (x_nonneg pp.one_lt _)
  have strict:=(necessary pp qp rp op pq qr ap eqn).2
  have mulinc:=mul_le_mul_of_nonneg_left inc (Nat.cast_nonneg (W2 k) : (0:ℚ)≤W2 k)
  linarith only [mulinc,strict,above]

end OMA.RankThreePowerPrefix245212

end

section

/- Finite enumeration of the first two ordered prime bases. The two
certified obstructions outside the proposed p and q intervals use only
monotonicity of the Euler bound. -/
namespace OMA.RankThreeCapArray245212
open Nat Finset OMA.Smooth245212 OMA.OddFaces245212 OMA.RankThreePowerPrefix245212
open OMA.CofactorEulerPair245212 (every)
open OMA.CofactorEulerPair245212 (checked)

theorem integer_bound {H A p q r : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cap : (H:ℚ)≤(A:ℚ)*(limitX p*limitX q*limitX r)) :
    H*(p-1)*(q-1)*(r-1)≤A*p*q*r := by
  have factor {s : ℕ} (hs : s.Prime) : limitX s=(s:ℚ)/((s-1:ℕ):ℚ) := by
    rw [limitX,X]; simp only [Y]
    have h : (1:ℚ)<s := by exact_mod_cast hs.one_lt
    push_cast [Nat.cast_sub hs.one_le];field_simp [sub_ne_zero.mpr h.ne'];ring
  rw [factor pp,factor qp,factor rp] at cap
  have positive {s : ℕ} (hs : s.Prime) : (0:ℚ)<(s-1:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hs.one_lt
  field_simp [positive pp,positive qp,positive rp] at cap
  exact_mod_cast (by linarith only [cap] : (H:ℚ)*((p-1:ℕ):ℚ)*(q-1:ℕ)*(r-1:ℕ) ≤ A*p*q*r)

def test (H A : ℕ) (pairs : List (ℕ×ℕ)) (p q : ℕ) := decide
  (p.Prime → q.Prime → H*(p-1)*(q-1)*q≤A*p*q*(q+1) → (p,q)∈pairs)

theorem cover {H A g P Q p q r : ℕ} {pairs : List (ℕ×ℕ)}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (hg : 1<g)
    (least : g≤p) (pq : p<q) (qr : q<r) (Pg : g≤P) (Qg : g≤Q)
    (cap : (H:ℚ)≤(A:ℚ)*(limitX p*limitX q*limitX r))
    (ptop : (A:ℚ)*(limitX (P+1)*limitX (P+2)*limitX (P+3))<H)
    (qtop : (A:ℚ)*(limitX g*limitX (Q+1)*limitX (Q+2))<H)
    (enumeration : every g P (fun x=>every (x+1) Q (test H A pairs x))=true) : (p,q)∈pairs := by
  have veto (u v w : ℕ) (hu : 1<u) (hv : 1<v) (hw : 1<w) (up : u≤p)
      (vq : v≤q) (wr : w≤r) (bad : (A:ℚ)*(limitX u*limitX v*limitX w)<H) : False := by
    have cmp:=mul_le_mul (mul_le_mul (cap_anti hu up) (cap_anti hv vq) (x_nonneg qp.one_lt none) (x_nonneg hu none))
      (cap_anti hw wr) (x_nonneg rp.one_lt none) (mul_nonneg (x_nonneg hu none) (x_nonneg hv none))
    exact (cap.trans (mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg A))).not_gt bad
  have pu : p≤P := by by_contra! up; exact veto _ _ _ (by omega) (by omega) (by omega) up (by omega) (by omega) ptop
  have qu : q≤Q := by by_contra! up; exact veto _ _ _ hg (by omega) (by omega) least up (by omega) qtop
  have lo := cap.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cap_anti (show 1<q+1 by omega) qr)
    (mul_nonneg (x_nonneg pp.one_lt none) (x_nonneg qp.one_lt none))) (Nat.cast_nonneg A))
  have factor {s : ℕ} (hs : 1<s) : limitX s=(s:ℚ)/((s-1:ℕ):ℚ) := by
    rw [limitX,X]; simp only [Y]
    have hp : (1:ℚ)<s := by exact_mod_cast hs
    have h : 1 ≤ s := by omega
    push_cast [Nat.cast_sub h];field_simp [sub_ne_zero.mpr hp.ne'];ring
  rw [factor pp.one_lt,factor qp.one_lt,factor (by omega : 1<q+1)] at lo
  have up : (0:ℚ)<(p-1:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt pp.one_lt
  have uq : (0:ℚ)<(q-1:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt qp.one_lt
  have qup : 0<(q:ℚ) := by exact_mod_cast qp.pos
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at lo
  field_simp [up,uq,qup] at lo
  have base : H*(p-1)*(q-1)*q≤A*p*q*(q+1) := by
    exact_mod_cast (by nlinarith only [lo] : (H:ℚ)*((p-1:ℕ):ℚ)*(q-1:ℕ)*q≤(A:ℚ)*p*q*((q:ℚ)+1))
  exact (of_decide_eq_true (OMA.CofactorEulerPair245212.checked (OMA.CofactorEulerPair245212.checked enumeration least pu) pq qu)) pp qp base

end OMA.RankThreeCapArray245212

end

section

/- Complete ordered two-prime prefixes at dyadic order 8, least odd base ≥11. -/
namespace OMA.RankThreeTwoFiftySixSupport245212
open Nat Finset OMA.Smooth245212 OMA.OddFaces245212 OMA.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma

theorem cap {p q r a b c : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (least : 11≤p) (pq : p<q) (qr : q<r) (ap : 0<a)
    (sol : OeisA245212.a (256*p^a*q^b*r^c)=(σ 1 (256*p^a*q^b*r^c):ℤ)) :
    4608≤4097*(limitX p*limitX q*limitX r) := by
  simpa only [show 2*(T2 8:ℚ)=4608 by decide +kernel,show (W2 8:ℚ)=4097 by decide +kernel] using
    (necessary (k:=8) pp qp rp (by omega) pq qr ap sol).1

theorem integer_cap {p q r : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cap : 4608≤4097*(limitX p*limitX q*limitX r)) :
    4608*(p-1)*(q-1)*(r-1)≤4097*p*q*r := OMA.RankThreeCapArray245212.integer_bound pp qp rp cap

def pairs : List (ℕ×ℕ) := [(11,13),(11,17),(11,19),(11,23),(11,29),(11,31),(11,37),(11,41),(11,43),(11,47),(11,53),(11,59),(11,61),(11,67),(11,71),(11,73),(11,79),(11,83),(11,89),(13,17),(13,19),(13,23),(13,29),(13,31),(13,37),(13,41),(13,43),(13,47),(13,53),(17,19),(17,23),(17,29),(17,31),(19,23),(19,29),(19,31)]

theorem cover {p q r : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (least : 11≤p) (pq : p<q) (qr : q<r) (cap : 4608≤4097*(limitX p*limitX q*limitX r)) :
    (p,q)∈pairs :=
  OMA.RankThreeCapArray245212.cover (H:=4608) (A:=4097) (P:=25) (Q:=89) pp qp rp
    (by decide) least pq qr (by decide) (by decide) cap (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.RankThreeTwoFiftySixSupport245212

end

section

/- Bridge from prime triples to the original factorization for any dyadic order. -/
namespace OMA.RankThreeAtVector245212
open Nat Finset
open scoped ArithmeticFunction.sigma

def Vector (k g : ℕ) := ∀ {p q r a b c : ℕ}, p.Prime → q.Prime → r.Prime →
    g≤p → p<q → q<r → 0<a → 0<b → 0<c →
    OeisA245212.a (2^k*p^a*q^b*r^c)≠(σ 1 (2^k*p^a*q^b*r^c):ℤ)

theorem odd_part {k g m : ℕ} (vector : Vector k g) (odd : Odd m) (rank : m.primeFactors.card=3)
    (leastPrime : ∀ p∈m.primeFactors, g≤p) :
    OeisA245212.a (2^k*m)≠(σ 1 (2^k*m):ℤ) := by
  let P : Fin 3 ↪o ℕ := m.primeFactors.orderEmbOfFin rank
  let e (i : Fin 3):=m.factorization (P i)
  have mem (i : Fin 3) : P i∈m.primeFactors := m.primeFactors.orderEmbOfFin_mem rank i
  have pr (i) := prime_of_mem_primeFactors (mem i)
  have ep (i) : 0<e i := (pr i).factorization_pos_of_dvd odd.pos.ne' (dvd_of_mem_primeFactors (mem i))
  have least : g≤P 0 := leastPrime _ (mem 0)
  have prod:=Nat.prod_primeFactors_pow_factorization odd.pos.ne'
  have lift : Finset.univ.map P.toEmbedding=m.primeFactors := m.primeFactors.map_orderEmbOfFin_univ rank
  rw [←lift,prod_map,Fin.prod_univ_three] at prod
  change m=(P 0)^(e 0)*(P 1)^(e 1)*(P 2)^(e 2) at prod
  have repr : 2^k*m=2^k*(P 0)^(e 0)*(P 1)^(e 1)*(P 2)^(e 2) := by
    simpa only [mul_assoc] using congrArg (2^k*·) prod
  rw [repr]
  exact vector (pr 0) (pr 1) (pr 2) least (P.strictMono (by decide : (0:Fin 3)<1))
    (P.strictMono (by decide : (1:Fin 3)<2)) (ep 0) (ep 1) (ep 2)

theorem original {k g n : ℕ} (vector : Vector k g) (pos : 0<n) (v2 : n.factorization 2=k)
    (rank : (n.primeFactors.erase 2).card=3) (leastPrime : ∀p∈n.primeFactors.erase 2,g≤p) : OeisA245212.a n≠(σ 1 n:ℤ) := by
  let m:=ordCompl[2] n
  have cm : Odd m:=Nat.coprime_two_left.mp (Nat.coprime_ordCompl prime_two pos.ne')
  have ss : m.primeFactors=n.primeFactors.erase 2 := by
    dsimp [m];rw [←Nat.support_factorization,Nat.factorization_ordCompl,Finsupp.support_erase,Nat.support_factorization]
  have id : 2^k*m=n := by simpa only [v2,m] using Nat.ordProj_mul_ordCompl_eq_self n 2
  simpa only [id] using odd_part vector cm (ss ▸ rank) (by rwa [ss])


end OMA.RankThreeAtVector245212

end

section

/- The 32-times specialization of the arbitrary-order prefix certificates. -/
namespace OMA.RankThreeThirtyTwoMoving245212
abbrev atom := OMA.RankThreePowerPrefix245212.atom 5
export OMA.RankThreePowerPrefix245212 (row_high row_low single close)
end OMA.RankThreeThirtyTwoMoving245212

end

section

/- At any dyadic order k≥2, with all odd bases at least seven and at
most B, the first exponent cutoff uses sqrt B rather than 2 sqrt B.
The upper cutoff also keeps the actual dyadic cofactor in the denominator. -/
namespace OMA.RankThreePowerHeight245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.Height245212
open scoped ArithmeticFunction.sigma
open OMA.RankThreeFourLargeSmall245212 (erase0)

def budget (k B : ℕ) := 2^k*coefficientBound B (OMA.HeightLog245212.ceiling 4 B)
def limit (k B : ℕ) := max B.sqrt (Nat.log 7 (budget k B))

private theorem scaled {p : ℕ} (seven : 7≤p) (e : ℕ) :
    yr p e*((e:ℚ)+1)≤7/6 := by
  have pos : (1:ℚ)<p := by exact_mod_cast (by omega : 1<p)
  have bound : (7:ℚ)≤p := by exact_mod_cast seven
  unfold yr
  field_simp [show 0<(p:ℚ)-1 by linarith,show 0<(e:ℚ)+1 by positivity]
  linarith

private theorem two {k : ℕ} (hk : 2≤k) : yr 2 k≤2/3 := by
  unfold yr
  have z : (2:ℚ)≤k := by exact_mod_cast hk
  norm_num
  field_simp;linarith

private theorem strict_row {k B u v w j l : ℕ} (hk : 2≤k) (ub : u≤B) (su : 7≤u)
    (sv : 7≤v) (sw : 7≤w) (jl : B.sqrt<j) (ll : B.sqrt<l) :
    ((u:ℚ)-1)*(yr 2 k*yr v j*yr w l)<1 := by
  have a := scaled sv j
  have b := scaled sw l
  have non {p e : ℕ} (hp : 1<p) (he : 0<e) := (y_range hp he).1
  have posy := non (show 1<w by omega) (show 0<l by omega)
  have posv := non (show 1<v by omega) (show 0<j by omega)
  have uv : (u:ℚ)-1≥0 := sub_nonneg.mpr (by exact_mod_cast (show 1≤u by omega))
  have g := mul_le_mul a b (mul_nonneg posy (by positivity)) (by norm_num)
  have f := mul_le_mul (two hk) g (mul_nonneg (mul_nonneg posv (by positivity)) (mul_nonneg posy (by positivity))) (by norm_num)
  have natbd : u<(j+1)*(l+1) := ub.trans_lt ((Nat.lt_succ_sqrt B).trans_le
    (Nat.mul_le_mul (by omega) (by omega)))
  have div : ((u:ℚ)-1)<((j:ℚ)+1)*((l:ℚ)+1) := by
    have nb : (u:ℚ)<((j:ℚ)+1)*((l:ℚ)+1) := by exact_mod_cast natbd
    linarith
  apply (mul_lt_mul_iff_left₀ (show 0<((j:ℚ)+1)*((l:ℚ)+1) by positivity)).mp
  have f' := mul_le_mul_of_nonneg_left f uv
  nlinarith only [f',uv,div]

theorem shortest {k B p q r a b c : ℕ} (hk : 2≤k) (kb : k≤2*B)
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (sp : 7≤p) (pq : p<q) (qr : q<r) (rb : r≤B) (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (sol : OeisA245212.a (2^k*p^a*q^b*r^c)=(σ 1 (2^k*p^a*q^b*r^c):ℤ)) :
    a≤limit k B ∨ b≤limit k B ∨ c≤limit k B := by
  let P : Fin 4→ℕ := ![2,p,q,r]
  let E : Fin 4→ℕ := ![k,a,b,c]
  have pr (i : Fin 4) : (P i).Prime := by fin_cases i <;> simp [P,pp,qp,rp,prime_two]
  have inj : P.Injective := by intro i j hit;fin_cases i <;> fin_cases j <;> simp_all [P] <;> omega
  have pos (i : Fin 4) : 0<E i := by fin_cases i <;> simp [E,ap,bp,cp,show 0<k by omega]
  have bound (i : Fin 4) : P i≤B := by fin_cases i <;> simp [P] <;> omega
  have dt (i : Fin 4) : P i=2 → P i^E i≤B^(2*B) := by
    intro h
    fin_cases i
    · exact (Nat.pow_le_pow_left (by omega : 2≤B) k).trans (Nat.pow_le_pow_right (by omega) kb)
    · change p=2 at h;omega
    · change q=2 at h;omega
    · change r=2 at h;omega
  have id : total P E=2^k*p^a*q^b*r^c := by simp [total,Fin.prod_univ_four,P,E,mul_assoc]
  have high:=OMA.GuardedHeight245212.max_power P E pr dt pos inj bound (id ▸ sol)
  have cap:=OMA.HeightLog245212.four (lt_of_lt_of_le (pos 0) (le_sup (f:=E) (mem_univ 0))) high
  have eb (i : Fin 4) := (le_sup (f:=E) (mem_univ i)).trans cap
  have norm:=normalized_of_eq P pr inj E (id ▸ sol)
  by_contra! far
  obtain ⟨aa,bb,cc⟩:=far
  let s : Finset (Fin 4):={1,2,3}
  have big {v e : ℕ} (gv : 7≤v) (eg : limit k B<e) : budget k B<v^e :=
    ((Nat.lt_pow_succ_log_self (by decide : 1<7) _).trans_le
      (Nat.pow_le_pow_right (by decide) ((le_max_right ..).trans_lt eg))).trans_le
      (Nat.pow_le_pow_left gv _)
  have out : outside P E s=2^k := by simp [outside,Fin.prod_univ_four,P,E,s]
  have large (i) (hi : i∈s) : coefficientBound B (OMA.HeightLog245212.ceiling 4 B)*outside P E s<P i^E i := by
    rw [out,mul_comm]
    fin_cases i
    · simp [s] at hi
    · exact big sp aa
    · exact big (v:=q) (by omega) bb
    · exact big (v:=r) (by omega) cc
  have cut {e : ℕ} (ee : limit k B<e) : B.sqrt<e := (le_max_left ..).trans_lt ee
  have strict (i) (hi : i∈s) : ((P i:ℚ)-1)*(∏j∈univ.erase i,yr (P j) (E j))<1 := by
    rw [OMA.RankThreeFourLargeSmall245212.erase0]
    fin_cases i <;> simp [Fin.prod_univ_four,P,E,s] at hi ⊢
    · exact strict_row hk (by omega) sp (by omega) (by omega) (cut bb) (cut cc)
    · exact strict_row hk (by omega) (by omega) sp (by omega) (cut aa) (cut cc)
    · exact strict_row hk rb (by omega) sp (by omega) (cut aa) (cut bb)
  have same:=gap_eq _ _ pr pos s norm (enough _ _ pr bound eb s large)
  have lt:=strict_prod _ _ (fun i=>(pr i).one_lt) pos s (by decide) strict
  linarith

end OMA.RankThreePowerHeight245212

end

section

/- Unrestricted-exponent checker for the finite supports. Each oriented
table first screens the terminal divisibility in small residue classes. -/
namespace OMA.SixteenTable245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.Large245212
open OMA.CofactorEulerPair245212
open scoped ArithmeticFunction.sigma
open OMA.CofactorEulerPair245212 (checked)
open OMA.Large245212 (moments)

def last (p q A S T e : ℕ) :=
  let w:=A*wt p e
  let y:=S*sig p e
  let t:=T*OMA.Large245212.tax p e
  OMA.RankThreeLast245212.reject q w y t (OMA.RankThreeLast245212.len q w y t)

theorem last_sound {h p q e d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime) (oq : q≠2)
    (pc : h.Coprime p) (qc : h.Coprime q) (ne : p≠q) (dp : 0<d)
    (sol : OeisA245212.a (h*p^e*q^d)=(σ 1 (h*p^e*q^d):ℤ)) :
    last p q (W h) (σ 1 h) (h*σ 0 h) e=false := by
  have pos := hp.pos
  have cop:=qc.mul_left (((Nat.coprime_primes hp hq).mpr ne).pow_left e)
  have size:=OMA.RankThreeLast245212.length_eq (by positivity) hq oq cop sol
  have test:=OMA.RankThreeLast245212.reject_sound (by positivity) hq oq cop dp
    (show d≤OMA.RankThreeLast245212.len q (W (h*p^e)) (σ 1 (h*p^e)) (h*p^e*σ 0 (h*p^e)) by omega) sol
  obtain ⟨y,w⟩:=OMA.Large245212.moments hp e
  rw [w_mult.map_mul_of_coprime (pc.pow_right e), isMultiplicative_sigma.map_mul_of_coprime (pc.pow_right e),
    isMultiplicative_sigma.map_mul_of_coprime (pc.pow_right e), sigma_zero_apply_prime_pow hp] at test
  simpa only [last,w,y,OMA.Large245212.tax,mul_assoc,mul_comm,mul_left_comm] using test

/-- Scale residues once per prefix; use exact closed moments only for hits. -/
def residues (p q A S T e : ℕ) :=
  let w:=wt p e
  let y:=sig p e
  if ((A%q)*(w%q)+(S%q)*(y%q))%q≠0 then true else last p q A S T e

theorem residues_sound {h p q e d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime) (oq : q≠2)
    (pc : h.Coprime p) (qc : h.Coprime q) (ne : p≠q) (dp : 0<d)
    (sol : OeisA245212.a (h*p^e*q^d)=(σ 1 (h*p^e*q^d):ℤ)) :
    residues p q (W h) (σ 1 h) (h*σ 0 h) e=false := by
  have no:=last_sound hh hp hq oq pc qc ne dp sol
  unfold last OMA.RankThreeLast245212.reject at no
  dsimp only at no
  split at no
  · contradiction
  next hz =>
    have modEq : (W h*wt p e+σ 1 h*sig p e)%q=
        ((W h%q)*(wt p e%q)+(σ 1 h%q)*(sig p e%q))%q := by
      simp [Nat.add_mod,Nat.mul_mod]
    simp only [residues,←modEq,if_neg hz]
    exact last_sound hh hp hq oq pc qc ne dp sol


end OMA.SixteenTable245212

end

section

/- First enumerate a shortest exponent. The other two cannot be below it;
their increasing moments also exclude entire upper quadrants. -/
namespace OMA.SixteenMin245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.Large245212
open OMA.SixteenTable245212 (residues residues_sound)
open OMA.CofactorEulerPair245212
open scoped ArithmeticFunction.sigma
open OMA.CofactorEulerPair245212 (checked)
open OMA.Large245212 (moments)

theorem corner {p q A T z a b : ℕ} (hp : p.Prime) (hq : q.Prime) (za : z≤a) (zb : z≤b)
    (lt : (A:ℚ)*(X p (some a)*X q (some b))<2*(T:ℚ)) :
    A*wt p z*wt q z < 2*T*OMA.Large245212.tax p z*OMA.Large245212.tax q z := by
  have rises {s n m : ℕ} (sp : s.Prime) (nm : n ≤ m) : X s (some n)≤X s (some m) :=
    add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_left (y_anti sp.one_lt nm) 1)
      (sub_nonneg.mpr (by exact_mod_cast sp.one_le))) 1
  have inc:=mul_le_mul (rises hp za) (rises hq zb) (x_nonneg hq.one_lt _) (x_nonneg hp.one_lt _)
  have sm := (mul_le_mul_of_nonneg_left inc (Nat.cast_nonneg A : (0:ℚ)≤A)).trans_lt lt
  have factor (s) (pr : s.Prime) : X s (some z)*(OMA.Large245212.tax s z:ℚ)=(wt s z:ℚ) := by
    rw [(OMA.Large245212.moments pr z).2];simpa [OMA.Large245212.tax] using x_factor pr z
  have pos (s) (pr : s.Prime) : 0<(OMA.Large245212.tax s z:ℚ) := by have :=pr.pos;unfold OMA.Large245212.tax; positivity
  have res:=mul_lt_mul_of_pos_right sm (mul_pos (pos p hp) (pos q hq))
  have ordered : (A:ℚ)*(X p (some z)*X q (some z))*((OMA.Large245212.tax p z:ℚ)*OMA.Large245212.tax q z)= A*(wt p z:ℚ)*wt q z := by rw [←factor p hp,←factor q hq];ring
  rw [ordered] at res
  exact_mod_cast (by linarith only [res] : (A:ℚ)*wt p z*wt q z<2*T*OMA.Large245212.tax p z*OMA.Large245212.tax q z)


end OMA.SixteenMin245212

end

section

/- When the two-prime Euler defect is positive, the shorter exponent
belongs to two explicit integer intervals. This skips long intervals
without forming any prime powers or testing a single residue there. -/
namespace OMA.RankThreePowerBands245212
open Nat Finset OMA.Smooth245212 OMA.RankThreeFourSmallBounds245212 OMA.Height245212
open OMA.PairHeight245212 (scaledX)

open OMA.RankThreeLocalLengths245212 (lengths)

/-- Write D=Apq-Huv. If d≥a, the universal upper interval follows
from the two local geometric series. Beyond the short initial interval
C>A*u*(a+1), their coefficient has a known sign, giving the lower one. -/
theorem band {p q a d A S H : ℕ} (hp : p.Prime) (hq : q.Prime) (ad : a≤d)
    (big : H*(p-1)*(q-1)<A*p*q) (eq : Bal A S H p q a d) :
    let u:=p-1
    let v:=q-1
    let D:=A*p*q-H*u*v
    D*u*v*(a+1)≤A*p*q*(u+v) ∧
      (A+S*u*v≤A*u*(a+1) → A*q≤D*(a+1)) := by
  dsimp only
  let u:=p-1
  let v:=q-1
  let y:=Y p (some a)
  let z:=Y q (some d)
  let C:=A+S*u*v
  let D:=A*p*q-H*u*v
  let L:ℚ:=(a:ℚ)+1
  have pos : (0:ℚ)≤L := by dsimp [L];positivity
  have y0 : 0≤y := y_nonneg hp.one_lt _
  have z0 : 0≤z := y_nonneg hq.one_lt _
  have yb:=lengths hp a
  have zb:=lengths hq d
  change 1≤y*L ∧ y*u*L≤p at yb
  change 1≤z*((d:ℚ)+1) ∧ z*v*((d:ℚ)+1)≤q at zb
  have zup : z*v*L≤q := by
    apply le_trans _ zb.2
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg z0 (Nat.cast_nonneg v))
    dsimp [L];exact_mod_cast Nat.succ_le_succ ad
  have id := congrArg₂ (·*·) (OMA.PairHeight245212.scaledX p hp.one_lt (some a))
    (OMA.PairHeight245212.scaledX q hq.one_lt (some d))
  change X p (some a)*u*(X q (some d)*v)=((p:ℚ)-y)*((q:ℚ)-z) at id
  change (A:ℚ)*_+S*(y*z)=H at eq
  have de : (D:ℚ)=(A:ℚ)*p*q-H*u*v := by
    unfold D;rw [Nat.cast_sub (show H*u*v≤A*p*q from big.le)];push_cast;rfl
  have ce : (C:ℚ)=(A:ℚ)+S*u*v := by simp [C]
  have balance : (D:ℚ)=A*q*y+A*p*z-C*y*z := by
    rw [de,ce]
    linear_combination (u:ℚ)*v*eq - (A:ℚ)*id
  constructor
  · have first : (D:ℚ)≤A*q*y+A*p*z := by
      rw [balance];exact sub_le_self _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg C) y0) z0)
    have res := mul_le_mul_of_nonneg_right first (mul_nonneg (mul_nonneg (Nat.cast_nonneg u) (Nat.cast_nonneg v)) pos)
    have aa := mul_le_mul_of_nonneg_left yb.2 (show (0:ℚ)≤A*q*v by positivity)
    have bb := mul_le_mul_of_nonneg_left zup (show (0:ℚ)≤A*p*u by positivity)
    exact_mod_cast (by linarith only [res,aa,bb] : (D:ℚ)*u*v*((a:ℚ)+1)≤A*p*q*(u+v))
  · intro low
    have lowq : (C:ℚ)≤(A:ℚ)*u*L := by
      dsimp only [L];exact_mod_cast (show C≤A*u*(a+1) from low)
    have coef : (C:ℚ)*y≤A*p := by
      calc _ ≤ ((A:ℚ)*u*L)*y := mul_le_mul_of_nonneg_right lowq y0
           _ = (A:ℚ)*(y*u*L) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left yb.2 (Nat.cast_nonneg A)
    have first : (A:ℚ)*q*y≤D := by
      rw [balance];nlinarith only [mul_le_mul_of_nonneg_right coef z0]
    have res:=mul_le_mul_of_nonneg_right first pos
    have lo:=mul_le_mul_of_nonneg_left yb.1 (show (0:ℚ)≤A*q by positivity)
    exact_mod_cast (by linarith only [lo,res] : (A:ℚ)*q≤D*((a:ℚ)+1))

open OMA.CofactorEulerPair245212 (every)
open OMA.CofactorEulerPair245212 (checked)

def windows (p q A S H l h : ℕ) (f : ℕ→Bool) :=
  let u:=p-1
  let v:=q-1
  let D:=A*p*q-H*u*v
  let U:=min h (A*p*q*(u+v)/(D*u*v)-1)
  let L:=(A*q-1)/D
  let first:=(A+S*u*v-1)/(A*u)
  every l (min U (min first (L-1))) f && every (max l L) U f

theorem checked {p q A S H a d l h : ℕ} {f : ℕ→Bool}
    (pp : p.Prime) (qp : q.Prime) (ad : a≤d) (big : H*(p-1)*(q-1)<A*p*q)
    (bal : Bal A S H p q a d) (lb : l≤a) (ub : a≤h)
    (pass : windows p q A S H l h f=true) : f a=true := by
  let u:=p-1
  let v:=q-1
  let D:=A*p*q-H*u*v
  let L:=(A*q-1)/D
  have uboth:=band pp qp ad big bal
  change D*u*v*(a+1)≤A*p*q*(u+v) ∧ (A+S*u*v≤A*u*(a+1) → A*q≤D*(a+1)) at uboth
  have up : 0<u := Nat.sub_pos_of_lt pp.one_lt
  have vp : 0<v := Nat.sub_pos_of_lt qp.one_lt
  have dp : 0<D := Nat.sub_pos_of_lt big
  have ap : 0<A := by
    by_contra! no
    have az:A=0:=by omega
    simp only [az,zero_mul,Nat.not_lt_zero] at big
  have aq : 0<A*q := Nat.mul_pos ap qp.pos
  have posuv : 0<D*u*v := Nat.mul_pos (Nat.mul_pos dp up) vp
  have high : a+1≤A*p*q*(u+v)/(D*u*v) :=
    (Nat.le_div_iff_mul_le posuv).mpr (by rw [mul_comm];exact uboth.1)
  let U := min h (A*p*q*(u+v)/(D*u*v)-1)
  have aU : a≤U := le_min ub (by omega)
  change (every l (min U (min ((A+S*u*v-1)/(A*u)) (L-1))) f && every (max l L) U f)=true at pass
  obtain ⟨x,y⟩:=Bool.and_eq_true_iff.mp pass
  by_cases large : L≤a
  · exact OMA.CofactorEulerPair245212.checked y (max_le lb large) aU
  · have low : A*u*(a+1)<A+S*u*v := by
      by_contra! left
      have t:=uboth.2 left
      apply large
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul dp).mpr
      rw [mul_comm (Nat.succ a) D]
      change A*q-1<D*(a+1)
      omega
    have l0 : a≤(A+S*u*v-1)/(A*u) := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos ap up)).mpr
      rw [mul_comm]
      rw [Nat.mul_succ] at low
      omega
    exact OMA.CofactorEulerPair245212.checked x lb (le_min aU (le_min l0 (by omega)))

end OMA.RankThreePowerBands245212

end

section

/- Sieve for two unknown prime powers with a known lower bound on their
exponents. Only the two intervals containing the shorter exponent are tested. -/
namespace OMA.RankThreeBandTable245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.Large245212
open OMA.SixteenTable245212 (residues residues_sound)
open OMA.CofactorEulerPair245212
open OMA.RankThreePowerBands245212 (windows)
open scoped ArithmeticFunction.sigma
open OMA.SixteenMin245212 (corner)

abbrev LastTest := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def Sound (test : LastTest) : Prop := ∀ {h p q e d : ℕ}, 0<h → p.Prime → q.Prime →
  q≠2 → h.Coprime p → h.Coprime q → p≠q → 0<d → e≤d →
  OeisA245212.a (h*p^e*q^d)=(σ 1 (h*p^e*q^d):ℤ) → test p q (W h) (σ 1 h) (h*σ 0 h) e=false

def panelWith (test : LastTest) (h A S T p q z : ℕ) :=
  let lo:=2*T*(p-1)*(q-1)
  let hi:=A*p*q
  if A+S>2*T then false else if hi<lo then true else if hi=lo then false else
  if 2*T*OMA.Large245212.tax p z*OMA.Large245212.tax q z≤A*wt p z*wt q z then true else
    let E:=OMA.RankThreeFourSmallCut245212.horizon h A S T p q
    windows p q A S (2*T) z E (test p q A S T) &&
      windows q p A S (2*T) z E (test q p A S T)

theorem panelWith_sound {test : LastTest} (sound : Sound test) {h p q a b z : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (op : 3≤p) (pq : p<q) (pc : h.Coprime p) (qc : h.Coprime q) (ap : 0<a) (bp : 0<b)
    (za : z≤a) (zb : z≤b) (cert : panelWith test h (W h) (σ 1 h) (h*σ 0 h) p q z=true)
    (sol : OeisA245212.a (h*p^a*q^b)=(σ 1 (h*p^a*q^b):ℤ)) : False := by
  simp only [panelWith] at cert
  split at cert
  · contradiction
  next sub =>
    obtain ⟨cap,actual⟩:=original_cap hh hp hq pc qc pq.ne ap (by omega) sol
    split at cert
    · omega
    split at cert
    · contradiction
    next ne =>
      have lt : 2*(h*σ 0 h)*(p-1)*(q-1)<W h*p*q := by omega
      split at cert
      · exact (Nat.not_le.mpr (OMA.SixteenMin245212.corner hp hq za zb actual)) (by assumption)
      next =>
        have close:=OMA.RankThreeFourSmallCut245212.horizon_sound hh hp hq op pc qc pq ap bp lt sol
        obtain ⟨x,y⟩:=Bool.and_eq_true_iff.mp cert
        rcases le_total a b with ab|ba
        · rw [min_eq_left ab] at close
          have norm:=normalized hh hp hq pc qc pq.ne sol
          have band:=OMA.RankThreePowerBands245212.checked hp hq ab lt
            (show OMA.RankThreeFourSmallBounds245212.Bal _ _ _ _ _ _ _ by
              simpa only [OMA.RankThreeFourSmallBounds245212.Bal,Nat.cast_mul,Nat.cast_ofNat] using norm)
            za close x
          rw [sound hh hp hq (by omega) pc qc pq.ne bp ab sol] at band
          contradiction
        · rw [min_eq_right ba] at close
          have swap : OeisA245212.a (h*q^b*p^a)=(σ 1 (h*q^b*p^a):ℤ) := by rwa [mul_right_comm h (q^b)]
          have norm:=normalized hh hq hp qc pc pq.ne.symm swap
          have lt' : 2*(h*σ 0 h)*(q-1)*(p-1)<W h*q*p := by
            simpa only [mul_right_comm (2*(h*σ 0 h)),mul_right_comm (W h)] using lt
          have band:=OMA.RankThreePowerBands245212.checked hq hp ba lt'
            (show OMA.RankThreeFourSmallBounds245212.Bal _ _ _ _ _ _ _ by
              simpa only [OMA.RankThreeFourSmallBounds245212.Bal,Nat.cast_mul,Nat.cast_ofNat] using norm)
            zb close y
          rw [sound hh hq hp (by omega) qc pc pq.ne.symm ap ba swap] at band
          contradiction

abbrev panel := panelWith residues

theorem panel_sound {h p q a b z : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (op : 3≤p) (pq : p<q) (pc : h.Coprime p) (qc : h.Coprime q) (ap : 0<a) (bp : 0<b)
    (za : z≤a) (zb : z≤b) (cert : panel h (W h) (σ 1 h) (h*σ 0 h) p q z=true)
    (sol : OeisA245212.a (h*p^a*q^b)=(σ 1 (h*p^a*q^b):ℤ)) : False :=
  panelWith_sound (fun hh hp hq oq pc qc ne dp _ eq => residues_sound hh hp hq oq pc qc ne dp eq)
    hh hp hq op pq pc qc ap bp za zb cert sol

end OMA.RankThreeBandTable245212

end

section

/- A terminal prime power must divide the discrepancy of the two
cofactor moments. A short prefix of that p-adic test is sufficient to
skip exact reverse-digit evaluation for most shorter exponents. -/
namespace OMA.RankThreeBandPower245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.Large245212
open OMA.SixteenTable245212 (last last_sound)
open scoped ArithmeticFunction.sigma
open OMA.Large245212 (moments)

def test (depth p q A S T e : ℕ) :=
  let m:=q^(min depth e)
  if (A*wt p e)%m≠((q-1)*S*sig p e)%m then true else last p q A S T e

theorem test_sound {h p q e d : ℕ} (depth : ℕ) (hh : 0<h) (hp : p.Prime) (hq : q.Prime) (oq : q≠2)
    (pc : h.Coprime p) (qc : h.Coprime q) (ne : p≠q) (dp : 0<d) (ed : e≤d)
    (sol : OeisA245212.a (h*p^e*q^d)=(σ 1 (h*p^e*q^d):ℤ)) :
    test depth p q (W h) (σ 1 h) (h*σ 0 h) e=false := by
  have pp:=hp.pos
  have div:=OMA.PrimePowerDiv245212.power_divides (by positivity : 0<h*p^e) hq
    (qc.mul_left (((Nat.coprime_primes hp hq).mpr ne).pow_left e)) d sol
  have short:=dvd_trans (pow_dvd_pow (q:ℤ) ((min_le_right depth e).trans ed)) div
  have m : ((q-1)*σ 1 (h*p^e)) ≡ W (h*p^e) [MOD q^(min depth e)] := by
    apply Nat.modEq_iff_dvd.mpr
    push_cast [Nat.cast_sub hq.pos]
    exact short
  obtain ⟨y,w⟩:=OMA.Large245212.moments hp e
  rw [w_mult.map_mul_of_coprime (pc.pow_right e),isMultiplicative_sigma.map_mul_of_coprime (pc.pow_right e),
    ←w,←y,←mul_assoc] at m
  have clear : (W h*wt p e)%(q^(min depth e))=((q-1)*σ 1 h*sig p e)%(q^(min depth e)) := m.symm
  simp only [test,clear,ne_eq,not_true_eq_false,ite_false]
  exact last_sound hh hp hq oq pc qc ne dp sol

def panel (depth : ℕ) := OMA.RankThreeBandTable245212.panelWith (test depth)

theorem panel_sound (depth : ℕ) {h p q a b z : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (op : 3≤p) (pq : p<q) (pc : h.Coprime p) (qc : h.Coprime q) (ap : 0<a) (bp : 0<b)
    (za : z≤a) (zb : z≤b) (cert : panel depth h (W h) (σ 1 h) (h*σ 0 h) p q z=true)
    (sol : OeisA245212.a (h*p^a*q^b)=(σ 1 (h*p^a*q^b):ℤ)) : False :=
  OMA.RankThreeBandTable245212.panelWith_sound (fun hh hp hq oq pc qc ne dp ed eq=>
    test_sound depth hh hp hq oq pc qc ne dp ed eq) hh hp hq op pq pc qc ap bp za zb cert sol

end OMA.RankThreeBandPower245212

end

section

/- Kernel test for all three exponents at a fixed support and dyadic
order. No bound on the original number is required. -/
namespace OMA.RankThreePowerFixed245212
open Nat Finset ArithmeticFunction OMA.Large245212 OMA.Smooth245212
open OMA.RankThreePowerPrefix245212 (W2 S2 T2)
open OMA.RankThreePowerHeight245212 (limit)
open OMA.CofactorEulerPair245212 (every)
open scoped ArithmeticFunction.sigma
open OMA.Large245212 (moments)
open OMA.CofactorEulerPair245212 (checked)

def slot (k s p q a : ℕ) := OMA.RankThreeBandPower245212.panel 3 (2^k*s^a) (W2 k*wt s a) (S2 k*sig s a) (T2 k*OMA.Large245212.tax s a) p q a

theorem slot_sound {k s p q a b c : ℕ} (sp : s.Prime) (pp : p.Prime) (qp : q.Prime)
    (os : 2<s) (op : 2<p) (ps : s≠p) (qs : s≠q) (pq : p<q)
    (ab : a≤b) (ac : a≤c) (bp : 0<b) (cp : 0<c) (ck : slot k s p q a=true) :
    OeisA245212.a (2^k*s^a*p^b*q^c)≠(σ 1 (2^k*s^a*p^b*q^c):ℤ) := by
  obtain ⟨sg,wt⟩:=OMA.Large245212.moments sp a
  have cs : (2^k:ℕ).Coprime (s^a) := (((coprime_primes prime_two sp).mpr (by omega)).pow_left k).pow_right a
  have cop (t) (tp : t.Prime) (ot : 2<t) (st : s≠t) : (2^k*s^a).Coprime t :=
    (((coprime_primes prime_two tp).mpr (by omega)).pow_left k).mul_left (((coprime_primes sp tp).mpr st).pow_left a)
  have vals : W (2^k)=W2 k ∧ σ 1 (2^k)=S2 k ∧ σ 0 (2^k)=k+1 := by
    obtain ⟨y,x⟩:=OMA.Large245212.moments Nat.prime_two k
    exact ⟨x.symm,y.symm,sigma_zero_apply_prime_pow Nat.prime_two⟩
  have w : W (2^k*s^a)=W2 k*OMA.Large245212.wt s a := by rw [w_mult.map_mul_of_coprime cs,vals.1,wt]
  have y : σ 1 (2^k*s^a)=S2 k*OMA.Large245212.sig s a := by rw [isMultiplicative_sigma.map_mul_of_coprime cs,vals.2.1,sg]
  have t : 2^k*s^a*σ 0 (2^k*s^a)=T2 k*OMA.Large245212.tax s a := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cs,vals.2.2,sigma_zero_apply_prime_pow sp];simp only [T2,OMA.Large245212.tax];ring
  have hs:=sp.pos
  apply OMA.RankThreeBandPower245212.panel_sound 3 (by positivity) pp qp op pq (cop p pp op ps) (cop q qp (by omega) qs) bp cp ab ac
  simpa only [slot,w,y,t] using ck

def check (k B s p q : ℕ) := every 1 (limit k B) (slot k s p q)
def tables (k p q r : ℕ) := check k r p q r && check k r q p r && check k r r p q

theorem original {k p q r a b c : ℕ} (hk : 2≤k) (kr : k≤2*r)
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (p7 : 7≤p) (pq : p<q) (qr : q<r)
    (ap : 0<a) (bp : 0<b) (cp : 0<c) (ck : tables k p q r=true) :
    OeisA245212.a (2^k*p^a*q^b*r^c)≠(σ 1 (2^k*p^a*q^b*r^c):ℤ) := by
  intro eqn
  obtain ⟨⟨x,y⟩,z⟩:=(show (check k r p q r=true ∧ check k r q p r=true) ∧ check k r r p q=true by
    simpa only [tables,Bool.and_eq_true] using ck)
  have low:=OMA.RankThreePowerHeight245212.shortest hk kr pp qp rp p7 pq qr le_rfl ap bp cp eqn
  by_cases sm : a≤b ∧ a≤c
  · exact slot_sound pp qp rp (by omega) (by omega) pq.ne (pq.trans qr).ne qr sm.1 sm.2 bp cp
      (OMA.CofactorEulerPair245212.checked x ap (by omega)) eqn
  by_cases md : b≤c
  · exact slot_sound qp pp rp (by omega) (by omega) pq.ne.symm qr.ne (pq.trans qr) (by omega) md ap cp
      (OMA.CofactorEulerPair245212.checked y bp (by omega)) (by rwa [mul_right_comm (2^k) (q^b)])
  · exact slot_sound rp pp qp (by omega) (by omega) (pq.trans qr).ne.symm qr.ne.symm pq (by omega) (by omega) ap bp
      (OMA.CofactorEulerPair245212.checked z cp (by omega)) (by rwa [show 2^k*r^c*p^a*q^b=2^k*p^a*q^b*r^c by ring])

end OMA.RankThreePowerFixed245212

end

section

/- Short certificates for rank-three dyadic supports. Numerical bounds
are rechecked by the kernel before any interval is split. -/
namespace OMA.RankThreePowerCert245212
open OMA.RankThreePowerPrefix245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeEightMoving245212 (low line)
open OMA.RankThreeFourSmallFast245212 (quick)
open OMA.RankThreeMiddle245212 (joinEvery)
open OMA.CofactorEulerPair245212 (checked)

/-- Bisect a numerical interval; the two midpoint subintervals cover it. -/
theorem half {l r : ℕ} {f : ℕ→Bool}
    (left : every l ((l+r)/2) f=true) (right : every ((l+r)/2+1) r f=true) :
    every l r f=true := joinEvery left right

def h (k s e : ℕ) := 2^k*s^e
def A (k s e : ℕ) := W2 k*OMA.Large245212.wt s e
def S (k s e : ℕ) := S2 k*OMA.Large245212.sig s e
def T (k s e : ℕ) := T2 k*OMA.Large245212.tax s e
def R (s p : ℕ) := max s p+1

theorem high {k s p e B : ℕ}
    (v : A k s e+S k s e≤2*T k s e ∧ 2*T k s e*(p-1)<A k s e*p ∧
      OMA.RankThreePowerCut245212.cutoff (A k s e) (2*T k s e) p=B)
    (ok : every 1 B (line (A k s e) (S k s e) (T k s e) p (R s p))=true) :
    atom k s p e=true := row_high (h:=h k s e) rfl v.1 v.2.1 v.2.2 ok

def under (k s p e Q : ℕ) : Prop :=
  A k s e+S k s e≤2*T k s e ∧ A k s e*p<2*T k s e*(p-1) ∧
  2*T k s e*(p-1)/(2*T k s e*(p-1)-A k s e*p)=Q
instance (k s p e Q : ℕ) : Decidable (under k s p e Q) := by unfold under;infer_instance

theorem small {k s p e Q : ℕ} (v : under k s p e Q ∧ Q≤R s p+128)
    (ok : every (R s p) Q (quick (h k s e) (A k s e) (S k s e) (T k s e) p)=true) :
    atom k s p e=true := by
  apply row_low (h:=h k s e) (A:=A k s e) (S:=S k s e) (T:=T k s e) (R:=R s p) rfl v.1.1 v.1.2.1 v.1.2.2
  simpa only [low,if_pos v.2] using ok

theorem far {k s p e Q E : ℕ} (v : under k s p e Q ∧ ¬Q≤R s p+128 ∧
    OMA.RankThreeFourSmallNear245212.nearCap (h k s e) (A k s e) (S k s e) p Q=E)
    (factors : ((2*T k s e).primeFactorsList.all fun q=>decide (q<R s p ∨ ¬(h k s e).Coprime q) ||
      quick (h k s e) (A k s e) (S k s e) (T k s e) p q)=true)
    (ok : every 1 E (line (A k s e) (S k s e) (T k s e) p (R s p))=true) :
    atom k s p e=true := by
  apply row_low (h:=h k s e) (A:=A k s e) (S:=S k s e) (T:=T k s e) (R:=R s p) rfl v.1.1 v.1.2.1 v.1.2.2
  simpa only [low,if_neg v.2.1,v.2.2,factors,Bool.true_and] using ok

open OMA.RankThreePowerFixed245212 (slot check tables)

theorem table {k p q r E : ℕ} (height : OMA.RankThreePowerHeight245212.limit k r=E)
    (x : every 1 E (slot k p q r)=true) (y : every 1 E (slot k q p r)=true)
    (z : every 1 E (slot k r p q)=true) : tables k p q r=true := by
  simp only [tables,check,height,x,y,z,Bool.true_and]

/-- The uniform 72-place cover keeps arithmetic groups bounded in size;
the actual support height can be smaller than the last group. -/
theorem table72 {k p q r : ℕ} (height : OMA.RankThreePowerHeight245212.limit k r≤72)
    (x0 : every 1 12 (slot k p q r)=true)
    (x1 : every 13 24 (slot k p q r)=true)
    (x2 : every 25 36 (slot k p q r)=true)
    (x3 : every 37 48 (slot k p q r)=true)
    (x4 : every 49 60 (slot k p q r)=true)
    (x5 : every 61 72 (slot k p q r)=true)
    (y0 : every 1 12 (slot k q p r)=true)
    (y1 : every 13 24 (slot k q p r)=true)
    (y2 : every 25 36 (slot k q p r)=true)
    (y3 : every 37 48 (slot k q p r)=true)
    (y4 : every 49 60 (slot k q p r)=true)
    (y5 : every 61 72 (slot k q p r)=true)
    (z0 : every 1 12 (slot k r p q)=true)
    (z1 : every 13 24 (slot k r p q)=true)
    (z2 : every 25 36 (slot k r p q)=true)
    (z3 : every 37 48 (slot k r p q)=true)
    (z4 : every 49 60 (slot k r p q)=true)
    (z5 : every 61 72 (slot k r p q)=true) :
    tables k p q r=true := by
  have bound {f:ℕ→Bool} (whole : every 1 72 f=true) : every 1 (OMA.RankThreePowerHeight245212.limit k r) f=true := by
    apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨lo,up⟩:=List.mem_range'_1.mp hi
    exact OMA.CofactorEulerPair245212.checked whole lo (by omega)
  apply table rfl
  · exact bound (joinEvery (joinEvery x0 (joinEvery x1 x2)) (joinEvery x3 (joinEvery x4 x5)))
  · exact bound (joinEvery (joinEvery y0 (joinEvery y1 y2)) (joinEvery y3 (joinEvery y4 y5)))
  · exact bound (joinEvery (joinEvery z0 (joinEvery z1 z2)) (joinEvery z3 (joinEvery z4 z5)))

end OMA.RankThreePowerCert245212

end

section

namespace OMA.TwoFiftySixMoving11P13
open OMA.RankThreePowerCert245212 OMA.RankThreePowerPrefix245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem e11_1_13 : atom 8 11 13 1=true := by
  apply high (B:=11) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_2_13 : atom 8 11 13 2=true := by
  apply high (B:=2) (by decide +kernel)
  all_goals decide +kernel
private theorem row11_13 : every 1 2 (atom 8 11 13)=true := (joinEvery (single (f:=atom 8 11 13) e11_1_13) (single (f:=atom 8 11 13) e11_2_13))
private theorem e13_1_11 : atom 8 13 11 1=true := by
  apply high (B:=5) (by decide +kernel)
  all_goals decide +kernel
private theorem e13_2_11 : atom 8 13 11 2=true := by
  apply high (B:=2) (by decide +kernel)
  all_goals decide +kernel
private theorem row13_11 : every 1 2 (atom 8 13 11)=true := (joinEvery (single (f:=atom 8 13 11) e13_1_11) (single (f:=atom 8 13 11) e13_2_11))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 13<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*13^b*r^c)≠(σ 1 (256*11^a*13^b*r^c):ℤ) :=
  close (k:=8) (l:=3) (u:=3) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_13 row13_11
end OMA.TwoFiftySixMoving11P13

end

section

namespace OMA.TwoFiftySixMoving11P17
open OMA.RankThreePowerCert245212 OMA.RankThreePowerPrefix245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem e11_1_17 : atom 8 11 17 1=true := by
  apply small (Q:=80) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_2_17 : atom 8 11 17 2=true := by
  apply high (B:=12) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_3_17 : atom 8 11 17 3=true := by
  apply high (B:=3) (by decide +kernel)
  all_goals decide +kernel
private theorem row11_17 : every 1 3 (atom 8 11 17)=true := (joinEvery (single (f:=atom 8 11 17) e11_1_17) (joinEvery (single (f:=atom 8 11 17) e11_2_17) (single (f:=atom 8 11 17) e11_3_17)))
private theorem e17_1_11 : atom 8 17 11 1=true := by
  apply high (B:=13) (by decide +kernel)
  all_goals decide +kernel
private theorem e17_2_11 : atom 8 17 11 2=true := by
  apply high (B:=4) (by decide +kernel)
  all_goals decide +kernel
private theorem e17_3_11 : atom 8 17 11 3=true := by
  apply high (B:=3) (by decide +kernel)
  all_goals decide +kernel
private theorem row17_11 : every 1 3 (atom 8 17 11)=true := (joinEvery (single (f:=atom 8 17 11) e17_1_11) (joinEvery (single (f:=atom 8 17 11) e17_2_11) (single (f:=atom 8 17 11) e17_3_11)))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 17<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*17^b*r^c)≠(σ 1 (256*11^a*17^b*r^c):ℤ) :=
  close (k:=8) (l:=4) (u:=4) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_17 row17_11
end OMA.TwoFiftySixMoving11P17

end

section

namespace OMA.TwoFiftySixMoving11P19
open OMA.RankThreePowerCert245212 OMA.RankThreePowerPrefix245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem e11_1_19 : atom 8 11 19 1=true := by
  apply small (Q:=53) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_2_19 : atom 8 11 19 2=true := by
  apply far (Q:=491) (E:=40) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_3_19 : atom 8 11 19 3=true := by
  apply high (B:=7) (by decide +kernel)
  all_goals decide +kernel
private theorem row11_19 : every 1 3 (atom 8 11 19)=true := (joinEvery (single (f:=atom 8 11 19) e11_1_19) (joinEvery (single (f:=atom 8 11 19) e11_2_19) (single (f:=atom 8 11 19) e11_3_19)))
private theorem e19_1_11 : atom 8 19 11 1=true := by
  apply high (B:=25) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e19_2_11 : atom 8 19 11 2=true := by
  apply high (B:=6) (by decide +kernel)
  all_goals decide +kernel
private theorem e19_3_11 : atom 8 19 11 3=true := by
  apply high (B:=4) (by decide +kernel)
  all_goals decide +kernel
private theorem row19_11 : every 1 3 (atom 8 19 11)=true := (joinEvery (single (f:=atom 8 19 11) e19_1_11) (joinEvery (single (f:=atom 8 19 11) e19_2_11) (single (f:=atom 8 19 11) e19_3_11)))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 19<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*19^b*r^c)≠(σ 1 (256*11^a*19^b*r^c):ℤ) :=
  close (k:=8) (l:=4) (u:=4) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_19 row19_11
end OMA.TwoFiftySixMoving11P19

end

section

namespace OMA.TwoFiftySixMoving11P23
open OMA.RankThreePowerCert245212 OMA.RankThreePowerPrefix245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem e11_1_23 : atom 8 11 23 1=true := by
  apply small (Q:=35) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_2_23 : atom 8 11 23 2=true := by
  apply small (Q:=86) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_3_23 : atom 8 11 23 3=true := by
  apply far (Q:=323) (E:=42) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_4_23 : atom 8 11 23 4=true := by
  apply high (B:=21) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_5_23 : atom 8 11 23 5=true := by
  apply high (B:=7) (by decide +kernel)
  all_goals decide +kernel
private theorem row11_23 : every 1 5 (atom 8 11 23)=true := (joinEvery (joinEvery (single (f:=atom 8 11 23) e11_1_23) (single (f:=atom 8 11 23) e11_2_23)) (joinEvery (single (f:=atom 8 11 23) e11_3_23) (joinEvery (single (f:=atom 8 11 23) e11_4_23) (single (f:=atom 8 11 23) e11_5_23))))
private theorem e23_1_11 : atom 8 23 11 1=true := by
  apply far (Q:=1384) (E:=65) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_2_11 : atom 8 23 11 2=true := by
  apply high (B:=13) (by decide +kernel)
  all_goals decide +kernel
private theorem e23_3_11 : atom 8 23 11 3=true := by
  apply high (B:=8) (by decide +kernel)
  all_goals decide +kernel
private theorem e23_4_11 : atom 8 23 11 4=true := by
  apply high (B:=6) (by decide +kernel)
  all_goals decide +kernel
private theorem e23_5_11 : atom 8 23 11 5=true := by
  apply high (B:=5) (by decide +kernel)
  all_goals decide +kernel
private theorem row23_11 : every 1 5 (atom 8 23 11)=true := (joinEvery (joinEvery (single (f:=atom 8 23 11) e23_1_11) (single (f:=atom 8 23 11) e23_2_11)) (joinEvery (single (f:=atom 8 23 11) e23_3_11) (joinEvery (single (f:=atom 8 23 11) e23_4_11) (single (f:=atom 8 23 11) e23_5_11))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 23<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*23^b*r^c)≠(σ 1 (256*11^a*23^b*r^c):ℤ) :=
  close (k:=8) (l:=6) (u:=6) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_23 row23_11
end OMA.TwoFiftySixMoving11P23

end

section

namespace OMA.TwoFiftySixMoving11P29
open OMA.RankThreePowerCert245212 OMA.RankThreePowerPrefix245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem e11_1_29 : atom 8 11 29 1=true := by
  apply small (Q:=26) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_2_29 : atom 8 11 29 2=true := by
  apply small (Q:=48) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_3_29 : atom 8 11 29 3=true := by
  apply small (Q:=80) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_4_29 : atom 8 11 29 4=true := by
  apply small (Q:=136) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_5_29 : atom 8 11 29 5=true := by
  apply far (Q:=254) (E:=47) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_6_29 : atom 8 11 29 6=true := by
  apply far (Q:=655) (E:=50) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_7_29 : atom 8 11 29 7=true := by
  apply high (B:=124) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_8_29 : atom 8 11 29 8=true := by
  apply high (B:=20) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_9_29 : atom 8 11 29 9=true := by
  apply high (B:=11) (by decide +kernel)
  all_goals decide +kernel
private theorem row11_29 : every 1 9 (atom 8 11 29)=true := (joinEvery (joinEvery (joinEvery (single (f:=atom 8 11 29) e11_1_29) (single (f:=atom 8 11 29) e11_2_29)) (joinEvery (single (f:=atom 8 11 29) e11_3_29) (single (f:=atom 8 11 29) e11_4_29))) (joinEvery (joinEvery (single (f:=atom 8 11 29) e11_5_29) (single (f:=atom 8 11 29) e11_6_29)) (joinEvery (single (f:=atom 8 11 29) e11_7_29) (joinEvery (single (f:=atom 8 11 29) e11_8_29) (single (f:=atom 8 11 29) e11_9_29)))))
private theorem e29_1_11 : atom 8 29 11 1=true := by
  apply far (Q:=195) (E:=65) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e29_2_11 : atom 8 29 11 2=true := by
  apply high (B:=111) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e29_3_11 : atom 8 29 11 3=true := by
  apply high (B:=24) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e29_4_11 : atom 8 29 11 4=true := by
  apply high (B:=16) (by decide +kernel)
  all_goals decide +kernel
private theorem e29_5_11 : atom 8 29 11 5=true := by
  apply high (B:=13) (by decide +kernel)
  all_goals decide +kernel
private theorem e29_6_11 : atom 8 29 11 6=true := by
  apply high (B:=11) (by decide +kernel)
  all_goals decide +kernel
private theorem e29_7_11 : atom 8 29 11 7=true := by
  apply high (B:=10) (by decide +kernel)
  all_goals decide +kernel
private theorem e29_8_11 : atom 8 29 11 8=true := by
  apply high (B:=10) (by decide +kernel)
  all_goals decide +kernel
private theorem e29_9_11 : atom 8 29 11 9=true := by
  apply high (B:=9) (by decide +kernel)
  all_goals decide +kernel
private theorem row29_11 : every 1 9 (atom 8 29 11)=true := (joinEvery (joinEvery (joinEvery (single (f:=atom 8 29 11) e29_1_11) (single (f:=atom 8 29 11) e29_2_11)) (joinEvery (single (f:=atom 8 29 11) e29_3_11) (single (f:=atom 8 29 11) e29_4_11))) (joinEvery (joinEvery (single (f:=atom 8 29 11) e29_5_11) (single (f:=atom 8 29 11) e29_6_11)) (joinEvery (single (f:=atom 8 29 11) e29_7_11) (joinEvery (single (f:=atom 8 29 11) e29_8_11) (single (f:=atom 8 29 11) e29_9_11)))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 29<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*29^b*r^c)≠(σ 1 (256*11^a*29^b*r^c):ℤ) :=
  close (k:=8) (l:=10) (u:=10) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_29 row29_11
end OMA.TwoFiftySixMoving11P29

end

section

namespace OMA.TwoFiftySixMoving11P31
open OMA.RankThreePowerCert245212 OMA.RankThreePowerPrefix245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem e11_1_31 : atom 8 11 31 1=true := by
  apply small (Q:=25) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_2_31 : atom 8 11 31 2=true := by
  apply small (Q:=43) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_3_31 : atom 8 11 31 3=true := by
  apply small (Q:=68) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_4_31 : atom 8 11 31 4=true := by
  apply small (Q:=104) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_5_31 : atom 8 11 31 5=true := by
  apply small (Q:=160) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_6_31 : atom 8 11 31 6=true := by
  apply far (Q:=261) (E:=50) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_7_31 : atom 8 11 31 7=true := by
  apply far (Q:=496) (E:=53) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_8_31 : atom 8 11 31 8=true := by
  apply far (Q:=1633) (E:=57) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_9_31 : atom 8 11 31 9=true := by
  apply high (B:=64) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_10_31 : atom 8 11 31 10=true := by
  apply high (B:=22) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_11_31 : atom 8 11 31 11=true := by
  apply high (B:=14) (by decide +kernel)
  all_goals decide +kernel
private theorem row11_31 : every 1 11 (atom 8 11 31)=true := (joinEvery (joinEvery (joinEvery (single (f:=atom 8 11 31) e11_1_31) (single (f:=atom 8 11 31) e11_2_31)) (joinEvery (single (f:=atom 8 11 31) e11_3_31) (joinEvery (single (f:=atom 8 11 31) e11_4_31) (single (f:=atom 8 11 31) e11_5_31)))) (joinEvery (joinEvery (single (f:=atom 8 11 31) e11_6_31) (joinEvery (single (f:=atom 8 11 31) e11_7_31) (single (f:=atom 8 11 31) e11_8_31))) (joinEvery (single (f:=atom 8 11 31) e11_9_31) (joinEvery (single (f:=atom 8 11 31) e11_10_31) (single (f:=atom 8 11 31) e11_11_31)))))
private theorem e31_1_11 : atom 8 31 11 1=true := by
  apply far (Q:=161) (E:=65) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e31_2_11 : atom 8 31 11 2=true := by
  apply far (Q:=1634) (E:=76) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e31_3_11 : atom 8 31 11 3=true := by
  apply high (B:=44) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e31_4_11 : atom 8 31 11 4=true := by
  apply high (B:=24) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e31_5_11 : atom 8 31 11 5=true := by
  apply high (B:=19) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e31_6_11 : atom 8 31 11 6=true := by
  apply high (B:=16) (by decide +kernel)
  all_goals decide +kernel
private theorem e31_7_11 : atom 8 31 11 7=true := by
  apply high (B:=14) (by decide +kernel)
  all_goals decide +kernel
private theorem e31_8_11 : atom 8 31 11 8=true := by
  apply high (B:=13) (by decide +kernel)
  all_goals decide +kernel
private theorem e31_9_11 : atom 8 31 11 9=true := by
  apply high (B:=12) (by decide +kernel)
  all_goals decide +kernel
private theorem e31_10_11 : atom 8 31 11 10=true := by
  apply high (B:=12) (by decide +kernel)
  all_goals decide +kernel
private theorem e31_11_11 : atom 8 31 11 11=true := by
  apply high (B:=11) (by decide +kernel)
  all_goals decide +kernel
private theorem row31_11 : every 1 11 (atom 8 31 11)=true := (joinEvery (joinEvery (joinEvery (single (f:=atom 8 31 11) e31_1_11) (single (f:=atom 8 31 11) e31_2_11)) (joinEvery (single (f:=atom 8 31 11) e31_3_11) (joinEvery (single (f:=atom 8 31 11) e31_4_11) (single (f:=atom 8 31 11) e31_5_11)))) (joinEvery (joinEvery (single (f:=atom 8 31 11) e31_6_11) (joinEvery (single (f:=atom 8 31 11) e31_7_11) (single (f:=atom 8 31 11) e31_8_11))) (joinEvery (single (f:=atom 8 31 11) e31_9_11) (joinEvery (single (f:=atom 8 31 11) e31_10_11) (single (f:=atom 8 31 11) e31_11_11)))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 31<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*31^b*r^c)≠(σ 1 (256*11^a*31^b*r^c):ℤ) :=
  close (k:=8) (l:=12) (u:=12) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_31 row31_11
end OMA.TwoFiftySixMoving11P31

end

section

namespace OMA.TwoFiftySixMoving11P37
open OMA.RankThreePowerCert245212 OMA.RankThreePowerPrefix245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem e11_1_37 : atom 8 11 37 1=true := by
  apply small (Q:=22) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_2_37 : atom 8 11 37 2=true := by
  apply small (Q:=35) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_3_37 : atom 8 11 37 3=true := by
  apply small (Q:=50) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_4_37 : atom 8 11 37 4=true := by
  apply small (Q:=67) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_5_37 : atom 8 11 37 5=true := by
  apply small (Q:=86) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_6_37 : atom 8 11 37 6=true := by
  apply small (Q:=108) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_7_37 : atom 8 11 37 7=true := by
  apply small (Q:=135) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_8_37 : atom 8 11 37 8=true := by
  apply far (Q:=167) (E:=55) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_9_37 : atom 8 11 37 9=true := by
  apply far (Q:=205) (E:=58) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_10_37 : atom 8 11 37 10=true := by
  apply far (Q:=252) (E:=62) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_11_37 : atom 8 11 37 11=true := by
  apply far (Q:=313) (E:=67) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_12_37 : atom 8 11 37 12=true := by
  apply far (Q:=392) (E:=70) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_13_37 : atom 8 11 37 13=true := by
  apply far (Q:=500) (E:=72) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_14_37 : atom 8 11 37 14=true := by
  apply far (Q:=658) (E:=77) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_15_37 : atom 8 11 37 15=true := by
  apply far (Q:=910) (E:=80) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_16_37 : atom 8 11 37 16=true := by
  apply far (Q:=1371) (E:=82) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_17_37 : atom 8 11 37 17=true := by
  apply far (Q:=2495) (E:=87) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_18_37 : atom 8 11 37 18=true := by
  apply far (Q:=9361) (E:=90) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_19_37 : atom 8 11 37 19=true := by
  apply high (B:=175) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_20_37 : atom 8 11 37 20=true := by
  apply high (B:=68) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_21_37 : atom 8 11 37 21=true := by
  apply high (B:=44) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_22_37 : atom 8 11 37 22=true := by
  apply high (B:=33) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_23_37 : atom 8 11 37 23=true := by
  apply high (B:=26) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem row11_37 : every 1 23 (atom 8 11 37)=true := (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 8 11 37) e11_1_37) (single (f:=atom 8 11 37) e11_2_37)) (joinEvery (single (f:=atom 8 11 37) e11_3_37) (joinEvery (single (f:=atom 8 11 37) e11_4_37) (single (f:=atom 8 11 37) e11_5_37)))) (joinEvery (joinEvery (single (f:=atom 8 11 37) e11_6_37) (joinEvery (single (f:=atom 8 11 37) e11_7_37) (single (f:=atom 8 11 37) e11_8_37))) (joinEvery (single (f:=atom 8 11 37) e11_9_37) (joinEvery (single (f:=atom 8 11 37) e11_10_37) (single (f:=atom 8 11 37) e11_11_37))))) (joinEvery (joinEvery (joinEvery (single (f:=atom 8 11 37) e11_12_37) (joinEvery (single (f:=atom 8 11 37) e11_13_37) (single (f:=atom 8 11 37) e11_14_37))) (joinEvery (single (f:=atom 8 11 37) e11_15_37) (joinEvery (single (f:=atom 8 11 37) e11_16_37) (single (f:=atom 8 11 37) e11_17_37)))) (joinEvery (joinEvery (single (f:=atom 8 11 37) e11_18_37) (joinEvery (single (f:=atom 8 11 37) e11_19_37) (single (f:=atom 8 11 37) e11_20_37))) (joinEvery (single (f:=atom 8 11 37) e11_21_37) (joinEvery (single (f:=atom 8 11 37) e11_22_37) (single (f:=atom 8 11 37) e11_23_37))))))
private theorem e37_1_11 : atom 8 37 11 1=true := by
  apply small (Q:=114) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_2_11 : atom 8 37 11 2=true := by
  apply far (Q:=242) (E:=76) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_3_11 : atom 8 37 11 3=true := by
  apply far (Q:=556) (E:=90) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_4_11 : atom 8 37 11 4=true := by
  apply far (Q:=2495) (E:=100) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_5_11 : atom 8 37 11 5=true := by
  apply high (B:=187) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_6_11 : atom 8 37 11 6=true := by
  apply high (B:=82) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_7_11 : atom 8 37 11 7=true := by
  apply high (B:=58) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_8_11 : atom 8 37 11 8=true := by
  apply high (B:=47) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_9_11 : atom 8 37 11 9=true := by
  apply high (B:=40) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_10_11 : atom 8 37 11 10=true := by
  apply high (B:=36) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_11_11 : atom 8 37 11 11=true := by
  apply high (B:=34) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_12_11 : atom 8 37 11 12=true := by
  apply high (B:=32) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_13_11 : atom 8 37 11 13=true := by
  apply high (B:=30) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_14_11 : atom 8 37 11 14=true := by
  apply high (B:=29) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_15_11 : atom 8 37 11 15=true := by
  apply high (B:=28) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_16_11 : atom 8 37 11 16=true := by
  apply high (B:=27) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_17_11 : atom 8 37 11 17=true := by
  apply high (B:=26) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_18_11 : atom 8 37 11 18=true := by
  apply high (B:=26) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_19_11 : atom 8 37 11 19=true := by
  apply high (B:=25) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_20_11 : atom 8 37 11 20=true := by
  apply high (B:=25) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_21_11 : atom 8 37 11 21=true := by
  apply high (B:=24) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_22_11 : atom 8 37 11 22=true := by
  apply high (B:=24) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e37_23_11 : atom 8 37 11 23=true := by
  apply high (B:=23) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem row37_11 : every 1 23 (atom 8 37 11)=true := (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 8 37 11) e37_1_11) (single (f:=atom 8 37 11) e37_2_11)) (joinEvery (single (f:=atom 8 37 11) e37_3_11) (joinEvery (single (f:=atom 8 37 11) e37_4_11) (single (f:=atom 8 37 11) e37_5_11)))) (joinEvery (joinEvery (single (f:=atom 8 37 11) e37_6_11) (joinEvery (single (f:=atom 8 37 11) e37_7_11) (single (f:=atom 8 37 11) e37_8_11))) (joinEvery (single (f:=atom 8 37 11) e37_9_11) (joinEvery (single (f:=atom 8 37 11) e37_10_11) (single (f:=atom 8 37 11) e37_11_11))))) (joinEvery (joinEvery (joinEvery (single (f:=atom 8 37 11) e37_12_11) (joinEvery (single (f:=atom 8 37 11) e37_13_11) (single (f:=atom 8 37 11) e37_14_11))) (joinEvery (single (f:=atom 8 37 11) e37_15_11) (joinEvery (single (f:=atom 8 37 11) e37_16_11) (single (f:=atom 8 37 11) e37_17_11)))) (joinEvery (joinEvery (single (f:=atom 8 37 11) e37_18_11) (joinEvery (single (f:=atom 8 37 11) e37_19_11) (single (f:=atom 8 37 11) e37_20_11))) (joinEvery (single (f:=atom 8 37 11) e37_21_11) (joinEvery (single (f:=atom 8 37 11) e37_22_11) (single (f:=atom 8 37 11) e37_23_11))))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 37<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*37^b*r^c)≠(σ 1 (256*11^a*37^b*r^c):ℤ) :=
  close (k:=8) (l:=24) (u:=24) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_37 row37_11
end OMA.TwoFiftySixMoving11P37

end

section

namespace OMA.TwoFiftySixMoving11P41
open OMA.RankThreePowerCert245212 OMA.RankThreePowerPrefix245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem e11_1_41 : atom 8 11 41 1=true := by
  apply small (Q:=21) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_2_41 : atom 8 11 41 2=true := by
  apply small (Q:=32) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_3_41 : atom 8 11 41 3=true := by
  apply small (Q:=44) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_4_41 : atom 8 11 41 4=true := by
  apply small (Q:=56) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_5_41 : atom 8 11 41 5=true := by
  apply small (Q:=70) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_6_41 : atom 8 11 41 6=true := by
  apply small (Q:=84) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_7_41 : atom 8 11 41 7=true := by
  apply small (Q:=99) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_8_41 : atom 8 11 41 8=true := by
  apply small (Q:=115) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_9_41 : atom 8 11 41 9=true := by
  apply small (Q:=132) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_10_41 : atom 8 11 41 10=true := by
  apply small (Q:=150) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_11_41 : atom 8 11 41 11=true := by
  apply small (Q:=169) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_12_41 : atom 8 11 41 12=true := by
  apply far (Q:=190) (E:=67) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_13_41 : atom 8 11 41 13=true := by
  apply far (Q:=213) (E:=70) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_14_41 : atom 8 11 41 14=true := by
  apply far (Q:=237) (E:=75) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_15_41 : atom 8 11 41 15=true := by
  apply far (Q:=263) (E:=77) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_16_41 : atom 8 11 41 16=true := by
  apply far (Q:=291) (E:=80) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_17_41 : atom 8 11 41 17=true := by
  apply far (Q:=322) (E:=85) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_18_41 : atom 8 11 41 18=true := by
  apply far (Q:=355) (E:=87) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_19_41 : atom 8 11 41 19=true := by
  apply far (Q:=392) (E:=90) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_20_41 : atom 8 11 41 20=true := by
  apply far (Q:=433) (E:=95) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_21_41 : atom 8 11 41 21=true := by
  apply far (Q:=478) (E:=97) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_22_41 : atom 8 11 41 22=true := by
  apply far (Q:=528) (E:=100) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_23_41 : atom 8 11 41 23=true := by
  apply far (Q:=584) (E:=105) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_24_41 : atom 8 11 41 24=true := by
  apply far (Q:=648) (E:=107) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_25_41 : atom 8 11 41 25=true := by
  apply far (Q:=720) (E:=110) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_26_41 : atom 8 11 41 26=true := by
  apply far (Q:=802) (E:=115) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_27_41 : atom 8 11 41 27=true := by
  apply far (Q:=898) (E:=117) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_28_41 : atom 8 11 41 28=true := by
  apply far (Q:=1010) (E:=120) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_29_41 : atom 8 11 41 29=true := by
  apply far (Q:=1143) (E:=125) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_30_41 : atom 8 11 41 30=true := by
  apply far (Q:=1304) (E:=127) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_31_41 : atom 8 11 41 31=true := by
  apply far (Q:=1501) (E:=132) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_32_41 : atom 8 11 41 32=true := by
  apply far (Q:=1751) (E:=135) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_33_41 : atom 8 11 41 33=true := by
  apply far (Q:=2076) (E:=137) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_34_41 : atom 8 11 41 34=true := by
  apply far (Q:=2517) (E:=142) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_35_41 : atom 8 11 41 35=true := by
  apply far (Q:=3147) (E:=145) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_36_41 : atom 8 11 41 36=true := by
  apply far (Q:=4124) (E:=147) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_37_41 : atom 8 11 41 37=true := by
  apply far (Q:=5842) (E:=152) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_38_41 : atom 8 11 41 38=true := by
  apply far (Q:=9659) (E:=155) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_39_41 : atom 8 11 41 39=true := by
  apply far (Q:=25469) (E:=157) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_40_41 : atom 8 11 41 40=true := by
  apply high (B:=1142) (by decide +kernel)
  iterate 7 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_41_41 : atom 8 11 41 41=true := by
  apply high (B:=311) (by decide +kernel)
  iterate 5 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_42_41 : atom 8 11 41 42=true := by
  apply high (B:=183) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_43_41 : atom 8 11 41 43=true := by
  apply high (B:=131) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_44_41 : atom 8 11 41 44=true := by
  apply high (B:=103) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_45_41 : atom 8 11 41 45=true := by
  apply high (B:=85) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_46_41 : atom 8 11 41 46=true := by
  apply high (B:=73) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_47_41 : atom 8 11 41 47=true := by
  apply high (B:=65) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_48_41 : atom 8 11 41 48=true := by
  apply high (B:=58) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_49_41 : atom 8 11 41 49=true := by
  apply high (B:=53) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem row11_41 : every 1 49 (atom 8 11 41)=true := (joinEvery (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 8 11 41) e11_1_41) (joinEvery (single (f:=atom 8 11 41) e11_2_41) (single (f:=atom 8 11 41) e11_3_41))) (joinEvery (single (f:=atom 8 11 41) e11_4_41) (joinEvery (single (f:=atom 8 11 41) e11_5_41) (single (f:=atom 8 11 41) e11_6_41)))) (joinEvery (joinEvery (single (f:=atom 8 11 41) e11_7_41) (joinEvery (single (f:=atom 8 11 41) e11_8_41) (single (f:=atom 8 11 41) e11_9_41))) (joinEvery (single (f:=atom 8 11 41) e11_10_41) (joinEvery (single (f:=atom 8 11 41) e11_11_41) (single (f:=atom 8 11 41) e11_12_41))))) (joinEvery (joinEvery (joinEvery (single (f:=atom 8 11 41) e11_13_41) (joinEvery (single (f:=atom 8 11 41) e11_14_41) (single (f:=atom 8 11 41) e11_15_41))) (joinEvery (single (f:=atom 8 11 41) e11_16_41) (joinEvery (single (f:=atom 8 11 41) e11_17_41) (single (f:=atom 8 11 41) e11_18_41)))) (joinEvery (joinEvery (single (f:=atom 8 11 41) e11_19_41) (joinEvery (single (f:=atom 8 11 41) e11_20_41) (single (f:=atom 8 11 41) e11_21_41))) (joinEvery (single (f:=atom 8 11 41) e11_22_41) (joinEvery (single (f:=atom 8 11 41) e11_23_41) (single (f:=atom 8 11 41) e11_24_41)))))) (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 8 11 41) e11_25_41) (joinEvery (single (f:=atom 8 11 41) e11_26_41) (single (f:=atom 8 11 41) e11_27_41))) (joinEvery (single (f:=atom 8 11 41) e11_28_41) (joinEvery (single (f:=atom 8 11 41) e11_29_41) (single (f:=atom 8 11 41) e11_30_41)))) (joinEvery (joinEvery (single (f:=atom 8 11 41) e11_31_41) (joinEvery (single (f:=atom 8 11 41) e11_32_41) (single (f:=atom 8 11 41) e11_33_41))) (joinEvery (single (f:=atom 8 11 41) e11_34_41) (joinEvery (single (f:=atom 8 11 41) e11_35_41) (single (f:=atom 8 11 41) e11_36_41))))) (joinEvery (joinEvery (joinEvery (single (f:=atom 8 11 41) e11_37_41) (joinEvery (single (f:=atom 8 11 41) e11_38_41) (single (f:=atom 8 11 41) e11_39_41))) (joinEvery (single (f:=atom 8 11 41) e11_40_41) (joinEvery (single (f:=atom 8 11 41) e11_41_41) (single (f:=atom 8 11 41) e11_42_41)))) (joinEvery (joinEvery (single (f:=atom 8 11 41) e11_43_41) (joinEvery (single (f:=atom 8 11 41) e11_44_41) (single (f:=atom 8 11 41) e11_45_41))) (joinEvery (joinEvery (single (f:=atom 8 11 41) e11_46_41) (single (f:=atom 8 11 41) e11_47_41)) (joinEvery (single (f:=atom 8 11 41) e11_48_41) (single (f:=atom 8 11 41) e11_49_41)))))))
private theorem e41_1_11 : atom 8 41 11 1=true := by
  apply small (Q:=99) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_2_11 : atom 8 41 11 2=true := by
  apply small (Q:=169) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_3_11 : atom 8 41 11 3=true := by
  apply far (Q:=263) (E:=90) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_4_11 : atom 8 41 11 4=true := by
  apply far (Q:=392) (E:=101) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_5_11 : atom 8 41 11 5=true := by
  apply far (Q:=584) (E:=111) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_6_11 : atom 8 41 11 6=true := by
  apply far (Q:=898) (E:=128) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_7_11 : atom 8 41 11 7=true := by
  apply far (Q:=1501) (E:=139) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_8_11 : atom 8 41 11 8=true := by
  apply far (Q:=3147) (E:=149) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_9_11 : atom 8 41 11 9=true := by
  apply far (Q:=25469) (E:=172) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_10_11 : atom 8 41 11 10=true := by
  apply high (B:=529) (by decide +kernel)
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_11_11 : atom 8 41 11 11=true := by
  apply high (B:=263) (by decide +kernel)
  iterate 5 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_12_11 : atom 8 41 11 12=true := by
  apply high (B:=184) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_13_11 : atom 8 41 11 13=true := by
  apply high (B:=146) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_14_11 : atom 8 41 11 14=true := by
  apply high (B:=124) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_15_11 : atom 8 41 11 15=true := by
  apply high (B:=110) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_16_11 : atom 8 41 11 16=true := by
  apply high (B:=99) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_17_11 : atom 8 41 11 17=true := by
  apply high (B:=92) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_18_11 : atom 8 41 11 18=true := by
  apply high (B:=86) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_19_11 : atom 8 41 11 19=true := by
  apply high (B:=81) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_20_11 : atom 8 41 11 20=true := by
  apply high (B:=77) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_21_11 : atom 8 41 11 21=true := by
  apply high (B:=74) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_22_11 : atom 8 41 11 22=true := by
  apply high (B:=71) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_23_11 : atom 8 41 11 23=true := by
  apply high (B:=69) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_24_11 : atom 8 41 11 24=true := by
  apply high (B:=67) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_25_11 : atom 8 41 11 25=true := by
  apply high (B:=65) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_26_11 : atom 8 41 11 26=true := by
  apply high (B:=64) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_27_11 : atom 8 41 11 27=true := by
  apply high (B:=62) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_28_11 : atom 8 41 11 28=true := by
  apply high (B:=61) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_29_11 : atom 8 41 11 29=true := by
  apply high (B:=60) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_30_11 : atom 8 41 11 30=true := by
  apply high (B:=59) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_31_11 : atom 8 41 11 31=true := by
  apply high (B:=58) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_32_11 : atom 8 41 11 32=true := by
  apply high (B:=57) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_33_11 : atom 8 41 11 33=true := by
  apply high (B:=56) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_34_11 : atom 8 41 11 34=true := by
  apply high (B:=56) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_35_11 : atom 8 41 11 35=true := by
  apply high (B:=55) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_36_11 : atom 8 41 11 36=true := by
  apply high (B:=54) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_37_11 : atom 8 41 11 37=true := by
  apply high (B:=54) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_38_11 : atom 8 41 11 38=true := by
  apply high (B:=53) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_39_11 : atom 8 41 11 39=true := by
  apply high (B:=53) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_40_11 : atom 8 41 11 40=true := by
  apply high (B:=52) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_41_11 : atom 8 41 11 41=true := by
  apply high (B:=52) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_42_11 : atom 8 41 11 42=true := by
  apply high (B:=52) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_43_11 : atom 8 41 11 43=true := by
  apply high (B:=51) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_44_11 : atom 8 41 11 44=true := by
  apply high (B:=51) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_45_11 : atom 8 41 11 45=true := by
  apply high (B:=51) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_46_11 : atom 8 41 11 46=true := by
  apply high (B:=50) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_47_11 : atom 8 41 11 47=true := by
  apply high (B:=50) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_48_11 : atom 8 41 11 48=true := by
  apply high (B:=50) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e41_49_11 : atom 8 41 11 49=true := by
  apply high (B:=49) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem row41_11 : every 1 49 (atom 8 41 11)=true := (joinEvery (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 8 41 11) e41_1_11) (joinEvery (single (f:=atom 8 41 11) e41_2_11) (single (f:=atom 8 41 11) e41_3_11))) (joinEvery (single (f:=atom 8 41 11) e41_4_11) (joinEvery (single (f:=atom 8 41 11) e41_5_11) (single (f:=atom 8 41 11) e41_6_11)))) (joinEvery (joinEvery (single (f:=atom 8 41 11) e41_7_11) (joinEvery (single (f:=atom 8 41 11) e41_8_11) (single (f:=atom 8 41 11) e41_9_11))) (joinEvery (single (f:=atom 8 41 11) e41_10_11) (joinEvery (single (f:=atom 8 41 11) e41_11_11) (single (f:=atom 8 41 11) e41_12_11))))) (joinEvery (joinEvery (joinEvery (single (f:=atom 8 41 11) e41_13_11) (joinEvery (single (f:=atom 8 41 11) e41_14_11) (single (f:=atom 8 41 11) e41_15_11))) (joinEvery (single (f:=atom 8 41 11) e41_16_11) (joinEvery (single (f:=atom 8 41 11) e41_17_11) (single (f:=atom 8 41 11) e41_18_11)))) (joinEvery (joinEvery (single (f:=atom 8 41 11) e41_19_11) (joinEvery (single (f:=atom 8 41 11) e41_20_11) (single (f:=atom 8 41 11) e41_21_11))) (joinEvery (single (f:=atom 8 41 11) e41_22_11) (joinEvery (single (f:=atom 8 41 11) e41_23_11) (single (f:=atom 8 41 11) e41_24_11)))))) (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 8 41 11) e41_25_11) (joinEvery (single (f:=atom 8 41 11) e41_26_11) (single (f:=atom 8 41 11) e41_27_11))) (joinEvery (single (f:=atom 8 41 11) e41_28_11) (joinEvery (single (f:=atom 8 41 11) e41_29_11) (single (f:=atom 8 41 11) e41_30_11)))) (joinEvery (joinEvery (single (f:=atom 8 41 11) e41_31_11) (joinEvery (single (f:=atom 8 41 11) e41_32_11) (single (f:=atom 8 41 11) e41_33_11))) (joinEvery (single (f:=atom 8 41 11) e41_34_11) (joinEvery (single (f:=atom 8 41 11) e41_35_11) (single (f:=atom 8 41 11) e41_36_11))))) (joinEvery (joinEvery (joinEvery (single (f:=atom 8 41 11) e41_37_11) (joinEvery (single (f:=atom 8 41 11) e41_38_11) (single (f:=atom 8 41 11) e41_39_11))) (joinEvery (single (f:=atom 8 41 11) e41_40_11) (joinEvery (single (f:=atom 8 41 11) e41_41_11) (single (f:=atom 8 41 11) e41_42_11)))) (joinEvery (joinEvery (single (f:=atom 8 41 11) e41_43_11) (joinEvery (single (f:=atom 8 41 11) e41_44_11) (single (f:=atom 8 41 11) e41_45_11))) (joinEvery (joinEvery (single (f:=atom 8 41 11) e41_46_11) (single (f:=atom 8 41 11) e41_47_11)) (joinEvery (single (f:=atom 8 41 11) e41_48_11) (single (f:=atom 8 41 11) e41_49_11)))))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 41<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*41^b*r^c)≠(σ 1 (256*11^a*41^b*r^c):ℤ) :=
  close (k:=8) (l:=50) (u:=50) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_41 row41_11
end OMA.TwoFiftySixMoving11P41

end

section

/- A positive integral leading denominator bounds the candidate last prime
uniformly without computing the entire large prime power. -/
namespace OMA.RankThreeFourSmallFar245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.RankThreeFourSmallAffine245212
open OMA.RankThreeFourSmallDegree245212 OMA.CofactorEulerPair245212
open scoped ArithmeticFunction.sigma

def leading (A S H p d b : ℕ) := du A H p d*((b:ℤ)+1)+dc A S p d

def top (A S p d BB : ℕ) :=
  2*((nu A p d).natAbs*(BB+1)+(nc A S p d).natAbs+(nr A S p d).natAbs)+2


end OMA.RankThreeFourSmallFar245212

end

section

/- Once the middle prime power dominates explicit remainder terms, the
integer part of a small affine fraction leaves at most two last primes. -/
namespace OMA.AffinePrimePair245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.RankThreeFourSmallAffine245212
open OMA.RankThreeFourSmallFar245212
open scoped ArithmeticFunction.sigma

def numerator (A S p d b : ℕ) : ℤ := nu A p d*((b:ℤ)+1)+nc A S p d

theorem digits {h p q b d : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (dp : 0<d)
    (eqn : OeisA245212.a (h*p^b*q^d)=(σ 1 (h*p^b*q^d):ℤ)) :
    let A:=W h;let S:=σ 1 h;let H:=2*(h*σ 0 h)
    let d0:=leading A S H p d b;let n0:=numerator A S p d b
    let P:ℤ:=(p:ℤ)^b
    let de:=d0*P+dr A S p d;let num:=n0*P+nr A S p d
    0<de ∧ ((q:ℤ)-1)*de<num ∧ num≤q*de := by
  let A:ℤ:=W h
  let S:ℤ:=σ 1 h
  let H:ℤ:=2*(h*σ 0 h:ℕ)
  let P:ℤ:=(p:ℤ)^b
  let v:ℤ:=(p:ℤ)-1
  let D:=du A H p d*(b+1)+dc A S p d
  let N:=nu A p d*(b+1)+nc A S p d
  let D1:=dr A S p d
  let N1:=nr A S p d
  let V:=W (h*p^b)
  let Y:=σ 1 (h*p^b)
  let T:=(h*p^b)*σ 0 (h*p^b)
  let delta:=OMA.LastDigit245212.denom V Y T d
  have pp:=hp.pos
  have pos : 0<h*p^b := by positivity
  have cop:=(cq.mul_left (((coprime_primes hp hq).mpr pq.ne).pow_left b))
  obtain ⟨dpos,dlo,dhi,_⟩:=OMA.LastDigit245212.balance_digits pos hq cop dp eqn
  change 0<delta at dpos
  change delta*(q-1)<V*d+Y at dlo
  have subtract : delta+(V*(d+1)+Y)=2*T*(d+1) := Nat.sub_add_cancel
    (Nat.sub_pos_iff_lt.mp dpos).le
  have w : (V:ℤ)=A*W (p^b) := by
    simp only [V,A,w_mult.map_mul_of_coprime (cp.pow_right b),Nat.cast_mul]
  have s : (Y:ℤ)=S*σ 1 (p^b) := by
    simp only [Y,S,isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right b),Nat.cast_mul]
  have t : (2:ℤ)*T=H*(b+1)*P := by
    dsimp [T,H,P]
    rw [isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right b),sigma_zero_apply_prime_pow hp]
    push_cast;ring
  have loc:=OMA.ComplementaryLocal245212.moments hp b
  have sub : (delta:ℤ)+((V:ℤ)*(d+1)+Y)=2*T*(d+1) := by exact_mod_cast subtract
  have de : v^2*(delta:ℤ)=D*P+D1 := by
    rw [w,s,t] at sub
    dsimp [D,P,D1,v,du,dc,dr] at *
    linear_combination ((p:ℤ)-1)^2*sub - A*((d:ℤ)+1)*loc.2 - S*((p:ℤ)-1)*loc.1
  have ne : v^2*((V:ℤ)*d+Y)=N*P+N1 := by
    rw [w,s]
    dsimp [N,P,N1,v,nu,nc,nr]
    linear_combination A*(d:ℤ)*loc.2 + S*((p:ℤ)-1)*loc.1
  have qpos:=hq.pos
  have lower : (delta:ℤ)*((q:ℤ)-1)<V*d+Y := by
    zify [Nat.sub_le_sub_left qpos 0] at dlo
    simpa only [Nat.cast_sub (by omega : 1≤q),Nat.cast_one] using dlo
  have vpos : 0<v := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have upper : (V:ℤ)*d+Y≤delta*q:=by exact_mod_cast dhi
  change 0<D*P+D1 ∧ ((q:ℤ)-1)*(D*P+D1)<N*P+N1 ∧ N*P+N1≤(q:ℤ)*(D*P+D1)
  rw [←de,←ne]
  exact ⟨mul_pos (sq_pos_of_pos vpos) (by exact_mod_cast dpos),
    by linarith only [mul_lt_mul_of_pos_left lower (sq_pos_of_pos vpos),
      mul_assoc ((q:ℤ)-1) (v^2) (delta:ℤ),mul_left_comm ((q:ℤ)-1) (v^2) (delta:ℤ)],
    by nlinarith only [mul_le_mul_of_nonneg_left upper (sq_nonneg v)]⟩


end OMA.AffinePrimePair245212

end

section

/- The two digit expressions are affine in the last exponent for fixed
middle exponent. The four endpoint signs at d=l,u and 1/p^b=0,1/Z
give rigorous prime bounds without evaluating p^b. -/
namespace OMA.RankThreeTensorWindow245212
open OMA.Smooth245212 OMA.RankThreeFourSmallAffine245212
open OMA.RankThreeFourSmallFar245212 OMA.AffinePrimePair245212
open scoped ArithmeticFunction.sigma

def head (A S H p b : ℕ) (x y : ℤ) (d : ℕ) :=
  x*leading A S H p d b + y*numerator A S p d b

def tail (A S p : ℕ) (x y : ℤ) (d : ℕ) :=
  x*dr A S p d+y*nr A S p d

def signs (A S H p b l u Z : ℕ) (x y target : ℤ) :=
  let a:=head A S H p b x y l
  let c:=head A S H p b x y u
  decide (0≤a ∧ 0≤c ∧ target≤a*Z+tail A S p x y l ∧ target≤c*Z+tail A S p x y u)

private theorem endpoints {a c h : ℤ} {l u d : ℕ} (ld : l≤d) (du : d≤u)
    (left : h≤a*l+c) (right : h≤a*u+c) : h≤a*d+c := by
  by_cases pos : 0≤a
  · exact left.trans (add_le_add_left (mul_le_mul_of_nonneg_left (show (l:ℤ)≤d by exact_mod_cast ld) pos) c)
  · exact right.trans (add_le_add_left (mul_le_mul_of_nonpos_left (show (d:ℤ)≤u by exact_mod_cast du) (le_of_not_ge pos)) c)

private theorem head_affine (A S H p b : ℕ) (x y : ℤ) (d : ℕ) :
    head A S H p b x y d=(head A S H p b x y 1-head A S H p b x y 0)*d+head A S H p b x y 0 := by
  unfold head leading numerator du dc nu nc
  push_cast
  ring

private theorem tail_affine (A S p : ℕ) (x y : ℤ) (d : ℕ) :
    tail A S p x y d=(tail A S p x y 1-tail A S p x y 0)*d+tail A S p x y 0 := by
  unfold tail dr nr
  push_cast
  ring

theorem certify {A S H p b l u Z d : ℕ} {x y target : ℤ}
    (ld : l≤d) (du : d≤u) (zle : Z≤p^b) (ok : signs A S H p b l u Z x y target=true) :
    target≤x*(leading A S H p d b*(p:ℤ)^b+dr A S p d)+
      y*(numerator A S p d b*(p:ℤ)^b+nr A S p d) := by
  obtain ⟨lo,hi,lz,uz⟩:=of_decide_eq_true ok
  let a:=head A S H p b x y 1-head A S H p b x y 0
  let c:=head A S H p b x y 0
  let e:=tail A S p x y 1-tail A S p x y 0
  let f:=tail A S p x y 0
  have lead (i : ℕ) : head A S H p b x y i=a*i+c := head_affine .. 
  have rest (i : ℕ) : tail A S p x y i=e*i+f := tail_affine ..
  have atZ (i : ℕ) : head A S H p b x y i*Z+tail A S p x y i=(a*Z+e)*i+(c*Z+f) := by rw [lead,rest];ring
  change 0≤head A S H p b x y l at lo
  change 0≤head A S H p b x y u at hi
  change target≤head A S H p b x y l*Z+tail A S p x y l at lz
  change target≤head A S H p b x y u*Z+tail A S p x y u at uz
  rw [lead] at lo hi
  rw [atZ] at lz uz
  have nonneg:=endpoints ld du lo hi
  have value:=endpoints ld du lz uz
  rw [←lead] at nonneg
  rw [←atZ] at value
  have grow:=mul_le_mul_of_nonneg_left (show (Z:ℤ)≤(p:ℤ)^b by exact_mod_cast zle) nonneg
  unfold head tail at value
  unfold head at grow
  nlinarith only [value,grow]

theorem prime_window {h p q b d l u Z L U : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (dp : 0<d)
    (ld : l≤d) (du : d≤u) (zle : Z≤p^b)
    (left : signs (W h) (σ 1 h) (2*(h*σ 0 h)) p b l u Z (1-(L:ℤ)) 1 1=true)
    (right : signs (W h) (σ 1 h) (2*(h*σ 0 h)) p b l u Z U (-1) 0=true)
    (eqn : OeisA245212.a (h*p^b*q^d)=(σ 1 (h*p^b*q^d):ℤ)) : L≤q ∧ q≤U := by
  obtain ⟨positive,low,high⟩:=OMA.AffinePrimePair245212.digits hh hp hq cp cq pq dp eqn
  have l:=certify ld du zle left
  have r:=certify ld du zle right
  constructor
  · by_contra! n
    have le : (q:ℤ)≤(L:ℤ)-1 := by omega
    have grow:=mul_le_mul_of_nonneg_right le positive.le
    nlinarith only [l,high,grow]
  · by_contra! n
    have le : (U:ℤ)≤(q:ℤ)-1 := by omega
    have grow:=mul_le_mul_of_nonneg_right le positive.le
    nlinarith only [r,low,grow]

theorem negative {h p q b d l u Z : ℕ} (hh : 0<h) (hp : p.Prime) (hq : q.Prime)
    (cp : h.Coprime p) (cq : h.Coprime q) (pq : p<q) (dp : 0<d)
    (ld : l≤d) (du : d≤u) (zle : Z≤p^b)
    (ok : signs (W h) (σ 1 h) (2*(h*σ 0 h)) p b l u Z (-1) 0 0=true)
    (eqn : OeisA245212.a (h*p^b*q^d)=(σ 1 (h*p^b*q^d):ℤ)) : False := by
  have hit:=(OMA.AffinePrimePair245212.digits hh hp hq cp cq pq dp eqn).1
  have no:=certify ld du zle ok
  linarith only [hit,no]

end OMA.RankThreeTensorWindow245212

end

section

/- Test the terminal prime-power congruence without constructing the
possibly very large preceding prime power. -/
namespace OMA.RankThreeModularResidue245212
open Nat ArithmeticFunction OMA.Smooth245212
open scoped ArithmeticFunction.sigma

def powRem (p e m : ℕ) : ℕ :=
  if h : e=0 then 1%m else
    let a:=powRem p (e/2) m
    a*a*(if e%2=0 then 1 else p)%m
termination_by e
decreasing_by omega

theorem powRem_eq (p e m : ℕ) : powRem p e m=p^e%m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powRem]
    split
    next z => simp [z]
    next nz =>
      rw [ih (e/2) (by omega)]
      dsimp only
      by_cases even : e%2=0
      · rw [if_pos even,mul_one]
        calc
          ((p^(e/2)%m)*(p^(e/2)%m))%m = (p^(e/2)*p^(e/2))%m := by simp [Nat.mul_mod]
          _=p^e%m := by rw [←pow_add,show e/2+e/2=e by omega]
      · rw [if_neg even]
        calc
          ((p^(e/2)%m)*(p^(e/2)%m)*p)%m =
              ((p^(e/2)*p^(e/2))*p)%m := by simp [Nat.mul_mod]
          _=p^e%m := by
            rw [←pow_add,←pow_succ]
            congr 2
            omega

def allowed (A S p b r depth : ℕ) :=
  let m:=r^depth
  let u:=p-1
  let z:=powRem p b m
  decide ((A*(p*((b+1)*u-1)*z+1)+(r-1)*S*u)%m = ((r-1)*S*u*p*z)%m)

theorem necessary {h p r b d t : ℕ} (hh : 0<h) (pp : p.Prime) (rp : r.Prime)
    (cp : h.Coprime p) (cr : h.Coprime r) (ne : p≠r) (td : t≤d)
    (eqn : OeisA245212.a (h*p^b*r^d)=(σ 1 (h*p^b*r^d):ℤ)) :
    allowed (W h) (σ 1 h) p b r t=true := by
  let m:=r^t
  let u:=p-1
  have up : 0<u := Nat.sub_pos_of_lt pp.one_lt
  have bp : 1≤(b+1)*u := Nat.mul_pos (by omega) up
  have pos:=pp.pos
  have div:=OMA.PrimePowerDiv245212.power_divides (by positivity : 0<h*p^b) rp
    (cr.mul_left (((coprime_primes pp rp).mpr ne).pow_left b)) d eqn
  have pre:=dvd_trans (pow_dvd_pow (r:ℤ) td) div
  rw [w_mult.map_mul_of_coprime (cp.pow_right b),isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right b)] at pre
  have loc:=OMA.ComplementaryLocal245212.moments pp b
  have ui : (u:ℤ)=(p:ℤ)-1 := by simp [u,Nat.cast_sub pp.pos]
  have algebra :
      (W h:ℤ)*(p*((b+1)*u-1:ℕ)*((p:ℤ)^b)+1)+(r-1:ℕ)*(σ 1 h:ℤ)*u-
        (r-1:ℕ)*(σ 1 h:ℤ)*u*p*((p:ℤ)^b) =
      ((p:ℤ)-1)^2*((W h:ℤ)*W (p^b)-((r:ℤ)-1)*(σ 1 h:ℤ)*σ 1 (p^b)) := by
    push_cast [Nat.cast_sub bp,Nat.cast_sub rp.pos,ui]
    linear_combination -(W h:ℤ)*loc.2 + ((r:ℤ)-1)*(σ 1 h:ℤ)*((p:ℤ)-1)*loc.1
  have van : (m:ℤ) ∣ (W h:ℤ)*(p*((b+1)*u-1:ℕ)*((p:ℤ)^b)+1)+(r-1:ℕ)*(σ 1 h:ℤ)*u-
        (r-1:ℕ)*(σ 1 h:ℤ)*u*p*((p:ℤ)^b) := by
    rw [algebra]
    push_cast at pre
    dsimp [m]
    simpa only [Nat.cast_pow,mul_assoc] using dvd_mul_of_dvd_right pre (((p:ℤ)-1)^2)
  unfold allowed
  rw [decide_eq_true_eq,powRem_eq]
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  push_cast
  rw [ZMod.natCast_mod,Nat.cast_pow]
  have zero:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr van
  push_cast at zero
  exact sub_eq_zero.mp zero

end OMA.RankThreeModularResidue245212

end

section

/- Both prime-power divisibilities put the two powers on comparable
logarithmic scales. Work at selectable binary precision with integer logs
of short powers, so a large unknown prime power need not be constructed. -/
namespace OMA.RankThreeTensorSize245212
open Nat ArithmeticFunction OMA.Smooth245212
open scoped ArithmeticFunction.sigma

private theorem cofactor {m r e : ℕ} (mp : 0 < m) (rp : r.Prime) (odd : 3≤r) (cop : m.Coprime r)
    (sol : OeisA245212.a (m*r^e)=(σ 1 (m*r^e):ℤ)) : r^e ≤ W m+(r-1)*σ 1 m := by
  have dv:=OMA.PrimePowerDiv245212.cofactor_bound mp rp (by omega) cop e sol
  have mag:=Int.natAbs_sub_le (W m:ℤ) (((r:ℤ)-1)*(σ 1 m:ℤ))
  have rr : (r:ℤ)-1=((r-1:ℕ):ℤ) := by simp [Nat.cast_sub rp.pos]
  rw [rr] at mag dv
  rw [Int.natAbs_mul] at mag
  simpa only [Int.natAbs_natCast] using dv.trans mag

theorem scales {h p r b d : ℕ} (hp : 0<h) (pp : p.Prime) (rp : r.Prime) (odd : 3≤p)
    (pr : p<r) (cp : h.Coprime p) (cr : h.Coprime r) (dp : 0<d)
    (sol : OeisA245212.a (h*p^b*r^d)=(σ 1 (h*p^b*r^d):ℤ)) :
    p^b≤(2*W h*(d+1)+2*(p-1)*σ 1 h)*r^d ∧
    r^(d-1)≤(2*W h*(b+1)+2*σ 1 h)*p^b := by
  have nzp:=pp.pos
  have nzr:=rp.pos
  have small (s e : ℕ) (sp : s.Prime) (og : 3 ≤ s) :
      σ 1 (s^e)≤2*s^e ∧ W (s^e)≤2*(e+1)*s^e := by
    have z:=OMA.ComplementaryLocal245212.bounds sp og e
    constructor <;> nlinarith only [z.1,z.2.1,Nat.zero_le (s^e),Nat.zero_le ((e+1)*s^e)]
  have cmp:=cofactor (e:=b) (by positivity : 0<h*r^d) pp odd
    (cp.mul_left (((coprime_primes rp pp).mpr pr.ne.symm).pow_left d))
    (by simpa only [mul_right_comm h (r^d) (p^b)] using sol)
  have rev:=cofactor (by positivity : 0<h*p^b) rp (by omega)
    (cr.mul_left (((coprime_primes pp rp).mpr pr.ne).pow_left b)) sol
  rw [w_mult.map_mul_of_coprime (cr.pow_right d),isMultiplicative_sigma.map_mul_of_coprime (cr.pow_right d)] at cmp
  rw [w_mult.map_mul_of_coprime (cp.pow_right b),isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right b)] at rev
  obtain ⟨sr,wr⟩:=small r d rp (by omega)
  obtain ⟨sp,wp⟩:=small p b pp odd
  constructor
  · calc
      _ ≤ W h*W (r^d)+(p-1)*(σ 1 h*σ 1 (r^d)) := cmp
      _ ≤ W h*(2*(d+1)*r^d)+(p-1)*(σ 1 h*(2*r^d)) := by gcongr
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_right (c:=r)
    · calc
        r^(d-1)*r=r^d := by rw [←pow_succ,Nat.sub_add_cancel dp]
        _ ≤ W h*W (p^b)+(r-1)*(σ 1 h*σ 1 (p^b)) := rev
        _ ≤ W h*(2*(b+1)*p^b)*r+r*(σ 1 h*(2*p^b)) := by
          apply Nat.add_le_add
          · exact (Nat.mul_le_mul_left _ wp).trans (Nat.le_mul_of_pos_right _ nzr)
          · gcongr
            omega
        _ = _ := by ring
    · exact nzr

theorem binary {p b C r d t : ℕ} (tp : 0<t) (pp : 0<p) (rp : 0<r)
    (scale : p^b≤C*r^d) :
    b*Nat.log 2 (p^t)<t*(Nat.log 2 C+1)+d*(Nat.log 2 (r^t)+1) := by
  have lower:=Nat.pow_log_le_self 2 (pow_ne_zero t pp.ne')
  have cc:=Nat.lt_pow_succ_log_self (by decide : 1<2) C
  have rr:=Nat.lt_pow_succ_log_self (by decide : 1<2) (r^t)
  have top : 2^(b*Nat.log 2 (p^t))<2^(t*(Nat.log 2 C+1)+d*(Nat.log 2 (r^t)+1)) := by
    calc
      _=(2^Nat.log 2 (p^t))^b := by rw [mul_comm b,pow_mul]
      _ ≤ (p^t)^b := Nat.pow_le_pow_left lower _
      _ = (p^b)^t := by rw [← pow_mul,←pow_mul,mul_comm t]
      _ ≤ (C*r^d)^t := Nat.pow_le_pow_left scale _
      _ = C^t*(r^t)^d := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm d]
      _ < (2^(Nat.log 2 C+1))^t*(2^(Nat.log 2 (r^t)+1))^d :=
        (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left cc tp.ne') (pow_pos (pow_pos rp _) _)).trans_le
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rr.le _))
      _ = _ := by rw [←pow_mul,←pow_mul,←pow_add];congr 1; ring
  exact Nat.lt_of_not_ge fun le=>top.not_ge (Nat.pow_le_pow_right (by decide : 0<2) le)

end OMA.RankThreeTensorSize245212

end

section

/- A terminating short-window verifier for an unbounded last prime.
A rejection is justified by a corner bound, one of the two cofactor
size bounds, or modular exponentiation of a prefix of the last power. -/
namespace OMA.RankThreeTensorCheck245212
open Nat ArithmeticFunction OMA.Smooth245212
open OMA.RankThreeFourSmallAffine245212 (nr dr)
open OMA.RankThreeFourSmallFar245212 (leading)
open OMA.AffinePrimePair245212 (numerator)
open OMA.RankThreeTensorWindow245212 (signs)
open OMA.CofactorEulerPair245212 (every)
open scoped ArithmeticFunction.sigma
open OMA.CofactorEulerPair245212 (checked)

structure Row where
  A : ℕ
  S : ℕ
  H : ℕ
  p : ℕ
  b : ℕ
  R : ℕ
  Z : ℕ
  precision : ℕ

def Row.sign (v : Row) (l u : ℕ) (x y goal : ℤ) := signs v.A v.S v.H v.p v.b l u v.Z x y goal

def Row.corner (v : Row) (d : ℕ) : (ℤ×ℤ)×(ℤ×ℤ) :=
  let n:=numerator v.A v.S v.p d v.b
  let z:=leading v.A v.S v.H v.p d v.b
  ((n,z),(n*v.Z+nr v.A v.S v.p d,z*v.Z+dr v.A v.S v.p d))

def ceil (z : ℤ×ℤ) := (-((-z.1)/z.2)).toNat

def Row.rangeVeto (v : Row) (l u L U : ℕ) :=
  let P:=v.precision
  decide (U<L) ||
  decide (P*(Nat.log 2 (2*v.A*(u+1)+2*(v.p-1)*v.S)+1)+(Nat.log 2 (U^P)+1)*u ≤ v.b*Nat.log 2 (v.p^P)) ||
  decide (P*(Nat.log 2 (2*v.A*(v.b+1)+2*v.S)+1)+(Nat.log 2 (v.p^P)+1)*v.b ≤ (l-1)*Nat.log 2 (L^P)) ||
  (decide (U-L≤23 ∨ (u=l ∧ U-L≤256)) && every L U (fun q=>
    decide (20≤v.R ∧ ¬q.Coprime 9699690) || !(OMA.RankThreeModularResidue245212.allowed v.A v.S v.p v.b q (min 3 l))))

def Row.clear (v : Row) (l u : ℕ) : Bool :=
  if v.sign l u (-1) 0 0 then true else
  let x:=v.corner l
  let y:=v.corner u
  if min (min x.1.2 x.2.2) (min y.1.2 y.2.2) ≤ 0 then false else
  let L:=min (min (ceil x.1) (ceil x.2)) (min (ceil y.1) (ceil y.2))
  let U:=max (max (ceil x.1) (ceil x.2)) (max (ceil y.1) (ceil y.2))
  v.sign l u (1-(L:ℤ)) 1 1 && v.sign l u U (-1) 0 && v.rangeVeto l u (max L v.R) U

def Row.walk (v : Row) : ℕ → ℕ → ℕ → Bool
  | 0,l,u => v.clear l u
  | t+1,l,u => v.clear l u || (decide (l<u) &&
      (v.walk t l ((l+u)/2) && v.walk t ((l+u)/2+1) u))

structure Valid (v : Row) (q d : ℕ) : Prop where
  prime : q.Prime
  base : 0<v.p
  dp : 0<d
  rq : v.R≤q
  prec : 0<v.precision
  sizes : v.p^v.b≤(2*v.A*(d+1)+2*(v.p-1)*v.S)*q^d ∧
    q^(d-1)≤(2*v.A*(v.b+1)+2*v.S)*v.p^v.b
  allow : ∀t, t≤d → OMA.RankThreeModularResidue245212.allowed v.A v.S v.p v.b q t=true
  positive : ∀l u, l≤d → d≤u → v.sign l u (-1) 0 0≠true
  between : ∀l u L U : ℕ, l≤d → d≤u → v.sign l u (1-(L:ℤ)) 1 1=true →
    v.sign l u U (-1) 0=true → L≤q ∧ q≤U

theorem valid {h p q b d R Z t : ℕ} (hp : 0<h) (pp : p.Prime) (qp : q.Prime) (odd : 3≤p)
    (pq : p<q) (cp : h.Coprime p) (cq : h.Coprime q) (dp : 0<d) (rq : R≤q)
    (zle : Z≤p^b) (precision : 0<t)
    (sol : OeisA245212.a (h*p^b*q^d)=(σ 1 (h*p^b*q^d):ℤ)) :
    Valid ⟨W h,σ 1 h,2*(h*σ 0 h),p,b,R,Z,t⟩ q d := by
  refine ⟨qp,pp.pos,dp,rq,precision,OMA.RankThreeTensorSize245212.scales hp pp qp odd pq cp cq dp sol,?_,?_,?_⟩
  · exact fun _ td=>OMA.RankThreeModularResidue245212.necessary hp pp qp cp cq pq.ne td sol
  · exact fun _ _ ld du yes=>OMA.RankThreeTensorWindow245212.negative hp pp qp cp cq pq dp ld du zle yes sol
  · exact fun _ _ _ _ ld du left right=>OMA.RankThreeTensorWindow245212.prime_window hp pp qp cp cq pq dp ld du zle left right sol

private theorem wheel {q : ℕ} (pr : q.Prime) (large : 20≤q) : q.Coprime 9699690 := by
  apply pr.coprime_iff_not_dvd.mpr
  intro divides
  have allowed : ∀ i∈(9699690:ℕ).primeFactors,i≤19 := by decide +kernel
  have bound:=allowed q (pr.mem_primeFactors divides (by decide))
  omega

theorem rangeVeto_false {v : Row} {q d l u L U : ℕ} (ok : Valid v q d)
    (ld : l≤d) (du : d≤u) (lq : L≤q) (qu : q≤U) : v.rangeVeto l u L U=false := by
  have f : v.p^v.b ≤ (2*v.A*(u+1)+2*(v.p-1)*v.S)*U^u := by
    apply ok.sizes.1.trans
    gcongr
    exact ok.prime.pos.trans_le qu
  have rev : L^(l-1)≤(2*v.A*(v.b+1)+2*v.S)*v.p^v.b := by
    apply le_trans _ ok.sizes.2
    apply (Nat.pow_le_pow_left lq _).trans
    exact Nat.pow_le_pow_right ok.prime.pos (by omega)
  have fb:=OMA.RankThreeTensorSize245212.binary ok.prec ok.base (ok.prime.pos.trans_le qu) f
  have rb : (l-1)*Nat.log 2 (L^v.precision) <
      v.precision*(Nat.log 2 (2*v.A*(v.b+1)+2*v.S)+1)+v.b*(Nat.log 2 (v.p^v.precision)+1) := by
    by_cases pp : 0<L
    · exact OMA.RankThreeTensorSize245212.binary ok.prec pp ok.base rev
    · have :=ok.prec
      have pos : 0<v.precision*(Nat.log 2 (2*v.A*(v.b+1)+2*v.S)+1) := Nat.mul_pos ok.prec (by omega)
      simp only [show L=0 by omega,zero_pow ok.prec.ne',show Nat.log 2 0=0 by decide,mul_zero]
      omega
  have no : ¬every L U (fun r=>decide (20≤v.R ∧ ¬r.Coprime 9699690) ||
      !(OMA.RankThreeModularResidue245212.allowed v.A v.S v.p v.b r (min 3 l)))=true := by
    intro all
    have one:=OMA.CofactorEulerPair245212.checked all lq qu
    have needed:=ok.allow (min 3 l) ((min_le_right ..).trans ld)
    rw [needed] at one
    have no : ¬(20≤v.R ∧ ¬q.Coprime 9699690) := fun h=>h.2 (wheel ok.prime (h.1.trans ok.rq))
    simp [no] at one
  have lu:=lq.trans qu
  simp only [Row.rangeVeto,decide_eq_false (Nat.not_lt.mpr lu),Bool.false_or,
    show ¬v.precision*(Nat.log 2 (2*v.A*(u+1)+2*(v.p-1)*v.S)+1)+(Nat.log 2 (U^v.precision)+1)*u ≤ v.b*Nat.log 2 (v.p^v.precision) by
      simpa only [mul_comm u] using fb.not_ge,
    show ¬v.precision*(Nat.log 2 (2*v.A*(v.b+1)+2*v.S)+1)+(Nat.log 2 (v.p^v.precision)+1)*v.b ≤ (l-1)*Nat.log 2 (L^v.precision) by
      simpa only [mul_comm v.b] using rb.not_ge,
    decide_false,Bool.not_eq_true] at *
  simp_all

theorem clear_false {v : Row} {q d l u : ℕ} (ok : Valid v q d)
    (ld : l≤d) (du : d≤u) : v.clear l u=false := by
  unfold Row.clear
  rw [if_neg (ok.positive l u ld du)]
  dsimp only
  split
  · rfl
  · rw [Bool.eq_false_iff]
    intro hit
    simp only [Bool.and_eq_true] at hit
    obtain ⟨⟨lo,hi⟩,last⟩:=hit
    obtain ⟨lq,qu⟩:=ok.between l u _ _ ld du lo hi
    rw [rangeVeto_false ok ld du (max_le lq ok.rq) qu] at last
    contradiction

theorem walk_false {v : Row} {q d : ℕ} (ok : Valid v q d)
    (fuel l u : ℕ) (ld : l≤d) (du : d≤u) : v.walk fuel l u=false := by
  induction fuel generalizing l u with
  | zero=>exact clear_false ok ld du
  | succ t ih=>
    rw [Row.walk,clear_false ok ld du,Bool.false_or]
    by_cases left : d≤(l+u)/2
    · rw [ih _ _ ld left,Bool.false_and,Bool.and_false]
    · rw [ih _ _ (by omega : (l+u)/2+1≤d) du,Bool.and_false,Bool.and_false]

end OMA.RankThreeTensorCheck245212

end

section

/- Intersect the exponent interval directly with both cofactor bounds.
An interval step can discard thousands of degrees without binary search. -/
namespace OMA.RankThreeTensorJump245212
open Nat OMA.RankThreeTensorCheck245212

def loTerm (v : Row) (u : ℕ) := v.precision*(Nat.log 2 (2*v.A*(u+1)+2*(v.p-1)*v.S)+1)
def hiTerm (v : Row) := v.precision*(Nat.log 2 (2*v.A*(v.b+1)+2*v.S)+1)+v.b*(Nat.log 2 (v.p^v.precision)+1)
def leftD (v : Row) (u U : ℕ) :=
  (v.b*Nat.log 2 (v.p^v.precision)-loTerm v u)/(Nat.log 2 (U^v.precision)+1)+1
def rightD (v : Row) (u L : ℕ) :=
  let e:=Nat.log 2 (L^v.precision)
  if e=0 then u else (hiTerm v-1)/e+1

theorem cuts {v : Row} {q d u L U : ℕ} (ok : Valid v q d) (du : d≤u) (lq : L≤q) (qu : q≤U) :
    leftD v u U≤d ∧ d≤rightD v u L := by
  have fp : v.p^v.b≤(2*v.A*(u+1)+2*(v.p-1)*v.S)*U^d := by
    apply ok.sizes.1.trans
    gcongr
  have raw:=OMA.RankThreeTensorSize245212.binary ok.prec ok.base (ok.prime.pos.trans_le qu) fp
  have forward : v.b*Nat.log 2 (v.p^v.precision)<loTerm v u+d*(Nat.log 2 (U^v.precision)+1) := raw
  have denom : 0<Nat.log 2 (U^v.precision)+1 := by omega
  have dp : 0<d*(Nat.log 2 (U^v.precision)+1) := Nat.mul_pos ok.dp denom
  constructor
  · unfold leftD
    apply (Nat.div_lt_iff_lt_mul denom).mpr
    omega
  · unfold rightD
    dsimp only
    split
    · exact du
    next nz =>
      have lp : 0<L := by
        by_contra! none
        simp [show L=0 by omega,zero_pow ok.prec.ne',show Nat.log 2 0=0 by decide] at nz
      have pre : L^(d-1)≤(2*v.A*(v.b+1)+2*v.S)*v.p^v.b :=
        (Nat.pow_le_pow_left lq _).trans ok.sizes.2
      have raw:=OMA.RankThreeTensorSize245212.binary ok.prec lp ok.base pre
      have rev : (d-1)*Nat.log 2 (L^v.precision)<hiTerm v := raw
      have reach : d-1≤(hiTerm v-1)/Nat.log 2 (L^v.precision) :=
        (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero nz)).mpr (by omega)
      omega

inductive Action where
  | rejected
  | shrink (a b : ℕ)
  | bisect

def plan (v : Row) (l u : ℕ) : Action :=
  if v.sign l u (-1) 0 0 then .rejected else
  let x:=v.corner l
  let y:=v.corner u
  if min (min x.1.2 x.2.2) (min y.1.2 y.2.2) ≤ 0 then .bisect else
  let L:=min (min (ceil x.1) (ceil x.2)) (min (ceil y.1) (ceil y.2))
  let U:=max (max (ceil x.1) (ceil x.2)) (max (ceil y.1) (ceil y.2))
  if v.sign l u (1-(L:ℤ)) 1 1 && v.sign l u U (-1) 0 then
    let lo:=max L v.R
    let a:=max l (leftD v u U)
    let b:=min u (rightD v u lo)
    if b<a then .rejected else if b-a<(u-l)/2 then .shrink a b else
      if v.rangeVeto l u lo U then .rejected else .bisect
  else .bisect

def Action.legal (d : ℕ) : Action → Prop
  | .rejected=>False
  | .shrink a b=>a≤d ∧ d≤b
  | .bisect=>True

theorem plan_sound {v : Row} {q d l u : ℕ} (ok : Valid v q d) (ld : l≤d) (du : d≤u) :
    Action.legal d (plan v l u) := by
  unfold plan
  rw [if_neg (ok.positive l u ld du)]
  dsimp only
  split
  · trivial
  · split
    next hit=>
      simp only [Bool.and_eq_true] at hit
      obtain ⟨lq,qu⟩:=ok.between l u _ _ ld du hit.1 hit.2
      have qq:=max_le lq ok.rq
      obtain ⟨lo,hi⟩:=cuts ok du qq qu
      have ma:=max_le ld lo
      have mi:=le_min du hi
      rw [if_neg (Nat.not_lt.mpr (ma.trans mi))]
      split
      · exact ⟨ma,mi⟩
      · rw [rangeVeto_false ok ld du qq qu]
        trivial
    · trivial

def run (v : Row) : ℕ → ℕ → ℕ → Bool
  | 0, l, u => match plan v l u with | .rejected=>true | _=>false
  | t+1, l, u => match plan v l u with
    | .rejected=>true
    | .shrink a b=>run v t a b
    | .bisect=>decide (l<u) && (run v t l ((l+u)/2) && run v t ((l+u)/2+1) u)

theorem run_false {v : Row} {q d : ℕ} (ok : Valid v q d)
    (fuel l u : ℕ) (ld : l≤d) (du : d≤u) : run v fuel l u=false := by
  have legal:=plan_sound ok ld du
  induction fuel generalizing l u with
  | zero=>
    rw [run]
    cases e:plan v l u <;> rw [e] at legal
    all_goals first | rfl | exact False.elim legal
  | succ t ih=>
    rw [run]
    cases e:plan v l u <;> rw [e] at legal
    · contradiction
    · exact ih _ _ legal.1 legal.2 (plan_sound ok legal.1 legal.2)
    · by_cases left : d≤(l+u)/2
      · rw [ih _ _ ld left (plan_sound ok ld left),Bool.false_and,Bool.and_false]
      · have gt : (l+u)/2+1≤d:=by omega
        rw [ih _ _ gt du (plan_sound ok gt du),Bool.and_false,Bool.and_false]

end OMA.RankThreeTensorJump245212

end

section

/- At the largest odd prime, the exponent is bounded almost additively
by the other exponents. This works with moving primes and moving dyadic order. -/
namespace OMA.LargestPrimeExponent245212
open Finset Nat ArithmeticFunction OMA.Smooth245212
open scoped ArithmeticFunction.sigma

private theorem updates {p : ℕ} (pr : p.Prime) (e : ℕ) :
    σ 1 (p^(e+1))=p*σ 1 (p^e)+1 ∧
    W (p^(e+1))=p*W (p^e)+σ 1 (p^(e+1)) := by
  constructor
  · rw [sigma_one_apply_prime_pow pr,sigma_one_apply_prime_pow pr,sum_range_succ']
    simp only [pow_succ',←mul_sum,pow_zero]
  · rw [w_pow pr,w_pow pr,sigma_one_apply_prime_pow pr,
      sum_range_succ' (fun j=>p^j*(j+1)) (e+1),sum_range_succ' (fun j=>p^j) (e+1)]
    simp only [pow_zero,zero_add,mul_one,pow_succ']
    rw [←add_assoc]
    congr 1
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _;ring

theorem local_bounds {p : ℕ} (pr : p.Prime) (e : ℕ) :
    σ 1 (p^e)≤(p+1)^e ∧ W (p^e)≤(p+1)^(e+1) ∧ W (p^e)≤(2*p+1)^e := by
  induction e with
  | zero=>simp [w_mult.map_one]
  | succ e ih=>
    obtain ⟨s,w⟩:=updates pr e
    have pp : 0 < (p+1)^e:=pow_pos (Nat.succ_pos _) _
    have sBound : σ 1 (p^(e+1))≤(p+1)^(e+1) := by
      rw [s,pow_succ];nlinarith only [Nat.mul_le_mul_left p ih.1,pp]
    have s2 : σ 1 (p^(e+1))≤(p+1)*(2*p+1)^e := by
      calc
        _ ≤ (p+1)^(e+1) := sBound
        _ = (p+1)*(p+1)^e := pow_succ' _ _
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    refine ⟨sBound,?_,?_⟩
    · rw [w,pow_succ (p+1) (e+1)]
      nlinarith only [Nat.mul_le_mul_left p ih.2.1,sBound]
    · rw [w,pow_succ (2*p+1) e]
      nlinarith only [Nat.mul_le_mul_left p ih.2.2,s2]

private theorem weighted_pos {h : ℕ} (pos : 0 < h) : 0<W h := by
  rw [w_apply]
  exact sum_pos' (fun _ _=>Nat.zero_le _) ⟨1,Nat.one_mem_divisors.mpr pos.ne',by simp⟩

/-- Strictness at the last coordinate saves one unit in the exponent. -/
private theorem compare {h P c E : ℕ} (pos : 0 < h) (pr : P.Prime) (odd : P≠2)
    (cop : h.Coprime P) (eqn : OeisA245212.a (h*P^c)=(σ 1 (h*P^c):ℤ))
    (wa : W h≤P^(E+1)) (sb : σ 1 h≤P^E) : c≤E := by
  have pb:=OMA.PrimePowerDiv245212.cofactor_bound pos pr odd cop c eqn
  have sp:=sigma_pos 1 h pos.ne'
  have wp:=weighted_pos pos
  have pp:=pr.one_lt
  have prod : (P-1)*σ 1 h<P^(E+1) := by
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ sb).trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos pr.pos _))
  have lt : ((W h:ℤ)-((P:ℤ)-1)*(σ 1 h:ℤ)).natAbs<P^(E+1) := by
    have v : 0<(P-1)*σ 1 h:=Nat.mul_pos (by omega) sp
    have z : ((P-1)*σ 1 h:ℕ)=((P:ℤ)-1)*(σ 1 h:ℤ) := by push_cast [Nat.cast_sub pr.pos];rfl
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs,abs_lt]
    constructor <;> omega
  by_contra! no
  exact (pb.trans_lt lt).not_ge (Nat.pow_le_pow_right pr.pos no)

def extra (p q P : ℕ) := if P<2*p+1 ∧ P<2*q+1 then 1 else 0

theorem triple_of_power {k j p q P a b c : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : P.Prime)
    (op : 3≤p) (pq : p<q) (qr : q<P) (base : 5^k≤P^j)
    (eqn : OeisA245212.a (2^k*p^a*q^b*P^c)=(σ 1 (2^k*p^a*q^b*P^c):ℤ)) :
    c≤j+a+b+extra p q P := by
  have twoP : (2^k).Coprime p:=((coprime_primes prime_two pp).mpr (by omega)).pow_left k
  have twoQ : (2^k).Coprime q:=((coprime_primes prime_two qp).mpr (by omega)).pow_left k
  have twoR : (2^k).Coprime P:=((coprime_primes prime_two rp).mpr (by omega)).pow_left k
  have smallQ:= ((coprime_primes pp qp).mpr pq.ne).pow_left a
  have smallR:= ((coprime_primes pp rp).mpr (pq.trans qr).ne).pow_left a
  have midR:= ((coprime_primes qp rp).mpr qr.ne).pow_left b
  have cube:=local_bounds prime_two k
  have sw : W (2^k)≤P^j:=cube.2.2.trans base
  have ss : σ 1 (2^k)≤P^j:=cube.1.trans ((Nat.pow_le_pow_left (by decide : 2+1≤5) _).trans base)
  have small {z : ℕ} (pz : z.Prime) (lt : z<P) (n : ℕ) :
      σ 1 (z^n)≤P^n ∧ W (z^n)≤P^(n+1) ∧ (2*z+1≤P → W (z^n)≤P^n) := by
    obtain ⟨s,w,u⟩:=local_bounds pz n
    exact ⟨s.trans (Nat.pow_le_pow_left lt _),w.trans (Nat.pow_le_pow_left lt _),
      fun le=>u.trans (Nat.pow_le_pow_left le _)⟩
  obtain ⟨ps,pw,pt⟩:=small pp (pq.trans qr) a
  obtain ⟨qs,qw,qt⟩:=small qp qr b
  apply compare (by have :=pp.pos;have :=qp.pos;positivity) rp (by omega)
    ((twoR.mul_left smallR).mul_left midR) eqn
  · rw [w_mult.map_mul_of_coprime ((twoQ.mul_left smallQ).pow_right b),
      w_mult.map_mul_of_coprime (twoP.pow_right a)]
    by_cases near : P<2*p+1 ∧ P<2*q+1
    · simp only [extra,if_pos near]
      simpa only [pow_add,mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul (Nat.mul_le_mul sw pw) qw
    · simp only [extra,if_neg near,add_zero]
      rcases not_and_or.mp near with far|far
      · simpa only [pow_add,mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul (Nat.mul_le_mul sw (pt (by omega))) qw
      · simpa only [pow_add,mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul (Nat.mul_le_mul sw pw) (qt (by omega))
  · rw [isMultiplicative_sigma.map_mul_of_coprime ((twoQ.mul_left smallQ).pow_right b),
      isMultiplicative_sigma.map_mul_of_coprime (twoP.pow_right a)]
    apply (Nat.mul_le_mul (Nat.mul_le_mul ss ps) qs).trans
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right rp.pos (Nat.le_add_right _ _)

theorem triple {k j t p q P a b c : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : P.Prime)
    (op : 3≤p) (pq : p<q) (qr : q<P) (scale : 5^t≤P) (dyad : k≤t*j)
    (eqn : OeisA245212.a (2^k*p^a*q^b*P^c)=(σ 1 (2^k*p^a*q^b*P^c):ℤ)) :
    c≤j+a+b+extra p q P := by
  apply triple_of_power pp qp rp op pq qr _ eqn
  exact (Nat.pow_le_pow_right (by decide : 0<5) dyad).trans (by
    rw [pow_mul];exact Nat.pow_le_pow_left scale _)

end OMA.LargestPrimeExponent245212

end

section

/- Numerical witnesses of the high Euler side, without any restriction
on the last prime. Each middle exponent gets a bounded panel in the last
exponent; the panels' positivity and modular witnesses imply exclusion. -/
namespace OMA.RankThreeTensorDigit245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.RankThreePowerPrefix245212
open OMA.RankThreeTensorCheck245212 (Row)
open scoped ArithmeticFunction.sigma
open OMA.Large245212 (moments)

def row (k s e p b : ℕ) : Row :=
  ⟨W2 k*OMA.Large245212.wt s e,S2 k*OMA.Large245212.sig s e,
    2*(T2 k*OMA.Large245212.tax s e),p,b,max s p+1,p^(min b 128),64⟩

def verify (k s e p b : ℕ) :=
  OMA.RankThreeTensorJump245212.run (row k s e p b) (Nat.log 2 (k+e+b+1)+1) 1 (k+e+b+1)

theorem reject {k s e p b r d : ℕ} (ss : s.Prime) (pp : p.Prime) (rp : r.Prime)
    (os : 3 ≤ s) (op : 3≤p) (ps : s≠p) (sr : s<r) (pr : p<r) (base : 5≤r)
    (dp : 0<d) (checked : verify k s e p b=true) :
    OeisA245212.a (2^k*s^e*p^b*r^d)≠(σ 1 (2^k*s^e*p^b*r^d):ℤ) := by
  intro sol
  have sp:=ss.pos
  have pos : 0<2^k*s^e := by positivity
  have cop (q) (prime : q.Prime) (oq : 2<q) (sq : s≠q) : (2^k*s^e).Coprime q :=
    (((coprime_primes prime_two prime).mpr (by omega)).pow_left k).mul_left (((coprime_primes ss prime).mpr sq).pow_left e)
  have lt:=Nat.pow_le_pow_left base k
  have bound : d≤k+e+b+1 := by
    by_cases order : s<p
    · have cut:=OMA.LargestPrimeExponent245212.triple_of_power ss pp rp os order pr lt sol
      unfold OMA.LargestPrimeExponent245212.extra at cut
      split at cut <;> omega
    · have cut:=OMA.LargestPrimeExponent245212.triple_of_power (a:=b) (b:=e) (c:=d) pp ss rp op (lt_of_le_of_ne (Nat.le_of_not_gt order) ps.symm) sr lt
          (by simpa only [mul_right_comm (2^k) (p^b) (s^e)] using sol)
      unfold OMA.LargestPrimeExponent245212.extra at cut
      split at cut <;> omega
  have ok:=OMA.RankThreeTensorCheck245212.valid pos pp rp op pr (cop _ pp (by omega) ps)
    (cop _ rp (by omega) sr.ne) dp (max_lt sr pr)
    (Nat.pow_le_pow_right pp.pos (min_le_left b 128)) (by decide : 0<64) sol
  have no:=OMA.RankThreeTensorJump245212.run_false ok (Nat.log 2 (k+e+b+1)+1) 1 (k+e+b+1) dp bound
  obtain ⟨sg,wt⟩:=OMA.Large245212.moments ss e
  obtain ⟨sg2,wt2⟩:=OMA.Large245212.moments Nat.prime_two k
  have cs : (2^k:ℕ).Coprime (s^e) := (((coprime_primes prime_two ss).mpr (by omega)).pow_left k).pow_right e
  have w : W (2^k*s^e)=W2 k*OMA.Large245212.wt s e := by rw [w_mult.map_mul_of_coprime cs,←wt,←wt2];rfl
  have y : σ 1 (2^k*s^e)=S2 k*OMA.Large245212.sig s e := by rw [isMultiplicative_sigma.map_mul_of_coprime cs,←sg,←sg2];rfl
  have t : 2^k*s^e*σ 0 (2^k*s^e)=T2 k*OMA.Large245212.tax s e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cs,sigma_zero_apply_prime_pow Nat.prime_two,sigma_zero_apply_prime_pow ss]
    simp only [T2,OMA.Large245212.tax];ring
  rw [w,y,t] at no
  change verify k s e p b=false at no
  rw [checked] at no
  contradiction

end OMA.RankThreeTensorDigit245212

end

section

/- Use the interval verifier as a direct proof of one exceptional fixed
odd exponent. The rest of the ordered prime prefix can still use the
ordinary bounded arithmetic tables. -/
namespace OMA.RankThreeTensorJoin245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.OddFaces245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
open OMA.Large245212 (moments)
open OMA.CofactorEulerPair245212 (checked)

theorem coefficients (k s e : ℕ) (ss : s.Prime) (odd : 2 < s) :
    W (2^k*s^e)=W2 k*OMA.Large245212.wt s e ∧
    σ 1 (2^k*s^e)=S2 k*OMA.Large245212.sig s e ∧
    2^k*s^e*σ 0 (2^k*s^e)=T2 k*OMA.Large245212.tax s e := by
  obtain ⟨sg,wt⟩:=OMA.Large245212.moments ss e
  obtain ⟨sg2,wt2⟩:=OMA.Large245212.moments Nat.prime_two k
  have cs : (2^k:ℕ).Coprime (s^e) := (((coprime_primes prime_two ss).mpr (by omega)).pow_left k).pow_right e
  refine ⟨?_,?_,?_⟩
  · rw [w_mult.map_mul_of_coprime cs,←wt,←wt2];rfl
  · rw [isMultiplicative_sigma.map_mul_of_coprime cs,←sg,←sg2];rfl
  · rw [isMultiplicative_sigma.map_mul_of_coprime cs,sigma_zero_apply_prime_pow Nat.prime_two,sigma_zero_apply_prime_pow ss]
    simp only [T2,OMA.Large245212.tax];ring

theorem high {k s e p r b d B : ℕ} (ss : s.Prime) (pp : p.Prime) (rp : r.Prime)
    (os : 3 ≤ s) (op : 3≤p) (ne : s≠p) (sr : s<r) (pr : p<r) (base : 5≤r)
    (bp : 0<b) (dp : 0<d)
    (data : let A:=W2 k*OMA.Large245212.wt s e
            let S:=S2 k*OMA.Large245212.sig s e
            let H:=2*(T2 k*OMA.Large245212.tax s e)
            A+S≤H ∧ H*(p-1)<A*p ∧ OMA.RankThreePowerCut245212.cutoff A H p≤B)
    (checked : every 1 B (OMA.RankThreeTensorDigit245212.verify k s e p)=true) :
    OeisA245212.a (2^k*s^e*p^b*r^d)≠(σ 1 (2^k*s^e*p^b*r^d):ℤ) := by
  intro sol
  have sp:=ss.pos
  have pos : 0<2^k*s^e := by positivity
  have cop (q) (prime : q.Prime) (oq : 2<q) (sq : s≠q) : (2^k*s^e).Coprime q :=
    (((coprime_primes prime_two prime).mpr (by omega)).pow_left k).mul_left (((coprime_primes ss prime).mpr sq).pow_left e)
  obtain ⟨wt,sg,tx⟩:=coefficients k s e ss (by omega)
  dsimp only at data
  rw [←wt,←sg,←tx] at data
  have cap:=(OMA.CofactorEulerPair245212.original_cap pos pp rp (cop _ pp (by omega) ne) (cop _ rp (by omega) sr.ne) pr.ne bp data.1 sol).2
  have upper:=OMA.RankThreePowerCut245212.bounded pp rp data.2.1 (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using cap)
  exact OMA.RankThreeTensorDigit245212.reject ss pp rp os op ne sr pr base dp
    (OMA.CofactorEulerPair245212.checked checked bp (upper.trans data.2.2)) sol

theorem close_except {k p q r a b d l u except1 except : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (op : 2<p) (pq : p<q) (qr : q<r) (ap : 0<a) (bp : 0<b) (dp : 0<d)
    (above : 2*(T2 k:ℚ)≤(W2 k:ℚ)*(X p (some l)*X q (some u)))
    (one : every 1 (l-1) (fun e=>decide (e=except1) || atom k p q e)=true)
    (two : every 1 (u-1) (fun e=>decide (e=except) || atom k q p e)=true)
    (first : OeisA245212.a (2^k*p^except1*q^b*r^d)≠(σ 1 (2^k*p^except1*q^b*r^d):ℤ))
    (other : OeisA245212.a (2^k*q^except*p^a*r^d)≠(σ 1 (2^k*q^except*p^a*r^d):ℤ)) :
    OeisA245212.a (2^k*p^a*q^b*r^d)≠(σ 1 (2^k*p^a*q^b*r^d):ℤ) := by
  intro eqn
  by_cases al : a<l
  · by_cases ea : a=except1
    · exact first (ea ▸ eqn)
    · have selected:=OMA.CofactorEulerPair245212.checked one ap (show a≤l-1 by omega)
      exact atom_sound pp qp rp op (by omega) pq.ne (pq.trans qr) qr bp dp (by simpa [ea] using selected) eqn
  by_cases bu : b<u
  · have swap : OeisA245212.a (2^k*q^b*p^a*r^d)=(σ 1 (2^k*q^b*p^a*r^d):ℤ) := by simpa only [mul_right_comm (2^k) (q^b) (p^a)] using eqn
    by_cases eb : b=except
    · exact other (eb ▸ swap)
    · have selected:=OMA.CofactorEulerPair245212.checked two bp (show b≤u-1 by omega)
      exact atom_sound qp pp rp (by omega) op pq.ne.symm qr (pq.trans qr) ap dp (by simpa [eb] using selected) swap
  have rises {s n m : ℕ} (sp : s.Prime) (nm : n ≤ m) : X s (some n)≤X s (some m) :=
    add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_left (y_anti sp.one_lt nm) 1)
      (sub_nonneg.mpr (by exact_mod_cast sp.one_le))) 1
  have inc:=mul_le_mul (rises pp (Nat.le_of_not_gt al)) (rises qp (Nat.le_of_not_gt bu)) (x_nonneg qp.one_lt _) (x_nonneg pp.one_lt _)
  have strict:=(necessary pp qp rp op pq qr ap eqn).2
  have mulinc:=mul_le_mul_of_nonneg_left inc (Nat.cast_nonneg (W2 k) : (0:ℚ)≤W2 k)
  linarith only [mulinc,strict,above]

end OMA.RankThreeTensorJoin245212

end

section

namespace OMA.TensorMirror8
open OMA.RankThreePowerCert245212 (half)
open OMA.RankThreeTensorDigit245212 (verify)
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeMiddle245212 (joinEvery)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
private theorem j1 : every 1 400 (verify 8 43 18 11)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j401 : every 401 800 (verify 8 43 18 11)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j801 : every 801 1200 (verify 8 43 18 11)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j1201 : every 1201 1600 (verify 8 43 18 11)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j1601 : every 1601 1664 (verify 8 43 18 11)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j1665 : every 1665 1728 (verify 8 43 18 11)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j1729 : every 1729 1792 (verify 8 43 18 11)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j1793 : every 1793 1856 (verify 8 43 18 11)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j1857 : every 1857 1920 (verify 8 43 18 11)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j1921 : every 1921 1984 (verify 8 43 18 11)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j1985 : every 1985 1999 (verify 8 43 18 11)=true := by
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem j2000 : every 2000 2014 (verify 8 43 18 11)=true := by
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem j2015 : every 2015 2029 (verify 8 43 18 11)=true := by
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem j2030 : every 2030 2044 (verify 8 43 18 11)=true := by
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem j2045 : every 2045 2059 (verify 8 43 18 11)=true := by
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem j2060 : every 2060 2074 (verify 8 43 18 11)=true := by
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem j2075 : every 2075 2089 (verify 8 43 18 11)=true := by
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
theorem table : every 1 2089 (verify 8 43 18 11)=true := (joinEvery (joinEvery (joinEvery (joinEvery j1 j401) (joinEvery j801 j1201)) (joinEvery (joinEvery j1601 j1665) (joinEvery j1729 j1793))) (joinEvery (joinEvery (joinEvery j1857 j1921) (joinEvery j1985 j2000)) (joinEvery (joinEvery j2015 j2030) (joinEvery j2045 (joinEvery j2060 j2075)))))
end OMA.TensorMirror8

end

section

namespace OMA.TensorHard8
open OMA.RankThreePowerCert245212 (half)
open OMA.RankThreeTensorDigit245212 (verify)
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeMiddle245212 (joinEvery)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
private theorem j1 : every 1 400 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j401 : every 401 800 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j801 : every 801 1200 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j1201 : every 1201 1600 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j1601 : every 1601 2000 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j2001 : every 2001 2400 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j2401 : every 2401 2800 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j2801 : every 2801 3200 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j3201 : every 3201 3600 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j3601 : every 3601 4000 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j4001 : every 4001 4400 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j4401 : every 4401 4800 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j4801 : every 4801 5200 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j5201 : every 5201 5600 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j5601 : every 5601 6000 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j6001 : every 6001 6400 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j6401 : every 6401 6800 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j6801 : every 6801 7200 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j7201 : every 7201 7600 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j7601 : every 7601 8000 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j8001 : every 8001 8400 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j8401 : every 8401 8800 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j8801 : every 8801 9200 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j9201 : every 9201 9600 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j9601 : every 9601 10000 (verify 8 11 76 43)=true := by
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem j10001 : every 10001 10064 (verify 8 11 76 43)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j10065 : every 10065 10128 (verify 8 11 76 43)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j10129 : every 10129 10192 (verify 8 11 76 43)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j10193 : every 10193 10256 (verify 8 11 76 43)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j10257 : every 10257 10320 (verify 8 11 76 43)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j10321 : every 10321 10384 (verify 8 11 76 43)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j10385 : every 10385 10448 (verify 8 11 76 43)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j10449 : every 10449 10512 (verify 8 11 76 43)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j10513 : every 10513 10576 (verify 8 11 76 43)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j10577 : every 10577 10640 (verify 8 11 76 43)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j10641 : every 10641 10704 (verify 8 11 76 43)=true := by
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem j10705 : every 10705 10719 (verify 8 11 76 43)=true := by
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem j10720 : every 10720 10734 (verify 8 11 76 43)=true := by
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem j10735 : every 10735 10749 (verify 8 11 76 43)=true := by
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem j10750 : every 10750 10764 (verify 8 11 76 43)=true := by
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem j10765 : every 10765 10779 (verify 8 11 76 43)=true := by
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem j10780 : every 10780 10786 (verify 8 11 76 43)=true := by
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
theorem table : every 1 10786 (verify 8 11 76 43)=true := (joinEvery (joinEvery (joinEvery (joinEvery (joinEvery j1 j401) (joinEvery j801 (joinEvery j1201 j1601))) (joinEvery (joinEvery j2001 j2401) (joinEvery j2801 (joinEvery j3201 j3601)))) (joinEvery (joinEvery (joinEvery j4001 j4401) (joinEvery j4801 (joinEvery j5201 j5601))) (joinEvery (joinEvery j6001 (joinEvery j6401 j6801)) (joinEvery j7201 (joinEvery j7601 j8001))))) (joinEvery (joinEvery (joinEvery (joinEvery j8401 j8801) (joinEvery j9201 (joinEvery j9601 j10001))) (joinEvery (joinEvery j10065 j10129) (joinEvery j10193 (joinEvery j10257 j10321)))) (joinEvery (joinEvery (joinEvery j10385 j10449) (joinEvery j10513 (joinEvery j10577 j10641))) (joinEvery (joinEvery j10705 (joinEvery j10720 j10735)) (joinEvery j10750 (joinEvery j10765 j10780))))))
end OMA.TensorHard8

end

section

namespace OMA.TwoFiftySixMoving11P43
open OMA.RankThreePowerCert245212 OMA.RankThreePowerPrefix245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem e11_1_43 : atom 8 11 43 1=true := by
  apply small (Q:=20) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_2_43 : atom 8 11 43 2=true := by
  apply small (Q:=31) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_3_43 : atom 8 11 43 3=true := by
  apply small (Q:=42) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_4_43 : atom 8 11 43 4=true := by
  apply small (Q:=53) (by decide +kernel)
  all_goals decide +kernel
private theorem e11_5_43 : atom 8 11 43 5=true := by
  apply small (Q:=64) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_6_43 : atom 8 11 43 6=true := by
  apply small (Q:=76) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_7_43 : atom 8 11 43 7=true := by
  apply small (Q:=89) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_8_43 : atom 8 11 43 8=true := by
  apply small (Q:=101) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_9_43 : atom 8 11 43 9=true := by
  apply small (Q:=114) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_10_43 : atom 8 11 43 10=true := by
  apply small (Q:=128) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_11_43 : atom 8 11 43 11=true := by
  apply small (Q:=142) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_12_43 : atom 8 11 43 12=true := by
  apply small (Q:=156) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_13_43 : atom 8 11 43 13=true := by
  apply small (Q:=170) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_14_43 : atom 8 11 43 14=true := by
  apply far (Q:=186) (E:=72) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_15_43 : atom 8 11 43 15=true := by
  apply far (Q:=201) (E:=77) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_16_43 : atom 8 11 43 16=true := by
  apply far (Q:=217) (E:=80) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_17_43 : atom 8 11 43 17=true := by
  apply far (Q:=234) (E:=82) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_18_43 : atom 8 11 43 18=true := by
  apply far (Q:=252) (E:=87) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_19_43 : atom 8 11 43 19=true := by
  apply far (Q:=269) (E:=90) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_20_43 : atom 8 11 43 20=true := by
  apply far (Q:=288) (E:=92) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_21_43 : atom 8 11 43 21=true := by
  apply far (Q:=307) (E:=97) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_22_43 : atom 8 11 43 22=true := by
  apply far (Q:=327) (E:=100) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_23_43 : atom 8 11 43 23=true := by
  apply far (Q:=348) (E:=102) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_24_43 : atom 8 11 43 24=true := by
  apply far (Q:=370) (E:=105) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_25_43 : atom 8 11 43 25=true := by
  apply far (Q:=392) (E:=110) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_26_43 : atom 8 11 43 26=true := by
  apply far (Q:=415) (E:=112) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_27_43 : atom 8 11 43 27=true := by
  apply far (Q:=439) (E:=115) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_28_43 : atom 8 11 43 28=true := by
  apply far (Q:=465) (E:=120) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_29_43 : atom 8 11 43 29=true := by
  apply far (Q:=491) (E:=122) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_30_43 : atom 8 11 43 30=true := by
  apply far (Q:=518) (E:=127) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_31_43 : atom 8 11 43 31=true := by
  apply far (Q:=547) (E:=130) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_32_43 : atom 8 11 43 32=true := by
  apply far (Q:=577) (E:=132) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_33_43 : atom 8 11 43 33=true := by
  apply far (Q:=608) (E:=137) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_34_43 : atom 8 11 43 34=true := by
  apply far (Q:=641) (E:=140) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_35_43 : atom 8 11 43 35=true := by
  apply far (Q:=676) (E:=142) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_36_43 : atom 8 11 43 36=true := by
  apply far (Q:=712) (E:=147) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_37_43 : atom 8 11 43 37=true := by
  apply far (Q:=750) (E:=150) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_38_43 : atom 8 11 43 38=true := by
  apply far (Q:=790) (E:=152) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_39_43 : atom 8 11 43 39=true := by
  apply far (Q:=832) (E:=155) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_40_43 : atom 8 11 43 40=true := by
  apply far (Q:=877) (E:=160) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_41_43 : atom 8 11 43 41=true := by
  apply far (Q:=924) (E:=162) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_42_43 : atom 8 11 43 42=true := by
  apply far (Q:=974) (E:=165) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_43_43 : atom 8 11 43 43=true := by
  apply far (Q:=1027) (E:=169) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_44_43 : atom 8 11 43 44=true := by
  apply far (Q:=1083) (E:=172) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_45_43 : atom 8 11 43 45=true := by
  apply far (Q:=1143) (E:=175) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_46_43 : atom 8 11 43 46=true := by
  apply far (Q:=1207) (E:=177) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_47_43 : atom 8 11 43 47=true := by
  apply far (Q:=1276) (E:=182) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_48_43 : atom 8 11 43 48=true := by
  apply far (Q:=1349) (E:=185) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_49_43 : atom 8 11 43 49=true := by
  apply far (Q:=1428) (E:=187) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_50_43 : atom 8 11 43 50=true := by
  apply far (Q:=1513) (E:=192) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_51_43 : atom 8 11 43 51=true := by
  apply far (Q:=1605) (E:=195) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_52_43 : atom 8 11 43 52=true := by
  apply far (Q:=1704) (E:=197) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_53_43 : atom 8 11 43 53=true := by
  apply far (Q:=1812) (E:=200) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_54_43 : atom 8 11 43 54=true := by
  apply far (Q:=1930) (E:=205) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_55_43 : atom 8 11 43 55=true := by
  apply far (Q:=2059) (E:=207) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_56_43 : atom 8 11 43 56=true := by
  apply far (Q:=2202) (E:=210) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_57_43 : atom 8 11 43 57=true := by
  apply far (Q:=2359) (E:=215) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_58_43 : atom 8 11 43 58=true := by
  apply far (Q:=2534) (E:=217) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_59_43 : atom 8 11 43 59=true := by
  apply far (Q:=2730) (E:=220) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_60_43 : atom 8 11 43 60=true := by
  apply far (Q:=2950) (E:=222) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_61_43 : atom 8 11 43 61=true := by
  apply far (Q:=3200) (E:=227) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_62_43 : atom 8 11 43 62=true := by
  apply far (Q:=3487) (E:=230) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_63_43 : atom 8 11 43 63=true := by
  apply far (Q:=3817) (E:=232) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_64_43 : atom 8 11 43 64=true := by
  apply far (Q:=4204) (E:=237) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_65_43 : atom 8 11 43 65=true := by
  apply far (Q:=4661) (E:=240) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_66_43 : atom 8 11 43 66=true := by
  apply far (Q:=5211) (E:=242) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_67_43 : atom 8 11 43 67=true := by
  apply far (Q:=5885) (E:=245) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_68_43 : atom 8 11 43 68=true := by
  apply far (Q:=6731) (E:=250) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_69_43 : atom 8 11 43 69=true := by
  apply far (Q:=7822) (E:=252) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_70_43 : atom 8 11 43 70=true := by
  apply far (Q:=9286) (E:=257) (by decide +kernel) (by decide +kernel)
  iterate 5 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_71_43 : atom 8 11 43 71=true := by
  apply far (Q:=11350) (E:=260) (by decide +kernel) (by decide +kernel)
  iterate 5 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_72_43 : atom 8 11 43 72=true := by
  apply far (Q:=14482) (E:=262) (by decide +kernel) (by decide +kernel)
  iterate 5 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_73_43 : atom 8 11 43 73=true := by
  apply far (Q:=19797) (E:=267) (by decide +kernel) (by decide +kernel)
  iterate 5 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_74_43 : atom 8 11 43 74=true := by
  apply far (Q:=30797) (E:=269) (by decide +kernel) (by decide +kernel)
  iterate 5 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_75_43 : atom 8 11 43 75=true := by
  apply far (Q:=67098) (E:=272) (by decide +kernel) (by decide +kernel)
  iterate 5 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_77_43 : atom 8 11 43 77=true := by
  apply high (B:=1260) (by decide +kernel)
  iterate 7 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_78_43 : atom 8 11 43 78=true := by
  apply high (B:=676) (by decide +kernel)
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_79_43 : atom 8 11 43 79=true := by
  apply high (B:=466) (by decide +kernel)
  iterate 5 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_80_43 : atom 8 11 43 80=true := by
  apply high (B:=357) (by decide +kernel)
  iterate 5 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_81_43 : atom 8 11 43 81=true := by
  apply high (B:=291) (by decide +kernel)
  iterate 5 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_82_43 : atom 8 11 43 82=true := by
  apply high (B:=246) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_83_43 : atom 8 11 43 83=true := by
  apply high (B:=214) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_84_43 : atom 8 11 43 84=true := by
  apply high (B:=190) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_85_43 : atom 8 11 43 85=true := by
  apply high (B:=171) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_86_43 : atom 8 11 43 86=true := by
  apply high (B:=155) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_87_43 : atom 8 11 43 87=true := by
  apply high (B:=143) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_88_43 : atom 8 11 43 88=true := by
  apply high (B:=133) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_89_43 : atom 8 11 43 89=true := by
  apply high (B:=124) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_90_43 : atom 8 11 43 90=true := by
  apply high (B:=116) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_91_43 : atom 8 11 43 91=true := by
  apply high (B:=110) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_92_43 : atom 8 11 43 92=true := by
  apply high (B:=104) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_93_43 : atom 8 11 43 93=true := by
  apply high (B:=99) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e11_94_43 : atom 8 11 43 94=true := by
  apply high (B:=94) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem skip11 {j : ℕ} (h : atom 8 11 43 j=true) : (fun e=>decide (e=76) || atom 8 11 43 e) j=true := by simp [h]
private theorem row11_43 : every 1 94 (fun e=>decide (e=76) || atom 8 11 43 e)=true := (joinEvery (joinEvery (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_1_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_2_43))) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_3_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_4_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_5_43))))) (joinEvery (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_6_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_7_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_8_43)))) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_9_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_10_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_11_43)))))) (joinEvery (joinEvery (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_12_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_13_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_14_43)))) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_15_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_16_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_17_43))))) (joinEvery (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_18_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_19_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_20_43)))) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_21_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_22_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_23_43))))))) (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_24_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_25_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_26_43)))) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_27_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_28_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_29_43))))) (joinEvery (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_30_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_31_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_32_43)))) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_33_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_34_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_35_43)))))) (joinEvery (joinEvery (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_36_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_37_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_38_43)))) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_39_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_40_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_41_43))))) (joinEvery (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_42_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_43_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_44_43)))) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_45_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_46_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_47_43)))))))) (joinEvery (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_48_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_49_43))) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_50_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_51_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_52_43))))) (joinEvery (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_53_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_54_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_55_43)))) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_56_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_57_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_58_43)))))) (joinEvery (joinEvery (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_59_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_60_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_61_43)))) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_62_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_63_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_64_43))))) (joinEvery (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_65_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_66_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_67_43)))) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_68_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_69_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_70_43))))))) (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_71_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_72_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_73_43)))) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_74_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_75_43)) (single (e:=76) (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (by rfl))))) (joinEvery (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_77_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_78_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_79_43)))) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_80_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_81_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_82_43)))))) (joinEvery (joinEvery (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_83_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_84_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_85_43)))) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_86_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_87_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_88_43))))) (joinEvery (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_89_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_90_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_91_43)))) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_92_43)) (joinEvery (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_93_43)) (single (f:=(fun e=>decide (e=76) || atom 8 11 43 e)) (skip11 e11_94_43)))))))))
private theorem e43_1_11 : atom 8 43 11 1=true := by
  apply small (Q:=94) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_2_11 : atom 8 43 11 2=true := by
  apply small (Q:=150) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_3_11 : atom 8 43 11 3=true := by
  apply far (Q:=214) (E:=90) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_4_11 : atom 8 43 11 4=true := by
  apply far (Q:=288) (E:=101) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_5_11 : atom 8 43 11 5=true := by
  apply far (Q:=374) (E:=114) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_6_11 : atom 8 43 11 6=true := by
  apply far (Q:=475) (E:=128) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_7_11 : atom 8 43 11 7=true := by
  apply far (Q:=596) (E:=139) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_8_11 : atom 8 43 11 8=true := by
  apply far (Q:=742) (E:=149) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_9_11 : atom 8 43 11 9=true := by
  apply far (Q:=924) (E:=163) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_10_11 : atom 8 43 11 10=true := by
  apply far (Q:=1156) (E:=174) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_11_11 : atom 8 43 11 11=true := by
  apply far (Q:=1461) (E:=184) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_12_11 : atom 8 43 11 12=true := by
  apply far (Q:=1882) (E:=195) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_13_11 : atom 8 43 11 13=true := by
  apply far (Q:=2498) (E:=205) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_14_11 : atom 8 43 11 14=true := by
  apply far (Q:=3487) (E:=219) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_15_11 : atom 8 43 11 15=true := by
  apply far (Q:=5335) (E:=230) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_16_11 : atom 8 43 11 16=true := by
  apply far (Q:=10021) (E:=240) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_17_11 : atom 8 43 11 17=true := by
  apply far (Q:=45715) (E:=251) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_19_11 : atom 8 43 11 19=true := by
  apply high (B:=903) (by decide +kernel)
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_20_11 : atom 8 43 11 20=true := by
  apply high (B:=596) (by decide +kernel)
  iterate 6 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_21_11 : atom 8 43 11 21=true := by
  apply high (B:=455) (by decide +kernel)
  iterate 5 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_22_11 : atom 8 43 11 22=true := by
  apply high (B:=374) (by decide +kernel)
  iterate 5 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_23_11 : atom 8 43 11 23=true := by
  apply high (B:=322) (by decide +kernel)
  iterate 5 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_24_11 : atom 8 43 11 24=true := by
  apply high (B:=285) (by decide +kernel)
  iterate 5 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_25_11 : atom 8 43 11 25=true := by
  apply high (B:=258) (by decide +kernel)
  iterate 5 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_26_11 : atom 8 43 11 26=true := by
  apply high (B:=237) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_27_11 : atom 8 43 11 27=true := by
  apply high (B:=220) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_28_11 : atom 8 43 11 28=true := by
  apply high (B:=207) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_29_11 : atom 8 43 11 29=true := by
  apply high (B:=195) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_30_11 : atom 8 43 11 30=true := by
  apply high (B:=186) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_31_11 : atom 8 43 11 31=true := by
  apply high (B:=178) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_32_11 : atom 8 43 11 32=true := by
  apply high (B:=171) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_33_11 : atom 8 43 11 33=true := by
  apply high (B:=165) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_34_11 : atom 8 43 11 34=true := by
  apply high (B:=160) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_35_11 : atom 8 43 11 35=true := by
  apply high (B:=155) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_36_11 : atom 8 43 11 36=true := by
  apply high (B:=151) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_37_11 : atom 8 43 11 37=true := by
  apply high (B:=147) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_38_11 : atom 8 43 11 38=true := by
  apply high (B:=143) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_39_11 : atom 8 43 11 39=true := by
  apply high (B:=140) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_40_11 : atom 8 43 11 40=true := by
  apply high (B:=137) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_41_11 : atom 8 43 11 41=true := by
  apply high (B:=135) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_42_11 : atom 8 43 11 42=true := by
  apply high (B:=132) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_43_11 : atom 8 43 11 43=true := by
  apply high (B:=130) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_44_11 : atom 8 43 11 44=true := by
  apply high (B:=128) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_45_11 : atom 8 43 11 45=true := by
  apply high (B:=126) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_46_11 : atom 8 43 11 46=true := by
  apply high (B:=124) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_47_11 : atom 8 43 11 47=true := by
  apply high (B:=123) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_48_11 : atom 8 43 11 48=true := by
  apply high (B:=121) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_49_11 : atom 8 43 11 49=true := by
  apply high (B:=120) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_50_11 : atom 8 43 11 50=true := by
  apply high (B:=118) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_51_11 : atom 8 43 11 51=true := by
  apply high (B:=117) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_52_11 : atom 8 43 11 52=true := by
  apply high (B:=116) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_53_11 : atom 8 43 11 53=true := by
  apply high (B:=115) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_54_11 : atom 8 43 11 54=true := by
  apply high (B:=114) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_55_11 : atom 8 43 11 55=true := by
  apply high (B:=113) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_56_11 : atom 8 43 11 56=true := by
  apply high (B:=112) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_57_11 : atom 8 43 11 57=true := by
  apply high (B:=111) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_58_11 : atom 8 43 11 58=true := by
  apply high (B:=110) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_59_11 : atom 8 43 11 59=true := by
  apply high (B:=109) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_60_11 : atom 8 43 11 60=true := by
  apply high (B:=108) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_61_11 : atom 8 43 11 61=true := by
  apply high (B:=108) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_62_11 : atom 8 43 11 62=true := by
  apply high (B:=107) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_63_11 : atom 8 43 11 63=true := by
  apply high (B:=106) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_64_11 : atom 8 43 11 64=true := by
  apply high (B:=105) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_65_11 : atom 8 43 11 65=true := by
  apply high (B:=105) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_66_11 : atom 8 43 11 66=true := by
  apply high (B:=104) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_67_11 : atom 8 43 11 67=true := by
  apply high (B:=104) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_68_11 : atom 8 43 11 68=true := by
  apply high (B:=103) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_69_11 : atom 8 43 11 69=true := by
  apply high (B:=103) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_70_11 : atom 8 43 11 70=true := by
  apply high (B:=102) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_71_11 : atom 8 43 11 71=true := by
  apply high (B:=102) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_72_11 : atom 8 43 11 72=true := by
  apply high (B:=101) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_73_11 : atom 8 43 11 73=true := by
  apply high (B:=101) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_74_11 : atom 8 43 11 74=true := by
  apply high (B:=100) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_75_11 : atom 8 43 11 75=true := by
  apply high (B:=100) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_76_11 : atom 8 43 11 76=true := by
  apply high (B:=99) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_77_11 : atom 8 43 11 77=true := by
  apply high (B:=99) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_78_11 : atom 8 43 11 78=true := by
  apply high (B:=99) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_79_11 : atom 8 43 11 79=true := by
  apply high (B:=98) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_80_11 : atom 8 43 11 80=true := by
  apply high (B:=98) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_81_11 : atom 8 43 11 81=true := by
  apply high (B:=97) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_82_11 : atom 8 43 11 82=true := by
  apply high (B:=97) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_83_11 : atom 8 43 11 83=true := by
  apply high (B:=97) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_84_11 : atom 8 43 11 84=true := by
  apply high (B:=96) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_85_11 : atom 8 43 11 85=true := by
  apply high (B:=96) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_86_11 : atom 8 43 11 86=true := by
  apply high (B:=96) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_87_11 : atom 8 43 11 87=true := by
  apply high (B:=96) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_88_11 : atom 8 43 11 88=true := by
  apply high (B:=95) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_89_11 : atom 8 43 11 89=true := by
  apply high (B:=95) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_90_11 : atom 8 43 11 90=true := by
  apply high (B:=95) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_91_11 : atom 8 43 11 91=true := by
  apply high (B:=94) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_92_11 : atom 8 43 11 92=true := by
  apply high (B:=94) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_93_11 : atom 8 43 11 93=true := by
  apply high (B:=94) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e43_94_11 : atom 8 43 11 94=true := by
  apply high (B:=94) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem skip43 {j : ℕ} (h : atom 8 43 11 j=true) : (fun e=>decide (e=18) || atom 8 43 11 e) j=true := by simp [h]
private theorem row43_11 : every 1 94 (fun e=>decide (e=18) || atom 8 43 11 e)=true := (joinEvery (joinEvery (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_1_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_2_11))) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_3_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_4_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_5_11))))) (joinEvery (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_6_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_7_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_8_11)))) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_9_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_10_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_11_11)))))) (joinEvery (joinEvery (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_12_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_13_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_14_11)))) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_15_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_16_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_17_11))))) (joinEvery (joinEvery (single (e:=18) (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (by rfl)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_19_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_20_11)))) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_21_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_22_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_23_11))))))) (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_24_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_25_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_26_11)))) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_27_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_28_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_29_11))))) (joinEvery (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_30_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_31_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_32_11)))) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_33_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_34_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_35_11)))))) (joinEvery (joinEvery (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_36_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_37_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_38_11)))) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_39_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_40_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_41_11))))) (joinEvery (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_42_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_43_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_44_11)))) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_45_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_46_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_47_11)))))))) (joinEvery (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_48_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_49_11))) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_50_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_51_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_52_11))))) (joinEvery (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_53_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_54_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_55_11)))) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_56_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_57_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_58_11)))))) (joinEvery (joinEvery (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_59_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_60_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_61_11)))) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_62_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_63_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_64_11))))) (joinEvery (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_65_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_66_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_67_11)))) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_68_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_69_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_70_11))))))) (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_71_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_72_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_73_11)))) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_74_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_75_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_76_11))))) (joinEvery (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_77_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_78_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_79_11)))) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_80_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_81_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_82_11)))))) (joinEvery (joinEvery (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_83_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_84_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_85_11)))) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_86_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_87_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_88_11))))) (joinEvery (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_89_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_90_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_91_11)))) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_92_11)) (joinEvery (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_93_11)) (single (f:=(fun e=>decide (e=18) || atom 8 43 11 e)) (skip43 e43_94_11)))))))))
theorem exclude {r a b c : ℕ} (pr:r.Prime) (large:43<r) (ap:0<a) (bp:0<b) (cp:0<c) :
    OeisA245212.a (256*11^a*43^b*r^c)≠(σ 1 (256*11^a*43^b*r^c):ℤ) := by
  apply OMA.RankThreeTensorJoin245212.close_except (k:=8) (l:=95) (u:=95) (except1:=76) (except:=18)
    (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_43 row43_11
  · exact OMA.RankThreeTensorJoin245212.high (s:=11) (p:=43) (B:=10786) (by decide) (by decide) pr
      (by decide) (by decide) (by decide) (by omega) large (by omega) bp cp (by decide +kernel) OMA.TensorHard8.table
  · exact OMA.RankThreeTensorJoin245212.high (s:=43) (p:=11) (B:=2089) (by decide) (by decide) pr
      (by decide) (by decide) (by decide) large (by omega) (by omega) ap cp (by decide +kernel) OMA.TensorMirror8.table
end OMA.TwoFiftySixMoving11P43

end

section

/- Trial division only through the square root for kernel certificates.
Mathlib's compiler accelerates decidablePrime, but kernel reduction uses
the original decidable instance. This Boolean has the same meaning in both. -/
namespace OMA.KernelPrimeWindow245212
open Nat

def trial (n : ℕ) := decide (2≤n) && (List.range' 2 (n.sqrt-1)).all (fun d=>decide (n%d≠0))

theorem correct (n : ℕ) : trial n=true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine and_congr_right fun _=>?_
  constructor
  · intro test d lo hi divides
    exact test d (List.mem_range'_1.mpr ⟨lo,by omega⟩) (Nat.mod_eq_zero_of_dvd divides)
  · intro test d mem zero
    obtain ⟨lo,hi⟩:=List.mem_range'_1.mp mem
    exact test d lo (by omega) (Nat.dvd_of_mod_eq_zero zero)

end OMA.KernelPrimeWindow245212

end

section

/- A certified interval of candidate largest primes and short exponents.
Composite numbers cost only a trial-division check and no arithmetic
hypothesis is needed from the generator. -/
namespace OMA.RankThreeShiftedWindow245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreePowerFixed245212 (slot tables)
open OMA.RankThreePowerCert245212 (table72)
open OMA.CofactorEulerPair245212 (checked)

def heights (k l u : ℕ) := every l u fun r=>!OMA.KernelPrimeWindow245212.trial r ||
  decide (OMA.RankThreePowerHeight245212.limit k r≤72)

def band (k p q l u j z : ℕ) := every l u fun r=>!OMA.KernelPrimeWindow245212.trial r ||
  (every j z (slot k p q r) && every j z (slot k q p r) && every j z (slot k r p q))

theorem within {k p q l u r : ℕ} (pr : r.Prime) (lo : l≤r) (hi : r≤u)
    (height : heights k l u=true)
    (c0 : band k p q l u 1 12=true) (c1 : band k p q l u 13 24=true)
    (c2 : band k p q l u 25 36=true) (c3 : band k p q l u 37 48=true)
    (c4 : band k p q l u 49 60=true) (c5 : band k p q l u 61 72=true) : tables k p q r=true := by
  have pm:=(OMA.KernelPrimeWindow245212.correct r).mpr pr
  have h:=OMA.CofactorEulerPair245212.checked height lo hi
  change (!OMA.KernelPrimeWindow245212.trial r || decide (OMA.RankThreePowerHeight245212.limit k r≤72))=true at h
  have cap : OMA.RankThreePowerHeight245212.limit k r≤72 := by simpa [pm] using h
  have row {j z : ℕ} (c : band k p q l u j z=true) :
      (every j z (slot k p q r)=true ∧ every j z (slot k q p r)=true) ∧ every j z (slot k r p q)=true := by
    have result:=OMA.CofactorEulerPair245212.checked c lo hi
    change (!OMA.KernelPrimeWindow245212.trial r || (every j z (slot k p q r) && every j z (slot k q p r) && every j z (slot k r p q)))=true at result
    simpa only [pm,Bool.not_true,Bool.false_or,Bool.and_eq_true] using result
  exact table72 cap (row c0).1.1 (row c1).1.1 (row c2).1.1 (row c3).1.1 (row c4).1.1 (row c5).1.1
    (row c0).1.2 (row c1).1.2 (row c2).1.2 (row c3).1.2 (row c4).1.2 (row c5).1.2
    (row c0).2 (row c1).2 (row c2).2 (row c3).2 (row c4).2 (row c5).2

end OMA.RankThreeShiftedWindow245212

end

section

/- Original equality on the bounded prime family (11, 47, r). -/
namespace OMA.TwoFiftySixFamily11x47
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span48 {r : ℕ} (pr : r.Prime) (a : 48≤r) (b : r≤67) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span68 {r : ℕ} (pr : r.Prime) (a : 68≤r) (b : r≤83) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span84 {r : ℕ} (pr : r.Prime) (a : 84≤r) (b : r≤103) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span104 {r : ℕ} (pr : r.Prime) (a : 104≤r) (b : r≤127) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span128 {r : ℕ} (pr : r.Prime) (a : 128≤r) (b : r≤149) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span150 {r : ℕ} (pr : r.Prime) (a : 150≤r) (b : r≤167) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span168 {r : ℕ} (pr : r.Prime) (a : 168≤r) (b : r≤191) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span192 {r : ℕ} (pr : r.Prime) (a : 192≤r) (b : r≤211) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span212 {r : ℕ} (pr : r.Prime) (a : 212≤r) (b : r≤233) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span234 {r : ℕ} (pr : r.Prime) (a : 234≤r) (b : r≤257) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span258 {r : ℕ} (pr : r.Prime) (a : 258≤r) (b : r≤277) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span278 {r : ℕ} (pr : r.Prime) (a : 278≤r) (b : r≤307) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span308 {r : ℕ} (pr : r.Prime) (a : 308≤r) (b : r≤331) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span332 {r : ℕ} (pr : r.Prime) (a : 332≤r) (b : r≤353) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span354 {r : ℕ} (pr : r.Prime) (a : 354≤r) (b : r≤379) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span380 {r : ℕ} (pr : r.Prime) (a : 380≤r) (b : r≤401) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span402 {r : ℕ} (pr : r.Prime) (a : 402≤r) (b : r≤431) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span432 {r : ℕ} (pr : r.Prime) (a : 432≤r) (b : r≤449) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span450 {r : ℕ} (pr : r.Prime) (a : 450≤r) (b : r≤467) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span468 {r : ℕ} (pr : r.Prime) (a : 468≤r) (b : r≤499) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span500 {r : ℕ} (pr : r.Prime) (a : 500≤r) (b : r≤523) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span524 {r : ℕ} (pr : r.Prime) (a : 524≤r) (b : r≤563) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span564 {r : ℕ} (pr : r.Prime) (a : 564≤r) (b : r≤587) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span588 {r : ℕ} (pr : r.Prime) (a : 588≤r) (b : r≤607) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span608 {r : ℕ} (pr : r.Prime) (a : 608≤r) (b : r≤631) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span632 {r : ℕ} (pr : r.Prime) (a : 632≤r) (b : r≤653) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span654 {r : ℕ} (pr : r.Prime) (a : 654≤r) (b : r≤677) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span678 {r : ℕ} (pr : r.Prime) (a : 678≤r) (b : r≤709) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span710 {r : ℕ} (pr : r.Prime) (a : 710≤r) (b : r≤739) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span740 {r : ℕ} (pr : r.Prime) (a : 740≤r) (b : r≤761) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span762 {r : ℕ} (pr : r.Prime) (a : 762≤r) (b : r≤797) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span798 {r : ℕ} (pr : r.Prime) (a : 798≤r) (b : r≤823) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span824 {r : ℕ} (pr : r.Prime) (a : 824≤r) (b : r≤853) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span854 {r : ℕ} (pr : r.Prime) (a : 854≤r) (b : r≤877) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span878 {r : ℕ} (pr : r.Prime) (a : 878≤r) (b : r≤907) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span908 {r : ℕ} (pr : r.Prime) (a : 908≤r) (b : r≤937) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span938 {r : ℕ} (pr : r.Prime) (a : 938≤r) (b : r≤967) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span968 {r : ℕ} (pr : r.Prime) (a : 968≤r) (b : r≤991) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span992 {r : ℕ} (pr : r.Prime) (a : 992≤r) (b : r≤1019) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span1020 {r : ℕ} (pr : r.Prime) (a : 1020≤r) (b : r≤1039) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span1040 {r : ℕ} (pr : r.Prime) (a : 1040≤r) (b : r≤1063) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span1064 {r : ℕ} (pr : r.Prime) (a : 1064≤r) (b : r≤1093) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span1094 {r : ℕ} (pr : r.Prime) (a : 1094≤r) (b : r≤1117) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span1118 {r : ℕ} (pr : r.Prime) (a : 1118≤r) (b : r≤1153) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span1154 {r : ℕ} (pr : r.Prime) (a : 1154≤r) (b : r≤1187) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span1188 {r : ℕ} (pr : r.Prime) (a : 1188≤r) (b : r≤1217) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span1218 {r : ℕ} (pr : r.Prime) (a : 1218≤r) (b : r≤1237) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span1238 {r : ℕ} (pr : r.Prime) (a : 1238≤r) (b : r≤1279) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span1280 {r : ℕ} (pr : r.Prime) (a : 1280≤r) (b : r≤1297) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span1298 {r : ℕ} (pr : r.Prime) (a : 1298≤r) (b : r≤1319) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span1320 {r : ℕ} (pr : r.Prime) (a : 1320≤r) (b : r≤1367) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem span1368 {r : ℕ} (pr : r.Prime) (a : 1368≤r) (b : r≤1384) : tables 8 11 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 47<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*47^b*r^c)≠(σ 1 (256*11^a*47^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=47) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 47) pr ec
  have yes : tables 8 11 47 r=true := by
    by_cases h48:r≤67
    · exact span48 pr (by omega) h48
    by_cases h68:r≤83
    · exact span68 pr (by omega) h68
    by_cases h84:r≤103
    · exact span84 pr (by omega) h84
    by_cases h104:r≤127
    · exact span104 pr (by omega) h104
    by_cases h128:r≤149
    · exact span128 pr (by omega) h128
    by_cases h150:r≤167
    · exact span150 pr (by omega) h150
    by_cases h168:r≤191
    · exact span168 pr (by omega) h168
    by_cases h192:r≤211
    · exact span192 pr (by omega) h192
    by_cases h212:r≤233
    · exact span212 pr (by omega) h212
    by_cases h234:r≤257
    · exact span234 pr (by omega) h234
    by_cases h258:r≤277
    · exact span258 pr (by omega) h258
    by_cases h278:r≤307
    · exact span278 pr (by omega) h278
    by_cases h308:r≤331
    · exact span308 pr (by omega) h308
    by_cases h332:r≤353
    · exact span332 pr (by omega) h332
    by_cases h354:r≤379
    · exact span354 pr (by omega) h354
    by_cases h380:r≤401
    · exact span380 pr (by omega) h380
    by_cases h402:r≤431
    · exact span402 pr (by omega) h402
    by_cases h432:r≤449
    · exact span432 pr (by omega) h432
    by_cases h450:r≤467
    · exact span450 pr (by omega) h450
    by_cases h468:r≤499
    · exact span468 pr (by omega) h468
    by_cases h500:r≤523
    · exact span500 pr (by omega) h500
    by_cases h524:r≤563
    · exact span524 pr (by omega) h524
    by_cases h564:r≤587
    · exact span564 pr (by omega) h564
    by_cases h588:r≤607
    · exact span588 pr (by omega) h588
    by_cases h608:r≤631
    · exact span608 pr (by omega) h608
    by_cases h632:r≤653
    · exact span632 pr (by omega) h632
    by_cases h654:r≤677
    · exact span654 pr (by omega) h654
    by_cases h678:r≤709
    · exact span678 pr (by omega) h678
    by_cases h710:r≤739
    · exact span710 pr (by omega) h710
    by_cases h740:r≤761
    · exact span740 pr (by omega) h740
    by_cases h762:r≤797
    · exact span762 pr (by omega) h762
    by_cases h798:r≤823
    · exact span798 pr (by omega) h798
    by_cases h824:r≤853
    · exact span824 pr (by omega) h824
    by_cases h854:r≤877
    · exact span854 pr (by omega) h854
    by_cases h878:r≤907
    · exact span878 pr (by omega) h878
    by_cases h908:r≤937
    · exact span908 pr (by omega) h908
    by_cases h938:r≤967
    · exact span938 pr (by omega) h938
    by_cases h968:r≤991
    · exact span968 pr (by omega) h968
    by_cases h992:r≤1019
    · exact span992 pr (by omega) h992
    by_cases h1020:r≤1039
    · exact span1020 pr (by omega) h1020
    by_cases h1040:r≤1063
    · exact span1040 pr (by omega) h1040
    by_cases h1064:r≤1093
    · exact span1064 pr (by omega) h1064
    by_cases h1094:r≤1117
    · exact span1094 pr (by omega) h1094
    by_cases h1118:r≤1153
    · exact span1118 pr (by omega) h1118
    by_cases h1154:r≤1187
    · exact span1154 pr (by omega) h1154
    by_cases h1188:r≤1217
    · exact span1188 pr (by omega) h1188
    by_cases h1218:r≤1237
    · exact span1218 pr (by omega) h1218
    by_cases h1238:r≤1279
    · exact span1238 pr (by omega) h1238
    by_cases h1280:r≤1297
    · exact span1280 pr (by omega) h1280
    by_cases h1298:r≤1319
    · exact span1298 pr (by omega) h1298
    by_cases h1320:r≤1367
    · exact span1320 pr (by omega) h1320
    exact span1368 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=11) (q:=47) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily11x47

end

section

/- Original equality on the bounded prime family (11, 53, r). -/
namespace OMA.TwoFiftySixFamily11x53
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span54 {r : ℕ} (pr : r.Prime) (a : 54≤r) (b : r≤71) : tables 8 11 53 r=true := by
  apply within pr a b <;> decide +kernel
theorem span72 {r : ℕ} (pr : r.Prime) (a : 72≤r) (b : r≤89) : tables 8 11 53 r=true := by
  apply within pr a b <;> decide +kernel
theorem span90 {r : ℕ} (pr : r.Prime) (a : 90≤r) (b : r≤107) : tables 8 11 53 r=true := by
  apply within pr a b <;> decide +kernel
theorem span108 {r : ℕ} (pr : r.Prime) (a : 108≤r) (b : r≤131) : tables 8 11 53 r=true := by
  apply within pr a b <;> decide +kernel
theorem span132 {r : ℕ} (pr : r.Prime) (a : 132≤r) (b : r≤151) : tables 8 11 53 r=true := by
  apply within pr a b <;> decide +kernel
theorem span152 {r : ℕ} (pr : r.Prime) (a : 152≤r) (b : r≤173) : tables 8 11 53 r=true := by
  apply within pr a b <;> decide +kernel
theorem span174 {r : ℕ} (pr : r.Prime) (a : 174≤r) (b : r≤193) : tables 8 11 53 r=true := by
  apply within pr a b <;> decide +kernel
theorem span194 {r : ℕ} (pr : r.Prime) (a : 194≤r) (b : r≤223) : tables 8 11 53 r=true := by
  apply within pr a b <;> decide +kernel
theorem span224 {r : ℕ} (pr : r.Prime) (a : 224≤r) (b : r≤239) : tables 8 11 53 r=true := by
  apply within pr a b <;> decide +kernel
theorem span240 {r : ℕ} (pr : r.Prime) (a : 240≤r) (b : r≤263) : tables 8 11 53 r=true := by
  apply within pr a b <;> decide +kernel
theorem span264 {r : ℕ} (pr : r.Prime) (a : 264≤r) (b : r≤281) : tables 8 11 53 r=true := by
  apply within pr a b <;> decide +kernel
theorem span282 {r : ℕ} (pr : r.Prime) (a : 282≤r) (b : r≤311) : tables 8 11 53 r=true := by
  apply within pr a b <;> decide +kernel
theorem span312 {r : ℕ} (pr : r.Prime) (a : 312≤r) (b : r≤314) : tables 8 11 53 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 53<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*53^b*r^c)≠(σ 1 (256*11^a*53^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=53) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 53) pr ec
  have yes : tables 8 11 53 r=true := by
    by_cases h54:r≤71
    · exact span54 pr (by omega) h54
    by_cases h72:r≤89
    · exact span72 pr (by omega) h72
    by_cases h90:r≤107
    · exact span90 pr (by omega) h90
    by_cases h108:r≤131
    · exact span108 pr (by omega) h108
    by_cases h132:r≤151
    · exact span132 pr (by omega) h132
    by_cases h152:r≤173
    · exact span152 pr (by omega) h152
    by_cases h174:r≤193
    · exact span174 pr (by omega) h174
    by_cases h194:r≤223
    · exact span194 pr (by omega) h194
    by_cases h224:r≤239
    · exact span224 pr (by omega) h224
    by_cases h240:r≤263
    · exact span240 pr (by omega) h240
    by_cases h264:r≤281
    · exact span264 pr (by omega) h264
    by_cases h282:r≤311
    · exact span282 pr (by omega) h282
    exact span312 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=11) (q:=53) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily11x53

end

section

/- Original equality on the bounded prime family (11, 59, r). -/
namespace OMA.TwoFiftySixFamily11x59
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span60 {r : ℕ} (pr : r.Prime) (a : 60≤r) (b : r≤73) : tables 8 11 59 r=true := by
  apply within pr a b <;> decide +kernel
theorem span74 {r : ℕ} (pr : r.Prime) (a : 74≤r) (b : r≤97) : tables 8 11 59 r=true := by
  apply within pr a b <;> decide +kernel
theorem span98 {r : ℕ} (pr : r.Prime) (a : 98≤r) (b : r≤109) : tables 8 11 59 r=true := by
  apply within pr a b <;> decide +kernel
theorem span110 {r : ℕ} (pr : r.Prime) (a : 110≤r) (b : r≤137) : tables 8 11 59 r=true := by
  apply within pr a b <;> decide +kernel
theorem span138 {r : ℕ} (pr : r.Prime) (a : 138≤r) (b : r≤157) : tables 8 11 59 r=true := by
  apply within pr a b <;> decide +kernel
theorem span158 {r : ℕ} (pr : r.Prime) (a : 158≤r) (b : r≤179) : tables 8 11 59 r=true := by
  apply within pr a b <;> decide +kernel
theorem span180 {r : ℕ} (pr : r.Prime) (a : 180≤r) (b : r≤195) : tables 8 11 59 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 59<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*59^b*r^c)≠(σ 1 (256*11^a*59^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=59) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 59) pr ec
  have yes : tables 8 11 59 r=true := by
    by_cases h60:r≤73
    · exact span60 pr (by omega) h60
    by_cases h74:r≤97
    · exact span74 pr (by omega) h74
    by_cases h98:r≤109
    · exact span98 pr (by omega) h98
    by_cases h110:r≤137
    · exact span110 pr (by omega) h110
    by_cases h138:r≤157
    · exact span138 pr (by omega) h138
    by_cases h158:r≤179
    · exact span158 pr (by omega) h158
    exact span180 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=11) (q:=59) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily11x59

end

section

/- Original equality on the bounded prime family (11, 61, r). -/
namespace OMA.TwoFiftySixFamily11x61
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span62 {r : ℕ} (pr : r.Prime) (a : 62≤r) (b : r≤79) : tables 8 11 61 r=true := by
  apply within pr a b <;> decide +kernel
theorem span80 {r : ℕ} (pr : r.Prime) (a : 80≤r) (b : r≤101) : tables 8 11 61 r=true := by
  apply within pr a b <;> decide +kernel
theorem span102 {r : ℕ} (pr : r.Prime) (a : 102≤r) (b : r≤113) : tables 8 11 61 r=true := by
  apply within pr a b <;> decide +kernel
theorem span114 {r : ℕ} (pr : r.Prime) (a : 114≤r) (b : r≤139) : tables 8 11 61 r=true := by
  apply within pr a b <;> decide +kernel
theorem span140 {r : ℕ} (pr : r.Prime) (a : 140≤r) (b : r≤163) : tables 8 11 61 r=true := by
  apply within pr a b <;> decide +kernel
theorem span164 {r : ℕ} (pr : r.Prime) (a : 164≤r) (b : r≤175) : tables 8 11 61 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 61<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*61^b*r^c)≠(σ 1 (256*11^a*61^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=61) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 61) pr ec
  have yes : tables 8 11 61 r=true := by
    by_cases h62:r≤79
    · exact span62 pr (by omega) h62
    by_cases h80:r≤101
    · exact span80 pr (by omega) h80
    by_cases h102:r≤113
    · exact span102 pr (by omega) h102
    by_cases h114:r≤139
    · exact span114 pr (by omega) h114
    by_cases h140:r≤163
    · exact span140 pr (by omega) h140
    exact span164 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=11) (q:=61) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily11x61

end

section

/- Original equality on the bounded prime family (11, 67, r). -/
namespace OMA.TwoFiftySixFamily11x67
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span68 {r : ℕ} (pr : r.Prime) (a : 68≤r) (b : r≤83) : tables 8 11 67 r=true := by
  apply within pr a b <;> decide +kernel
theorem span84 {r : ℕ} (pr : r.Prime) (a : 84≤r) (b : r≤103) : tables 8 11 67 r=true := by
  apply within pr a b <;> decide +kernel
theorem span104 {r : ℕ} (pr : r.Prime) (a : 104≤r) (b : r≤127) : tables 8 11 67 r=true := by
  apply within pr a b <;> decide +kernel
theorem span128 {r : ℕ} (pr : r.Prime) (a : 128≤r) (b : r≤139) : tables 8 11 67 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 67<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*67^b*r^c)≠(σ 1 (256*11^a*67^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=67) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 67) pr ec
  have yes : tables 8 11 67 r=true := by
    by_cases h68:r≤83
    · exact span68 pr (by omega) h68
    by_cases h84:r≤103
    · exact span84 pr (by omega) h84
    by_cases h104:r≤127
    · exact span104 pr (by omega) h104
    exact span128 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=11) (q:=67) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily11x67

end

section

/- Original equality on the bounded prime family (11, 71, r). -/
namespace OMA.TwoFiftySixFamily11x71
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span72 {r : ℕ} (pr : r.Prime) (a : 72≤r) (b : r≤89) : tables 8 11 71 r=true := by
  apply within pr a b <;> decide +kernel
theorem span90 {r : ℕ} (pr : r.Prime) (a : 90≤r) (b : r≤107) : tables 8 11 71 r=true := by
  apply within pr a b <;> decide +kernel
theorem span108 {r : ℕ} (pr : r.Prime) (a : 108≤r) (b : r≤124) : tables 8 11 71 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 71<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*71^b*r^c)≠(σ 1 (256*11^a*71^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=71) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 71) pr ec
  have yes : tables 8 11 71 r=true := by
    by_cases h72:r≤89
    · exact span72 pr (by omega) h72
    by_cases h90:r≤107
    · exact span90 pr (by omega) h90
    exact span108 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=11) (q:=71) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily11x71

end

section

/- Original equality on the bounded prime family (11, 73, r). -/
namespace OMA.TwoFiftySixFamily11x73
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span74 {r : ℕ} (pr : r.Prime) (a : 74≤r) (b : r≤97) : tables 8 11 73 r=true := by
  apply within pr a b <;> decide +kernel
theorem span98 {r : ℕ} (pr : r.Prime) (a : 98≤r) (b : r≤109) : tables 8 11 73 r=true := by
  apply within pr a b <;> decide +kernel
theorem span110 {r : ℕ} (pr : r.Prime) (a : 110≤r) (b : r≤119) : tables 8 11 73 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 73<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*73^b*r^c)≠(σ 1 (256*11^a*73^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=73) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 73) pr ec
  have yes : tables 8 11 73 r=true := by
    by_cases h74:r≤97
    · exact span74 pr (by omega) h74
    by_cases h98:r≤109
    · exact span98 pr (by omega) h98
    exact span110 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=11) (q:=73) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily11x73

end

section

/- Original equality on the bounded prime family (11, 79, r). -/
namespace OMA.TwoFiftySixFamily11x79
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span80 {r : ℕ} (pr : r.Prime) (a : 80≤r) (b : r≤101) : tables 8 11 79 r=true := by
  apply within pr a b <;> decide +kernel
theorem span102 {r : ℕ} (pr : r.Prime) (a : 102≤r) (b : r≤105) : tables 8 11 79 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 79<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*79^b*r^c)≠(σ 1 (256*11^a*79^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=79) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 79) pr ec
  have yes : tables 8 11 79 r=true := by
    by_cases h80:r≤101
    · exact span80 pr (by omega) h80
    exact span102 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=11) (q:=79) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily11x79

end

section

/- Original equality on the bounded prime family (11, 83, r). -/
namespace OMA.TwoFiftySixFamily11x83
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span84 {r : ℕ} (pr : r.Prime) (a : 84≤r) (b : r≤99) : tables 8 11 83 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 83<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*11^a*83^b*r^c)≠(σ 1 (256*11^a*83^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=83) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 83) pr ec
  have yes : tables 8 11 83 r=true := by
    exact span84 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=11) (q:=83) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily11x83

end

section

namespace OMA.TwoFiftySixMoving13P17
open OMA.RankThreePowerCert245212 OMA.RankThreePowerPrefix245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem e13_1_17 : atom 8 13 17 1=true := by
  apply small (Q:=52) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_2_17 : atom 8 13 17 2=true := by
  apply far (Q:=199) (E:=42) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_3_17 : atom 8 13 17 3=true := by
  apply high (B:=29) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_4_17 : atom 8 13 17 4=true := by
  apply high (B:=8) (by decide +kernel)
  all_goals decide +kernel
private theorem e13_5_17 : atom 8 13 17 5=true := by
  apply high (B:=5) (by decide +kernel)
  all_goals decide +kernel
private theorem row13_17 : every 1 5 (atom 8 13 17)=true := (joinEvery (joinEvery (single (f:=atom 8 13 17) e13_1_17) (single (f:=atom 8 13 17) e13_2_17)) (joinEvery (single (f:=atom 8 13 17) e13_3_17) (joinEvery (single (f:=atom 8 13 17) e13_4_17) (single (f:=atom 8 13 17) e13_5_17))))
private theorem e17_1_13 : atom 8 17 13 1=true := by
  apply small (Q:=118) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e17_2_13 : atom 8 17 13 2=true := by
  apply high (B:=39) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e17_3_13 : atom 8 17 13 3=true := by
  apply high (B:=10) (by decide +kernel)
  all_goals decide +kernel
private theorem e17_4_13 : atom 8 17 13 4=true := by
  apply high (B:=6) (by decide +kernel)
  all_goals decide +kernel
private theorem e17_5_13 : atom 8 17 13 5=true := by
  apply high (B:=5) (by decide +kernel)
  all_goals decide +kernel
private theorem row17_13 : every 1 5 (atom 8 17 13)=true := (joinEvery (joinEvery (single (f:=atom 8 17 13) e17_1_13) (single (f:=atom 8 17 13) e17_2_13)) (joinEvery (single (f:=atom 8 17 13) e17_3_13) (joinEvery (single (f:=atom 8 17 13) e17_4_13) (single (f:=atom 8 17 13) e17_5_13))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 17<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*13^a*17^b*r^c)≠(σ 1 (256*13^a*17^b*r^c):ℤ) :=
  close (k:=8) (l:=6) (u:=6) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row13_17 row17_13
end OMA.TwoFiftySixMoving13P17

end

section

namespace OMA.TwoFiftySixMoving13P19
open OMA.RankThreePowerCert245212 OMA.RankThreePowerPrefix245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem e13_1_19 : atom 8 13 19 1=true := by
  apply small (Q:=39) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_2_19 : atom 8 13 19 2=true := by
  apply small (Q:=86) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_3_19 : atom 8 13 19 3=true := by
  apply far (Q:=223) (E:=45) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_4_19 : atom 8 13 19 4=true := by
  apply far (Q:=4236) (E:=52) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_5_19 : atom 8 13 19 5=true := by
  apply high (B:=20) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_6_19 : atom 8 13 19 6=true := by
  apply high (B:=11) (by decide +kernel)
  all_goals decide +kernel
private theorem e13_7_19 : atom 8 13 19 7=true := by
  apply high (B:=8) (by decide +kernel)
  all_goals decide +kernel
private theorem row13_19 : every 1 7 (atom 8 13 19)=true := (joinEvery (joinEvery (single (f:=atom 8 13 19) e13_1_19) (joinEvery (single (f:=atom 8 13 19) e13_2_19) (single (f:=atom 8 13 19) e13_3_19))) (joinEvery (joinEvery (single (f:=atom 8 13 19) e13_4_19) (single (f:=atom 8 13 19) e13_5_19)) (joinEvery (single (f:=atom 8 13 19) e13_6_19) (single (f:=atom 8 13 19) e13_7_19))))
private theorem e19_1_13 : atom 8 19 13 1=true := by
  apply small (Q:=87) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e19_2_13 : atom 8 19 13 2=true := by
  apply far (Q:=472) (E:=47) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e19_3_13 : atom 8 19 13 3=true := by
  apply high (B:=31) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e19_4_13 : atom 8 19 13 4=true := by
  apply high (B:=14) (by decide +kernel)
  all_goals decide +kernel
private theorem e19_5_13 : atom 8 19 13 5=true := by
  apply high (B:=10) (by decide +kernel)
  all_goals decide +kernel
private theorem e19_6_13 : atom 8 19 13 6=true := by
  apply high (B:=8) (by decide +kernel)
  all_goals decide +kernel
private theorem e19_7_13 : atom 8 19 13 7=true := by
  apply high (B:=7) (by decide +kernel)
  all_goals decide +kernel
private theorem row19_13 : every 1 7 (atom 8 19 13)=true := (joinEvery (joinEvery (single (f:=atom 8 19 13) e19_1_13) (joinEvery (single (f:=atom 8 19 13) e19_2_13) (single (f:=atom 8 19 13) e19_3_13))) (joinEvery (joinEvery (single (f:=atom 8 19 13) e19_4_13) (single (f:=atom 8 19 13) e19_5_13)) (joinEvery (single (f:=atom 8 19 13) e19_6_13) (single (f:=atom 8 19 13) e19_7_13))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 19<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*13^a*19^b*r^c)≠(σ 1 (256*13^a*19^b*r^c):ℤ) :=
  close (k:=8) (l:=8) (u:=8) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row13_19 row19_13
end OMA.TwoFiftySixMoving13P19

end

section

namespace OMA.TwoFiftySixMoving13P23
open OMA.RankThreePowerCert245212 OMA.RankThreePowerPrefix245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem e13_1_23 : atom 8 13 23 1=true := by
  apply small (Q:=28) (by decide +kernel)
  all_goals decide +kernel
private theorem e13_2_23 : atom 8 13 23 2=true := by
  apply small (Q:=47) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_3_23 : atom 8 13 23 3=true := by
  apply small (Q:=71) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_4_23 : atom 8 13 23 4=true := by
  apply small (Q:=102) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_5_23 : atom 8 13 23 5=true := by
  apply small (Q:=142) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_6_23 : atom 8 13 23 6=true := by
  apply far (Q:=199) (E:=55) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_7_23 : atom 8 13 23 7=true := by
  apply far (Q:=284) (E:=60) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_8_23 : atom 8 13 23 8=true := by
  apply far (Q:=426) (E:=65) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_9_23 : atom 8 13 23 9=true := by
  apply far (Q:=708) (E:=70) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_10_23 : atom 8 13 23 10=true := by
  apply far (Q:=1541) (E:=74) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_11_23 : atom 8 13 23 11=true := by
  apply far (Q:=76197) (E:=103) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_12_23 : atom 8 13 23 12=true := by
  apply high (B:=85) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_13_23 : atom 8 13 23 13=true := by
  apply high (B:=45) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_14_23 : atom 8 13 23 14=true := by
  apply high (B:=31) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_15_23 : atom 8 13 23 15=true := by
  apply high (B:=25) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_16_23 : atom 8 13 23 16=true := by
  apply high (B:=21) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e13_17_23 : atom 8 13 23 17=true := by
  apply high (B:=18) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem row13_23 : every 1 17 (atom 8 13 23)=true := (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 8 13 23) e13_1_23) (single (f:=atom 8 13 23) e13_2_23)) (joinEvery (single (f:=atom 8 13 23) e13_3_23) (single (f:=atom 8 13 23) e13_4_23))) (joinEvery (joinEvery (single (f:=atom 8 13 23) e13_5_23) (single (f:=atom 8 13 23) e13_6_23)) (joinEvery (single (f:=atom 8 13 23) e13_7_23) (single (f:=atom 8 13 23) e13_8_23)))) (joinEvery (joinEvery (joinEvery (single (f:=atom 8 13 23) e13_9_23) (single (f:=atom 8 13 23) e13_10_23)) (joinEvery (single (f:=atom 8 13 23) e13_11_23) (single (f:=atom 8 13 23) e13_12_23))) (joinEvery (joinEvery (single (f:=atom 8 13 23) e13_13_23) (single (f:=atom 8 13 23) e13_14_23)) (joinEvery (single (f:=atom 8 13 23) e13_15_23) (joinEvery (single (f:=atom 8 13 23) e13_16_23) (single (f:=atom 8 13 23) e13_17_23))))))
private theorem e23_1_13 : atom 8 23 13 1=true := by
  apply small (Q:=63) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_2_13 : atom 8 23 13 2=true := by
  apply small (Q:=120) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_3_13 : atom 8 23 13 3=true := by
  apply far (Q:=224) (E:=54) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_4_13 : atom 8 23 13 4=true := by
  apply far (Q:=459) (E:=64) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_5_13 : atom 8 23 13 5=true := by
  apply far (Q:=1541) (E:=69) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_6_13 : atom 8 23 13 6=true := by
  apply high (B:=188) (by decide +kernel)
  iterate 4 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_7_13 : atom 8 23 13 7=true := by
  apply high (B:=65) (by decide +kernel)
  iterate 3 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_8_13 : atom 8 23 13 8=true := by
  apply high (B:=43) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_9_13 : atom 8 23 13 9=true := by
  apply high (B:=33) (by decide +kernel)
  iterate 2 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_10_13 : atom 8 23 13 10=true := by
  apply high (B:=28) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_11_13 : atom 8 23 13 11=true := by
  apply high (B:=25) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_12_13 : atom 8 23 13 12=true := by
  apply high (B:=23) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_13_13 : atom 8 23 13 13=true := by
  apply high (B:=21) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_14_13 : atom 8 23 13 14=true := by
  apply high (B:=20) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_15_13 : atom 8 23 13 15=true := by
  apply high (B:=19) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_16_13 : atom 8 23 13 16=true := by
  apply high (B:=18) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem e23_17_13 : atom 8 23 13 17=true := by
  apply high (B:=17) (by decide +kernel)
  iterate 1 (all_goals apply half)
  all_goals decide +kernel
private theorem row23_13 : every 1 17 (atom 8 23 13)=true := (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 8 23 13) e23_1_13) (single (f:=atom 8 23 13) e23_2_13)) (joinEvery (single (f:=atom 8 23 13) e23_3_13) (single (f:=atom 8 23 13) e23_4_13))) (joinEvery (joinEvery (single (f:=atom 8 23 13) e23_5_13) (single (f:=atom 8 23 13) e23_6_13)) (joinEvery (single (f:=atom 8 23 13) e23_7_13) (single (f:=atom 8 23 13) e23_8_13)))) (joinEvery (joinEvery (joinEvery (single (f:=atom 8 23 13) e23_9_13) (single (f:=atom 8 23 13) e23_10_13)) (joinEvery (single (f:=atom 8 23 13) e23_11_13) (single (f:=atom 8 23 13) e23_12_13))) (joinEvery (joinEvery (single (f:=atom 8 23 13) e23_13_13) (single (f:=atom 8 23 13) e23_14_13)) (joinEvery (single (f:=atom 8 23 13) e23_15_13) (joinEvery (single (f:=atom 8 23 13) e23_16_13) (single (f:=atom 8 23 13) e23_17_13))))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 23<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*13^a*23^b*r^c)≠(σ 1 (256*13^a*23^b*r^c):ℤ) :=
  close (k:=8) (l:=18) (u:=18) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row13_23 row23_13
end OMA.TwoFiftySixMoving13P23

end

section

/- Original equality on the bounded prime family (13, 29, r). -/
namespace OMA.TwoFiftySixFamily13x29
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span30 {r : ℕ} (pr : r.Prime) (a : 30≤r) (b : r≤43) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span44 {r : ℕ} (pr : r.Prime) (a : 44≤r) (b : r≤61) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span62 {r : ℕ} (pr : r.Prime) (a : 62≤r) (b : r≤79) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span80 {r : ℕ} (pr : r.Prime) (a : 80≤r) (b : r≤101) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span102 {r : ℕ} (pr : r.Prime) (a : 102≤r) (b : r≤113) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span114 {r : ℕ} (pr : r.Prime) (a : 114≤r) (b : r≤139) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span140 {r : ℕ} (pr : r.Prime) (a : 140≤r) (b : r≤163) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span164 {r : ℕ} (pr : r.Prime) (a : 164≤r) (b : r≤181) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span182 {r : ℕ} (pr : r.Prime) (a : 182≤r) (b : r≤199) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span200 {r : ℕ} (pr : r.Prime) (a : 200≤r) (b : r≤229) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span230 {r : ℕ} (pr : r.Prime) (a : 230≤r) (b : r≤251) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span252 {r : ℕ} (pr : r.Prime) (a : 252≤r) (b : r≤271) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span272 {r : ℕ} (pr : r.Prime) (a : 272≤r) (b : r≤293) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span294 {r : ℕ} (pr : r.Prime) (a : 294≤r) (b : r≤317) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span318 {r : ℕ} (pr : r.Prime) (a : 318≤r) (b : r≤349) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span350 {r : ℕ} (pr : r.Prime) (a : 350≤r) (b : r≤373) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span374 {r : ℕ} (pr : r.Prime) (a : 374≤r) (b : r≤397) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem span398 {r : ℕ} (pr : r.Prime) (a : 398≤r) (b : r≤416) : tables 8 13 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 29<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*13^a*29^b*r^c)≠(σ 1 (256*13^a*29^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=13) (q:=29) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 13) (by decide : Nat.Prime 29) pr ec
  have yes : tables 8 13 29 r=true := by
    by_cases h30:r≤43
    · exact span30 pr (by omega) h30
    by_cases h44:r≤61
    · exact span44 pr (by omega) h44
    by_cases h62:r≤79
    · exact span62 pr (by omega) h62
    by_cases h80:r≤101
    · exact span80 pr (by omega) h80
    by_cases h102:r≤113
    · exact span102 pr (by omega) h102
    by_cases h114:r≤139
    · exact span114 pr (by omega) h114
    by_cases h140:r≤163
    · exact span140 pr (by omega) h140
    by_cases h164:r≤181
    · exact span164 pr (by omega) h164
    by_cases h182:r≤199
    · exact span182 pr (by omega) h182
    by_cases h200:r≤229
    · exact span200 pr (by omega) h200
    by_cases h230:r≤251
    · exact span230 pr (by omega) h230
    by_cases h252:r≤271
    · exact span252 pr (by omega) h252
    by_cases h272:r≤293
    · exact span272 pr (by omega) h272
    by_cases h294:r≤317
    · exact span294 pr (by omega) h294
    by_cases h318:r≤349
    · exact span318 pr (by omega) h318
    by_cases h350:r≤373
    · exact span350 pr (by omega) h350
    by_cases h374:r≤397
    · exact span374 pr (by omega) h374
    exact span398 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=13) (q:=29) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily13x29

end

section

/- Original equality on the bounded prime family (13, 31, r). -/
namespace OMA.TwoFiftySixFamily13x31
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span32 {r : ℕ} (pr : r.Prime) (a : 32≤r) (b : r≤47) : tables 8 13 31 r=true := by
  apply within pr a b <;> decide +kernel
theorem span48 {r : ℕ} (pr : r.Prime) (a : 48≤r) (b : r≤67) : tables 8 13 31 r=true := by
  apply within pr a b <;> decide +kernel
theorem span68 {r : ℕ} (pr : r.Prime) (a : 68≤r) (b : r≤83) : tables 8 13 31 r=true := by
  apply within pr a b <;> decide +kernel
theorem span84 {r : ℕ} (pr : r.Prime) (a : 84≤r) (b : r≤103) : tables 8 13 31 r=true := by
  apply within pr a b <;> decide +kernel
theorem span104 {r : ℕ} (pr : r.Prime) (a : 104≤r) (b : r≤127) : tables 8 13 31 r=true := by
  apply within pr a b <;> decide +kernel
theorem span128 {r : ℕ} (pr : r.Prime) (a : 128≤r) (b : r≤149) : tables 8 13 31 r=true := by
  apply within pr a b <;> decide +kernel
theorem span150 {r : ℕ} (pr : r.Prime) (a : 150≤r) (b : r≤167) : tables 8 13 31 r=true := by
  apply within pr a b <;> decide +kernel
theorem span168 {r : ℕ} (pr : r.Prime) (a : 168≤r) (b : r≤191) : tables 8 13 31 r=true := by
  apply within pr a b <;> decide +kernel
theorem span192 {r : ℕ} (pr : r.Prime) (a : 192≤r) (b : r≤212) : tables 8 13 31 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 31<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*13^a*31^b*r^c)≠(σ 1 (256*13^a*31^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=13) (q:=31) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 13) (by decide : Nat.Prime 31) pr ec
  have yes : tables 8 13 31 r=true := by
    by_cases h32:r≤47
    · exact span32 pr (by omega) h32
    by_cases h48:r≤67
    · exact span48 pr (by omega) h48
    by_cases h68:r≤83
    · exact span68 pr (by omega) h68
    by_cases h84:r≤103
    · exact span84 pr (by omega) h84
    by_cases h104:r≤127
    · exact span104 pr (by omega) h104
    by_cases h128:r≤149
    · exact span128 pr (by omega) h128
    by_cases h150:r≤167
    · exact span150 pr (by omega) h150
    by_cases h168:r≤191
    · exact span168 pr (by omega) h168
    exact span192 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=13) (q:=31) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily13x31

end

section

/- Original equality on the bounded prime family (13, 37, r). -/
namespace OMA.TwoFiftySixFamily13x37
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span38 {r : ℕ} (pr : r.Prime) (a : 38≤r) (b : r≤53) : tables 8 13 37 r=true := by
  apply within pr a b <;> decide +kernel
theorem span54 {r : ℕ} (pr : r.Prime) (a : 54≤r) (b : r≤71) : tables 8 13 37 r=true := by
  apply within pr a b <;> decide +kernel
theorem span72 {r : ℕ} (pr : r.Prime) (a : 72≤r) (b : r≤89) : tables 8 13 37 r=true := by
  apply within pr a b <;> decide +kernel
theorem span90 {r : ℕ} (pr : r.Prime) (a : 90≤r) (b : r≤99) : tables 8 13 37 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 37<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*13^a*37^b*r^c)≠(σ 1 (256*13^a*37^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=13) (q:=37) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 13) (by decide : Nat.Prime 37) pr ec
  have yes : tables 8 13 37 r=true := by
    by_cases h38:r≤53
    · exact span38 pr (by omega) h38
    by_cases h54:r≤71
    · exact span54 pr (by omega) h54
    by_cases h72:r≤89
    · exact span72 pr (by omega) h72
    exact span90 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=13) (q:=37) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily13x37

end

section

/- Original equality on the bounded prime family (13, 41, r). -/
namespace OMA.TwoFiftySixFamily13x41
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span42 {r : ℕ} (pr : r.Prime) (a : 42≤r) (b : r≤59) : tables 8 13 41 r=true := by
  apply within pr a b <;> decide +kernel
theorem span60 {r : ℕ} (pr : r.Prime) (a : 60≤r) (b : r≤78) : tables 8 13 41 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 41<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*13^a*41^b*r^c)≠(σ 1 (256*13^a*41^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=13) (q:=41) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 13) (by decide : Nat.Prime 41) pr ec
  have yes : tables 8 13 41 r=true := by
    by_cases h42:r≤59
    · exact span42 pr (by omega) h42
    exact span60 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=13) (q:=41) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily13x41

end

section

/- Original equality on the bounded prime family (13, 43, r). -/
namespace OMA.TwoFiftySixFamily13x43
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span44 {r : ℕ} (pr : r.Prime) (a : 44≤r) (b : r≤61) : tables 8 13 43 r=true := by
  apply within pr a b <;> decide +kernel
theorem span62 {r : ℕ} (pr : r.Prime) (a : 62≤r) (b : r≤72) : tables 8 13 43 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 43<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*13^a*43^b*r^c)≠(σ 1 (256*13^a*43^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=13) (q:=43) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 13) (by decide : Nat.Prime 43) pr ec
  have yes : tables 8 13 43 r=true := by
    by_cases h44:r≤61
    · exact span44 pr (by omega) h44
    exact span62 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=13) (q:=43) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily13x43

end

section

/- Original equality on the bounded prime family (13, 47, r). -/
namespace OMA.TwoFiftySixFamily13x47
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span48 {r : ℕ} (pr : r.Prime) (a : 48≤r) (b : r≤63) : tables 8 13 47 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 47<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*13^a*47^b*r^c)≠(σ 1 (256*13^a*47^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=13) (q:=47) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 13) (by decide : Nat.Prime 47) pr ec
  have yes : tables 8 13 47 r=true := by
    exact span48 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=13) (q:=47) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily13x47

end

section

/- Original equality on the bounded prime family (17, 19, r). -/
namespace OMA.TwoFiftySixFamily17x19
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span20 {r : ℕ} (pr : r.Prime) (a : 20≤r) (b : r≤37) : tables 8 17 19 r=true := by
  apply within pr a b <;> decide +kernel
theorem span38 {r : ℕ} (pr : r.Prime) (a : 38≤r) (b : r≤53) : tables 8 17 19 r=true := by
  apply within pr a b <;> decide +kernel
theorem span54 {r : ℕ} (pr : r.Prime) (a : 54≤r) (b : r≤71) : tables 8 17 19 r=true := by
  apply within pr a b <;> decide +kernel
theorem span72 {r : ℕ} (pr : r.Prime) (a : 72≤r) (b : r≤89) : tables 8 17 19 r=true := by
  apply within pr a b <;> decide +kernel
theorem span90 {r : ℕ} (pr : r.Prime) (a : 90≤r) (b : r≤107) : tables 8 17 19 r=true := by
  apply within pr a b <;> decide +kernel
theorem span108 {r : ℕ} (pr : r.Prime) (a : 108≤r) (b : r≤131) : tables 8 17 19 r=true := by
  apply within pr a b <;> decide +kernel
theorem span132 {r : ℕ} (pr : r.Prime) (a : 132≤r) (b : r≤151) : tables 8 17 19 r=true := by
  apply within pr a b <;> decide +kernel
theorem span152 {r : ℕ} (pr : r.Prime) (a : 152≤r) (b : r≤173) : tables 8 17 19 r=true := by
  apply within pr a b <;> decide +kernel
theorem span174 {r : ℕ} (pr : r.Prime) (a : 174≤r) (b : r≤193) : tables 8 17 19 r=true := by
  apply within pr a b <;> decide +kernel
theorem span194 {r : ℕ} (pr : r.Prime) (a : 194≤r) (b : r≤223) : tables 8 17 19 r=true := by
  apply within pr a b <;> decide +kernel
theorem span224 {r : ℕ} (pr : r.Prime) (a : 224≤r) (b : r≤239) : tables 8 17 19 r=true := by
  apply within pr a b <;> decide +kernel
theorem span240 {r : ℕ} (pr : r.Prime) (a : 240≤r) (b : r≤263) : tables 8 17 19 r=true := by
  apply within pr a b <;> decide +kernel
theorem span264 {r : ℕ} (pr : r.Prime) (a : 264≤r) (b : r≤281) : tables 8 17 19 r=true := by
  apply within pr a b <;> decide +kernel
theorem span282 {r : ℕ} (pr : r.Prime) (a : 282≤r) (b : r≤311) : tables 8 17 19 r=true := by
  apply within pr a b <;> decide +kernel
theorem span312 {r : ℕ} (pr : r.Prime) (a : 312≤r) (b : r≤337) : tables 8 17 19 r=true := by
  apply within pr a b <;> decide +kernel
theorem span338 {r : ℕ} (pr : r.Prime) (a : 338≤r) (b : r≤351) : tables 8 17 19 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 19<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*17^a*19^b*r^c)≠(σ 1 (256*17^a*19^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=17) (q:=19) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 17) (by decide : Nat.Prime 19) pr ec
  have yes : tables 8 17 19 r=true := by
    by_cases h20:r≤37
    · exact span20 pr (by omega) h20
    by_cases h38:r≤53
    · exact span38 pr (by omega) h38
    by_cases h54:r≤71
    · exact span54 pr (by omega) h54
    by_cases h72:r≤89
    · exact span72 pr (by omega) h72
    by_cases h90:r≤107
    · exact span90 pr (by omega) h90
    by_cases h108:r≤131
    · exact span108 pr (by omega) h108
    by_cases h132:r≤151
    · exact span132 pr (by omega) h132
    by_cases h152:r≤173
    · exact span152 pr (by omega) h152
    by_cases h174:r≤193
    · exact span174 pr (by omega) h174
    by_cases h194:r≤223
    · exact span194 pr (by omega) h194
    by_cases h224:r≤239
    · exact span224 pr (by omega) h224
    by_cases h240:r≤263
    · exact span240 pr (by omega) h240
    by_cases h264:r≤281
    · exact span264 pr (by omega) h264
    by_cases h282:r≤311
    · exact span282 pr (by omega) h282
    by_cases h312:r≤337
    · exact span312 pr (by omega) h312
    exact span338 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=17) (q:=19) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily17x19

end

section

/- Original equality on the bounded prime family (17, 23, r). -/
namespace OMA.TwoFiftySixFamily17x23
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span24 {r : ℕ} (pr : r.Prime) (a : 24≤r) (b : r≤41) : tables 8 17 23 r=true := by
  apply within pr a b <;> decide +kernel
theorem span42 {r : ℕ} (pr : r.Prime) (a : 42≤r) (b : r≤59) : tables 8 17 23 r=true := by
  apply within pr a b <;> decide +kernel
theorem span60 {r : ℕ} (pr : r.Prime) (a : 60≤r) (b : r≤73) : tables 8 17 23 r=true := by
  apply within pr a b <;> decide +kernel
theorem span74 {r : ℕ} (pr : r.Prime) (a : 74≤r) (b : r≤80) : tables 8 17 23 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 23<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*17^a*23^b*r^c)≠(σ 1 (256*17^a*23^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=17) (q:=23) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 17) (by decide : Nat.Prime 23) pr ec
  have yes : tables 8 17 23 r=true := by
    by_cases h24:r≤41
    · exact span24 pr (by omega) h24
    by_cases h42:r≤59
    · exact span42 pr (by omega) h42
    by_cases h60:r≤73
    · exact span60 pr (by omega) h60
    exact span74 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=17) (q:=23) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily17x23

end

section

/- Original equality on the bounded prime family (17, 29, r). -/
namespace OMA.TwoFiftySixFamily17x29
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span30 {r : ℕ} (pr : r.Prime) (a : 30≤r) (b : r≤46) : tables 8 17 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 29<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*17^a*29^b*r^c)≠(σ 1 (256*17^a*29^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=17) (q:=29) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 17) (by decide : Nat.Prime 29) pr ec
  have yes : tables 8 17 29 r=true := by
    exact span30 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=17) (q:=29) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily17x29

end

section

/- Original equality on the bounded prime family (17, 31, r). -/
namespace OMA.TwoFiftySixFamily17x31
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span32 {r : ℕ} (pr : r.Prime) (a : 32≤r) (b : r≤41) : tables 8 17 31 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 31<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*17^a*31^b*r^c)≠(σ 1 (256*17^a*31^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=17) (q:=31) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 17) (by decide : Nat.Prime 31) pr ec
  have yes : tables 8 17 31 r=true := by
    exact span32 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=17) (q:=31) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily17x31

end

section

/- Original equality on the bounded prime family (19, 23, r). -/
namespace OMA.TwoFiftySixFamily19x23
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span24 {r : ℕ} (pr : r.Prime) (a : 24≤r) (b : r≤41) : tables 8 19 23 r=true := by
  apply within pr a b <;> decide +kernel
theorem span42 {r : ℕ} (pr : r.Prime) (a : 42≤r) (b : r≤53) : tables 8 19 23 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 23<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*19^a*23^b*r^c)≠(σ 1 (256*19^a*23^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=19) (q:=23) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 19) (by decide : Nat.Prime 23) pr ec
  have yes : tables 8 19 23 r=true := by
    by_cases h24:r≤41
    · exact span24 pr (by omega) h24
    exact span42 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=19) (q:=23) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily19x23

end

section

/- Original equality on the bounded prime family (19, 29, r). -/
namespace OMA.TwoFiftySixFamily19x29
open OMA.RankThreeShiftedWindow245212 OMA.RankThreePowerFixed245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span30 {r : ℕ} (pr : r.Prime) (a : 30≤r) (b : r≤35) : tables 8 19 29 r=true := by
  apply within pr a b <;> decide +kernel
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 29<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (256*19^a*29^b*r^c)≠(σ 1 (256*19^a*29^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=19) (q:=29) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 19) (by decide : Nat.Prime 29) pr ec
  have yes : tables 8 19 29 r=true := by
    exact span30 pr (by omega) (by omega)
  exact OMA.RankThreePowerFixed245212.original (k:=8) (p:=19) (q:=29) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.TwoFiftySixFamily19x29

end

section

namespace OMA.RankThreeTwoFiftySixLarge245212
open OMA.RankThreeTwoFiftySixSupport245212
open scoped ArithmeticFunction.sigma

theorem vector : OMA.RankThreeAtVector245212.Vector 8 11 := by
  intro p q r a b c pp qp rp least pq qr ap bp cp eqn
  have ec:=cap pp qp rp least pq qr ap eqn
  have mem:=cover pp qp rp least pq qr ec
  simp only [pairs,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact OMA.TwoFiftySixMoving11P13.exclude rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixMoving11P17.exclude rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixMoving11P19.exclude rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixMoving11P23.exclude rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixMoving11P29.exclude rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixMoving11P31.exclude rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixMoving11P37.exclude rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixMoving11P41.exclude rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixMoving11P43.exclude rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily11x47.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily11x53.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily11x59.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily11x61.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily11x67.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily11x71.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily11x73.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily11x79.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily11x83.original rp qr ap bp cp eqn
  · have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 89) rp ec
    have h:r≤91 := by omega
    interval_cases r
    all_goals norm_num at rp
  · exact OMA.TwoFiftySixMoving13P17.exclude rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixMoving13P19.exclude rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixMoving13P23.exclude rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily13x29.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily13x31.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily13x37.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily13x41.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily13x43.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily13x47.original rp qr ap bp cp eqn
  · have num:=integer_cap (by decide : Nat.Prime 13) (by decide : Nat.Prime 53) rp ec
    have h:r≤54 := by omega
    interval_cases r
    all_goals norm_num at rp
  · exact OMA.TwoFiftySixFamily17x19.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily17x23.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily17x29.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily17x31.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily19x23.original rp qr ap bp cp eqn
  · exact OMA.TwoFiftySixFamily19x29.original rp qr ap bp cp eqn
  · have num:=integer_cap (by decide : Nat.Prime 19) (by decide : Nat.Prime 31) rp ec
    have h:r≤33 := by omega
    interval_cases r
    all_goals norm_num at rp

theorem original {n : ℕ} (pos : 0<n) (v2 : n.factorization 2=8)
    (rank : (n.primeFactors.erase 2).card=3) (least : ∀p∈n.primeFactors.erase 2,11≤p) :
    OeisA245212.a n≠(σ 1 n:ℤ) :=
  OMA.RankThreeAtVector245212.original vector pos v2 rank least

end OMA.RankThreeTwoFiftySixLarge245212

end

#print axioms OMA.RankThreeTwoFiftySixLarge245212.original

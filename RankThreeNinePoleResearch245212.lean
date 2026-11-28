import FormalConjectures.OEIS.«245212»


/-! Polynomial prime heights at the dyadic-order-nine (11,101) prefix. -/

section

namespace OMA.CofactorEulerPair245212
def every (l r : ℕ) (f : ℕ→Bool) := (List.range' l (r+1-l)).all f

theorem checked {l r i : ℕ} {f : ℕ→Bool} (yes : every l r f=true)
    (lo : l ≤ i) (hi : i ≤ r) : f i=true :=
  List.all_eq_true.mp yes i (List.mem_range'_1.mpr ⟨lo,by omega⟩)

end OMA.CofactorEulerPair245212

end

section

/- Integer separation at the double Euler near-pole (512,11,101).
Here u,v,t are the lengths of the three odd exponents. -/
namespace OMA.RankThreeNinePole245212
open OMA.CofactorEulerPair245212 (every)
open OMA.CofactorEulerPair245212 (checked)

def gap (u v : ℕ) : ℤ :=
  1024008700*(v:ℤ)+102400870*(u:ℤ)-10240087-87000*(u:ℤ)*(v:ℤ)

def goals : List ℕ := [3,33,93,303,363,1023,3333,9393,11253,36663,103323,1136553]

def goalOk (g : ℕ) := decide (g%10≠3) || goals.contains g
def factorOk (i : ℕ) :=
  decide (1136553000%i≠0) || (goalOk i && goalOk (1136553000/i))

def lineCut (c n : ℤ) := decide (c≠0 ∧ (n%c≠0 ∨ n/c<2))
def both (g i : ℕ) :=
  lineCut (1024008700-87000*(i:ℤ)) ((g:ℤ)+10240087-102400870*(i:ℤ)) &&
  lineCut (102400870-87000*(i:ℤ)) ((g:ℤ)+10240087-1024008700*(i:ℤ))
def noLine (i : ℕ) := goals.all fun g=>both g i

theorem line_sound {c n z : ℤ} (cut : lineCut c n=true) (z2 : 2≤z) : c*z≠n := by
  rintro rfl
  obtain ⟨nz,off|below⟩:=of_decide_eq_true cut
  · exact off (by simp)
  · have : z<2 := by simpa [nz] using below
    omega

theorem factors {g t : ℕ} (hit : g*t=1136553000) (mod : g%10=3)
    (yes : every 1 33714 factorOk=true) : g∈goals := by
  have gp : 0<g := by by_contra! h;interval_cases g;omega
  have tp : 0<t := by by_contra! h;interval_cases t;omega
  have sel {i : ℕ} (ip : 0 < i) (iu : i≤33714) (d : i∣1136553000) :
      goalOk i=true ∧ goalOk (1136553000/i)=true := by
    have cert:=OMA.CofactorEulerPair245212.checked yes ip iu
    simpa [factorOk,Nat.mod_eq_zero_of_dvd d] using cert
  have ok : goalOk g=true := by
    by_cases small : g≤33714
    · exact (sel gp small ⟨t,hit.symm⟩).1
    · have smallT : t≤33714 := by
        by_contra! h
        have big:=Nat.mul_le_mul (show 33715≤g by omega) (show 33715≤t by omega)
        omega
      have val:=(sel tp smallT ⟨g,by rw [mul_comm,hit]⟩).2
      simpa only [←hit,Nat.mul_div_cancel _ tp] using val
  simpa [goalOk,mod] using ok

theorem separated_of_checks {u v t : ℕ} (up : 2≤u) (vp : 2≤v) (tp : 2≤t)
    (aa : every 1 33714 factorOk=true) (bb : every 2 15000 noLine=true) :
    gap u v*(t:ℤ)≠1136553000 := by
  intro hit
  have tp' : (0:ℤ)≤t:=by positivity
  have pos : 0<gap u v := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h tp'
    omega
  let g:=(gap u v).toNat
  have ge : (g:ℤ)=gap u v:=Int.toNat_of_nonneg pos.le
  have natHit : g*t=1136553000:=by exact_mod_cast (ge ▸ hit)
  have mod : g%10=3 := by
    have : (g:ℤ)%10=3 := by
      rw [ge,gap]
      ring_nf
      omega
    exact_mod_cast this
  have gm:=factors natHit mod aa
  have check {i : ℕ} (ip : 2 ≤ i) (iu : i≤15000) : both g i=true :=
    List.all_eq_true.mp (OMA.CofactorEulerPair245212.checked bb ip iu) g gm
  have uv : u≤15000 ∨ v≤15000 := by
    by_contra! pair
    have l : (15000:ℤ)≤u := by exact_mod_cast pair.1.le
    have r : (15000:ℤ)≤v := by exact_mod_cast pair.2.le
    unfold gap at pos
    nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r),l,r,pos]
  unfold gap at ge
  rcases uv with low|low
  · have pair:=check up low
    simp only [both,Bool.and_eq_true] at pair
    have cut:=pair.1
    apply line_sound (z:=(v:ℤ)) cut (by exact_mod_cast vp)
    linarith only [ge]
  · have pair:=check vp low
    simp only [both,Bool.and_eq_true] at pair
    have cut:=pair.2
    apply line_sound (z:=(u:ℤ)) cut (by exact_mod_cast up)
    linarith only [ge]

end OMA.RankThreeNinePole245212

end

section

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

namespace OMA.RankThreePowerCert245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeMiddle245212 (joinEvery)
theorem half {l r : ℕ} {f : ℕ→Bool}
    (left : every l ((l+r)/2) f=true) (right : every ((l+r)/2+1) r f=true) :
    every l r f=true := joinEvery left right

end OMA.RankThreePowerCert245212

end

section

/- No positive integer lengths give an exact pole on the fully rounded
(512,11,101) face, even when the three lengths are unrestricted. -/
namespace OMA.RankThreeNinePole245212
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreePowerCert245212 (half)
set_option maxHeartbeats 6500000
set_option maxRecDepth 65536

private theorem divisors : every 1 33714 factorOk=true := by
  iterate 5 (all_goals apply half)
  all_goals decide +kernel

private theorem grid : every 2 15000 noLine=true := by
  iterate 7 (all_goals apply half)
  all_goals decide +kernel

theorem separated {u v t : ℕ} (up : 2≤u) (vp : 2≤v) (tp : 2≤t) :
    gap u v*(t:ℤ)≠1136553000 := separated_of_checks up vp tp divisors grid

#print axioms separated
end OMA.RankThreeNinePole245212

end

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

/- The squared-denominator integer obstruction in the normalization
of the actual divisor moments. -/
namespace OMA.RankThreeNinePole245212
open OMA.Height245212

def face (a b c : ℕ) : ℚ :=
  9217*xr 11 a*xr 101 b + 1023*yr 11 a*yr 101 b/((c:ℚ)+1)

theorem identity (a b c : ℕ) :
    (10240-face a b c)*(1000000*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1)) =
      (gap (a+1) (b+1):ℚ)*((c:ℚ)+1)-1136553000 := by
  unfold face gap xr yr
  push_cast
  norm_num1
  field_simp
  ring

theorem integer_gap {a b c : ℕ} (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    1 ≤ |10240-face a b c| * (1000000*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1)) := by
  have n:=separated (u:=a+1) (v:=b+1) (t:=c+1) (by omega) (by omega) (by omega)
  have one : (1:ℤ)≤|gap (a+1) (b+1)*((c+1:ℕ):ℤ)-1136553000| := by
    rw [abs_eq_max_neg]
    omega
  have rat : (1:ℚ)≤|(gap (a+1) (b+1):ℚ)*((c:ℚ)+1)-1136553000| := by exact_mod_cast one
  rwa [←identity,abs_mul,abs_of_nonneg (show (0:ℚ)≤1000000*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1) by positivity)] at rat

end OMA.RankThreeNinePole245212

end

section

/- Comparing the true (512,11,101) normalized moments with their
nonresonant limiting face. -/
namespace OMA.RankThreeNinePole245212
open Nat Finset OMA.Height245212 OMA.Smooth245212
open scoped ArithmeticFunction.sigma

theorem norm {r a b c : ℕ} (rp : r.Prime) (qr : 101<r)
    (hit : OeisA245212.a (512*11^a*101^b*r^c)=(σ 1 (512*11^a*101^b*r^c):ℤ)) :
    9217*(X 11 (some a)*X 101 (some b)*X r (some c))+
      1023*(Y 11 (some a)*Y 101 (some b)*Y r (some c))=10240 := by
  let P : Fin 4 → ℕ:=![2,11,101,r]
  let E : Fin 4 → ℕ:=![9,a,b,c]
  have pr (i : Fin 4) : (P i).Prime := by fin_cases i <;> simp [P,rp] <;> decide
  have inj : P.Injective:=by intro i j h;fin_cases i <;> fin_cases j <;> simp_all [P] <;> omega
  have repr : total P E=512*11^a*101^b*r^c := by simp [total,Fin.prod_univ_four,P,E,mul_assoc]
  have good:=normalized_of_eq P pr inj E (repr ▸ hit)
  have x : X 2 (some 9)=9217/5120 := by decide +kernel
  have y : Y 2 (some 9)=1023/5120 := by decide +kernel
  simp [normalized,Fin.prod_univ_four,P,E,x,y] at good
  linarith only [good]

theorem product_bound {x y z X Y Z : ℚ} (yb : |y|≤2) (zb : |z|≤2) (Xb : |X|≤2) (Yb : |Y|≤2) :
    |x*y*z-X*Y*Z|≤4*(|x-X|+|y-Y|+|z-Z|) := by
  have term (a b c : ℚ) (hb : |b|≤2) (hc : |c|≤2) :
      |a*b*c|≤4*|a| := by
    rw [abs_mul,abs_mul]
    calc
      |a| * |b| * |c| ≤ |a| * 2*2 := by gcongr
      _ = _ := by ring
  have eq : x*y*z-X*Y*Z=(x-X)*y*z+(y-Y)*X*z+(z-Z)*X*Y := by ring
  rw [eq]
  linarith only [abs_add_le ((x-X)*y*z+(y-Y)*X*z) ((z-Z)*X*Y),
    abs_add_le ((x-X)*y*z) ((y-Y)*X*z),term (x-X) y z yb zb,term (y-Y) X z Xb zb,term (z-Z) X Y Xb Yb]

theorem terminal {r c : ℕ} (hr : 1<r) :
    |X r (some c)-1|≤1/((r:ℚ)-1) ∧ |Y r (some c)-1/((c:ℚ)+1)|≤1/((r:ℚ)-1) := by
  have rp : (1:ℚ)<r:=by exact_mod_cast hr
  have yp:=y_nonneg hr (some c)
  have yo:=y_one hr (some c)
  have lo : 1/((c:ℚ)+1)≤Y r (some c) := by
    rw [y_avg hr]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa using (single_le_sum (f:=fun i : ℕ=>(r:ℚ)⁻¹^i) (fun i _=>by positivity)
      (show 0∈range (c+1) by simp))
  have hi : Y r (some c)≤yr r c := by
    rw [localY hr]
    linarith only [mul_nonneg (show 0≤(r:ℚ)-1 by linarith) (err_pos hr c).le]
  constructor
  · simp only [X,add_sub_cancel_left,abs_div,abs_of_nonneg (sub_nonneg.mpr yo),
      abs_of_pos (sub_pos.mpr rp)]
    gcongr
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr lo)]
    apply (sub_le_sub_right hi _).trans
    have rp' : (0:ℚ)<(r:ℚ)-1 := by linarith
    have cc : (0:ℚ)<(c:ℚ)+1 := by positivity
    calc
      yr r c - 1/((c:ℚ)+1) = (1/((r:ℚ)-1))/((c:ℚ)+1) := by
        unfold yr; field_simp [rp'.ne',cc.ne'];ring
      _ ≤ 1/((r:ℚ)-1) := div_le_self (by positivity) (by linarith only [show (0:ℚ)≤c by positivity])

private theorem absX {p e : ℕ} (hp : 1<p) (he : 0<e) :
    |X p (some e)|≤2 ∧ |xr p e|≤2 := by
  obtain ⟨one,two⟩:=x_range hp he
  constructor
  · simpa [abs_of_nonneg (x_nonneg hp _)] using two
  · rw [abs_of_nonneg (by linarith : 0≤xr p e)]
    rw [localX hp] at two
    linarith only [two,(err_pos hp e).le]

private theorem absY {p e : ℕ} (hp : 1<p) (he : 0<e) :
    |Y p (some e)|≤2 ∧ |yr p e|≤2 := by
  obtain ⟨lo,hi,_⟩:=y_range hp he
  rw [abs_of_nonneg (y_nonneg hp _),abs_of_nonneg lo]
  constructor <;> linarith only [hi,y_one hp (some e)]

theorem error {r a b c : ℕ} (rp : r.Prime) (qr : 101<r) (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (hit : OeisA245212.a (512*11^a*101^b*r^c)=(σ 1 (512*11^a*101^b*r^c):ℤ)) :
    |10240-face a b c|≤500000*(err 11 a+err 101 b+1/((r:ℚ)-1)) := by
  have bal:=norm rp qr hit
  obtain ⟨xt,yt⟩:=terminal (c:=c) rp.one_lt
  have hp : 1<11 := by decide
  have hq : 1<101 := by decide
  have xx:=product_bound (x:=X 11 (some a)) (Z:=1) (absX hq bp).1 (absX rp.one_lt cp).1
    (absX hp ap).2 (absX hq bp).2
  have yy:=product_bound (x:=Y 11 (some a)) (Z:=1/((c:ℚ)+1)) (absY hq bp).1 (absY rp.one_lt cp).1
    (absY hp ap).2 (absY hq bp).2
  have ex {p e : ℕ} (pr : 1<p) : |X p (some e)-xr p e|=err p e := by
    rw [localX pr,add_sub_cancel_left,abs_of_pos (err_pos pr e)]
  have ey {p e : ℕ} (pr : 1<p) : |Y p (some e)-yr p e|=((p:ℚ)-1)*err p e := by
    rw [localY pr,sub_sub_cancel_left,abs_neg,abs_of_nonneg]
    have pRat : (1:ℚ)≤p := by exact_mod_cast pr.le
    exact mul_nonneg (by linarith) (err_pos pr e).le
  rw [ex hp,ex hq] at xx
  rw [mul_one] at xx
  rw [ey hp,ey hq] at yy
  norm_num1 at xx yy
  let dx:=X 11 (some a)*X 101 (some b)*X r (some c)-xr 11 a*xr 101 b
  let dy:=Y 11 (some a)*Y 101 (some b)*Y r (some c)-yr 11 a*yr 101 b*(1/((c:ℚ)+1))
  have id : 10240-face a b c=9217*dx+1023*dy := by rw [←bal];unfold face dx dy;ring
  rw [id]
  have h:=abs_add_le (9217*dx) (1023*dy)
  rw [abs_mul,abs_mul] at h
  norm_num1 at h
  dsimp only [dx,dy] at h
  dsimp only [dx,dy]
  have rRat : (1:ℚ)<r := by exact_mod_cast rp.one_lt
  nlinarith only [h,xx,yy,xt,yt,(err_pos hp a).le,(err_pos hq b).le,
    one_div_pos.mpr (show (0:ℚ)<(r:ℚ)-1 by linarith)]

end OMA.RankThreeNinePole245212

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

/- Keep the first two prime powers exact, then send only the last prime
to infinity. An actual solution is strictly above that face. -/
namespace OMA.RankThreeNineTrueFace245212
open OMA.Height245212 OMA.Smooth245212
open scoped ArithmeticFunction.sigma

def delta (a b c : ℕ) : ℚ :=
  10240-9217*X 11 (some a)*X 101 (some b)-1023*Y 11 (some a)*Y 101 (some b)/((c:ℚ)+1)

theorem interval {r a b c : ℕ} (rp : r.Prime) (qr : 101<r) (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (hit : OeisA245212.a (512*11^a*101^b*r^c)=(σ 1 (512*11^a*101^b*r^c):ℤ)) :
    0<delta a b c ∧ delta a b c*((r:ℚ)-1)≤40960 := by
  have eq:=OMA.RankThreeNinePole245212.norm rp qr hit
  have hr : (1:ℚ)<r:=by exact_mod_cast rp.one_lt
  have yrLess : Y r (some c)<1 := by simpa [y_avg rp.one_lt] using OMA.Abundance245212.y_strict rp.one_lt cp
  have xrMore : 1<X r (some c) := by unfold X;have:=div_pos (sub_pos.mpr yrLess) (sub_pos.mpr hr);linarith
  have p0 : (0:ℚ)<X 11 (some a) := by rw [localX (by decide)];linarith only [(x_range (by decide : 1<11) ap).1,(err_pos (by decide : 1<11) a).le]
  have q0 : (0:ℚ)<X 101 (some b) := by rw [localX (by decide)];linarith only [(x_range (by decide : 1<101) bp).1,(err_pos (by decide : 1<101) b).le]
  have y0 := y_nonneg (by decide : 1<11) (some a)
  have z0 := y_nonneg (by decide : 1<101) (some b)
  have low : 1/((c:ℚ)+1)≤Y r (some c) := by
    rw [y_avg rp.one_lt];apply div_le_div_of_nonneg_right _ (by positivity)
    simpa using (Finset.single_le_sum (f:=fun i : ℕ=>(r:ℚ)⁻¹^i) (fun i _=>by positivity)
      (show 0∈Finset.range (c+1) by simp))
  have form : delta a b c=9217*(X 11 (some a)*X 101 (some b))*(X r (some c)-1)+
      1023*(Y 11 (some a)*Y 101 (some b))*(Y r (some c)-1/((c:ℚ)+1)) := by unfold delta;rw [←eq];ring
  rw [form]
  constructor
  · have first:=mul_pos (show 0<9217*(X 11 (some a)*X 101 (some b)) by positivity) (sub_pos.mpr xrMore)
    have second:=mul_nonneg (show 0≤1023*(Y 11 (some a)*Y 101 (some b)) by positivity) (sub_nonneg.mpr low)
    linarith
  · obtain ⟨xs,ys⟩:=OMA.RankThreeNinePole245212.terminal (c:=c) rp.one_lt
    rw [abs_of_pos (sub_pos.mpr xrMore)] at xs
    rw [abs_of_nonneg (sub_nonneg.mpr low)] at ys
    have Xs:=(le_div_iff₀ (sub_pos.mpr hr)).mp xs
    have Ys:=(le_div_iff₀ (sub_pos.mpr hr)).mp ys
    have Xpair : X 11 (some a)*X 101 (some b)≤4 := by
      calc
        _ ≤ (2:ℚ)*2 := by gcongr <;> first | exact (x_range (by decide : 1<11) ap).2 | exact (x_range (by decide : 1<101) bp).2
        _ = _ := by norm_num
    have Ypair : Y 11 (some a)*Y 101 (some b)≤1 := by
      calc
        _ ≤ (1:ℚ)*1 := mul_le_mul (y_one (by decide) _) (y_one (by decide) _) z0 (by norm_num)
        _ = _ := by norm_num
    nlinarith only [mul_le_mul_of_nonneg_left Xs (mul_nonneg p0.le q0.le),
                    mul_le_mul_of_nonneg_left Ys (mul_nonneg y0 z0),Xpair,Ypair]

theorem short {a b c : ℕ} (h : a≤5) (cp : 0<c) : 1 ≤ delta a b c := by
  have ylo := y_anti (by decide : 1<11) h
  have Y5 : (1:ℚ)/6 ≤ Y 11 (some 5) := by decide +kernel
  have xle : X 101 (some b)≤101/100 := by unfold X;norm_num1;linarith only [y_nonneg (by decide : 1<101) (some b)]
  have xp:=x_nonneg (by decide : 1<11) (some a)
  have y0:=y_nonneg (by decide : 1<11) (some a)
  have ybound : (Y 11 (some a)*Y 101 (some b))/((c:ℚ)+1)≤Y 11 (some a)/2 := by
    apply (div_le_iff₀ (by positivity : (0:ℚ)<(c:ℚ)+1)).mpr
    have := mul_le_mul_of_nonneg_left (y_one (by decide : 1<101) (some b)) y0
    have c1 : (1:ℚ)≤c:=by exact_mod_cast cp
    nlinarith only [this,mul_le_mul_of_nonneg_left c1 y0]
  have xpEq : X 11 (some a)=1+(1-Y 11 (some a))/10 := by norm_num [X]
  have YL : (1:ℚ)/6 ≤ Y 11 (some a) := Y5.trans ylo
  have b1:=mul_le_mul_of_nonneg_left xle xp
  rw [xpEq] at b1
  unfold delta;rw [xpEq]
  simp only [div_eq_mul_inv] at ybound ⊢
  nlinarith only [b1,ybound,YL]

end OMA.RankThreeNineTrueFace245212

end

section

/- A polynomial bound on the moving prime r for the (11,101) support;
no exponential in the three exponent lengths occurs in the bound. -/
namespace OMA.RankThreeNineTrueFace245212
open OMA.Height245212 OMA.Smooth245212 OMA.PositiveBilinearGap245212
open scoped ArithmeticFunction.sigma

def I (a c : ℕ) := 9217*(c+1)*(110*a+99)-11253000
def J (b c : ℕ) := 9217*(c+1)*(10100*b+9999)-103323000
def K (c : ℕ) := 9217*(c+1)+1023000
def C (a b c : ℕ) : ℤ := OMA.RankThreeNinePole245212.gap (a+1) (b+1)*(c+1)-1136553000

private theorem igap {C : ℤ} {P Q I J K : ℕ}
    (pp : 0<P) (qp : 0<Q) (pos : 0<C*(P:ℤ)*Q-I*P-J*Q-K) :
    (P:ℚ)*Q≤(cost I J K:ℚ)*((C:ℚ)*P*Q-I*P-J*Q-K) := by
  have cp : 0≤C := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg P : (0:ℤ)≤P)) (Nat.cast_nonneg Q : (0:ℤ)≤Q)
    have a : (0:ℤ)≤I*P := by positivity
    have b : (0:ℤ)≤J*Q := by positivity
    omega
  lift C to ℕ using cp
  have hn : I*P+J*Q+K < C*P*Q := by exact_mod_cast (by linarith only [pos] :
    (I:ℤ)*P+J*Q+K < (C:ℤ)*P*Q)
  let G:=C*P*Q-(I*P+J*Q+K)
  have ge : C*P*Q=G+I*P+J*Q+K := by dsimp [G];omega
  have out:=gap (Z:=P) (P:=Q) (by dsimp [G];omega : 0<G) ge
  have gr : (G:ℚ)=(C:ℚ)*P*Q-I*P-J*Q-K := by
    dsimp [G];push_cast [Nat.cast_sub hn.le];ring
  have : (P:ℚ)*Q≤(cost I J K:ℚ)*G := by exact_mod_cast out
  rwa [gr] at this

private theorem iden {a b c : ℕ} (a6 : 6≤a) (bp : 0<b) (cp : 0<c) :
    delta a b c*(1000000*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1))*(11:ℚ)^a*(101:ℚ)^b =
      (C a b c:ℚ)*(11:ℚ)^a*(101:ℚ)^b-(I a c:ℚ)*(11:ℚ)^a-(J b c:ℚ)*(101:ℚ)^b-(K c:ℚ) := by
  have si : 11253000 ≤ 9217*(c+1)*(110*a+99) :=
    (by decide : 11253000 ≤ 9217*2*(110*6+99)).trans (Nat.mul_le_mul (by omega) (by omega))
  have sj : 103323000 ≤ 9217*(c+1)*(10100*b+9999) :=
    (by decide : 103323000 ≤ 9217*2*(10100*1+9999)).trans (Nat.mul_le_mul (by omega) (by omega))
  unfold delta
  rw [localX (by decide : 1<11),localX (by decide : 1<101),
    localY (by decide : 1<11),localY (by decide : 1<101)]
  unfold C OMA.RankThreeNinePole245212.gap I J K xr yr err den
  push_cast [Nat.cast_sub si,Nat.cast_sub sj]
  norm_num1
  field_simp
  ring

theorem prime_bound {r a b c : ℕ} (rp : r.Prime) (qr : 101<r) (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (hit : OeisA245212.a (512*11^a*101^b*r^c)=(σ 1 (512*11^a*101^b*r^c):ℤ)) :
    r-1≤40960000000*(a+1)*(b+1)*(c+1)*cost (I a c) (J b c) (K c) := by
  obtain ⟨positive,upper⟩:=interval rp qr ap bp cp hit
  have hr : (1:ℚ)≤r:=by exact_mod_cast rp.one_le
  have hrr : (0:ℚ)≤(r:ℚ)-1 := by linarith
  by_cases small : a≤5
  · have low:=short (b:=b) small cp
    have sm : r-1≤40960 := by
      have rat : (r:ℚ)-1≤40960 := by nlinarith only [mul_le_mul_of_nonneg_right low hrr,upper]
      exact_mod_cast (by simpa only [Nat.cast_sub rp.one_le,Nat.cast_one] using rat : ((r-1:ℕ):ℚ)≤40960)
    have co : 0<cost (I a c) (J b c) (K c) := by unfold cost;exact pow_pos (Nat.succ_pos _) _
    have z := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 40960≤40960000000 by decide) (show 1≤a+1 by omega)) (show 1≤b+1 by omega)) (show 1≤c+1 by omega)) co
    exact sm.trans (by simpa using z)
  · let l : ℚ := 1000000*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1)
    have id:=iden (by omega : 6≤a) bp cp
    have gi : 0 < (C a b c:ℤ)*(11^a:ℕ)*(101^b:ℕ)-(I a c:ℤ)*(11^a:ℕ)-(J b c:ℤ)*(101^b:ℕ)-(K c:ℤ) := by
      have pos : (0:ℚ)<delta a b c*(1000000*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1))*(11:ℚ)^a*(101:ℚ)^b := by positivity
      rw [id] at pos;exact_mod_cast pos
    have lo:=igap (by positivity) (by positivity) gi
    push_cast at lo
    rw [←id] at lo
    have hcancel : 1≤(cost (I a c) (J b c) (K c):ℚ)*delta a b c*l := by
      apply (mul_le_mul_iff_left₀ (show 0<(11:ℚ)^a*(101:ℚ)^b by positivity)).mp
      simpa only [l,one_mul,mul_assoc] using lo
    have hl : 0≤l:=by dsimp only [l];positivity
    have upper' := mul_le_mul_of_nonneg_left upper (mul_nonneg (Nat.cast_nonneg (cost (I a c) (J b c) (K c)) : (0:ℚ)≤_) hl)
    have lo':=mul_le_mul_of_nonneg_right hcancel hrr
    dsimp only [l] at upper' lo'
    have bound : (r:ℚ)-1≤40960000000*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1)*(cost (I a c) (J b c) (K c):ℚ) := by nlinarith only [upper',lo']
    exact_mod_cast (by simpa only [Nat.cast_sub rp.one_le,Nat.cast_one] using bound :
      ((r-1:ℕ):ℚ)≤40960000000*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1)*(cost (I a c) (J b c) (K c):ℚ))

#print axioms prime_bound
end OMA.RankThreeNineTrueFace245212

end

section

/- Three explicit polynomial alternatives for the remaining near-pole
support at dyadic order nine. -/
namespace OMA.RankThreeNinePole245212
open OMA.Height245212
open scoped ArithmeticFunction.sigma

private theorem budget {U V T P Q R : ℚ}
    (up : 0<U) (vp : 0<V) (tp : 0<T) (pp : 0<P) (qp : 0<Q) (rp : 0<R)
    (h : 1≤500000*(1/(U*100*P)+1/(V*10000*Q)+1/R)*(1000000*U*V*T)) :
    P≤15000000000*V*T ∨ Q≤150000000*U*T ∨ R≤1500000000000*U*V*T := by
  by_contra! large
  have id : 500000*(1/(U*100*P)+1/(V*10000*Q)+1/R)*(1000000*U*V*T) =
      (5000000000*V*T)/P + (50000000*U*T)/Q + (500000000000*U*V*T)/R := by
    field_simp [up.ne',vp.ne',pp.ne',qp.ne',rp.ne'];ring
  rw [id] at h
  have a : (5000000000*V*T)/P < 1/3 := (div_lt_iff₀ pp).2 (by linarith only [large.1])
  have b : (50000000*U*T)/Q < 1/3 := (div_lt_iff₀ qp).2 (by linarith only [large.2.1])
  have c : (500000000000*U*V*T)/R < 1/3 := (div_lt_iff₀ rp).2 (by linarith only [large.2.2])
  linarith only [a,b,c,h]

theorem original {r a b c : ℕ} (rp : r.Prime) (qr : 101<r) (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (hit : OeisA245212.a (512*11^a*101^b*r^c)=(σ 1 (512*11^a*101^b*r^c):ℤ)) :
    11^a ≤ 15000000000*(b+1)*(c+1) ∨ 101^b ≤ 150000000*(a+1)*(c+1) ∨
      r-1 ≤ 1500000000000*(a+1)*(b+1)*(c+1) := by
  have er:=mul_le_mul_of_nonneg_right (error rp qr ap bp cp hit)
    (show (0:ℚ)≤1000000*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1) by positivity)
  have h:=(integer_gap ap bp cp).trans er
  norm_num [err,den] at h
  have rp' : (1:ℚ)<r := by exact_mod_cast rp.one_lt
  have bnd:=budget (U:=(a:ℚ)+1) (V:=(b:ℚ)+1) (T:=(c:ℚ)+1)
    (P:=(11:ℚ)^a) (Q:=(101:ℚ)^b) (R:=(r:ℚ)-1)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by linarith) (by
      simpa [one_div] using h)
  exact_mod_cast (by simpa only [Nat.cast_sub rp.one_le, Nat.cast_one] using bnd :
    (11:ℚ)^a ≤ 15000000000*((b:ℚ)+1)*((c:ℚ)+1) ∨ (101:ℚ)^b ≤ 150000000*((a:ℚ)+1)*((c:ℚ)+1) ∨
    ((r-1 : ℕ):ℚ) ≤ 1500000000000*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1))

#print axioms original
end OMA.RankThreeNinePole245212

end

section



end

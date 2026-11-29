import Mathlib

/-! A three-digit formula for the ordinary complete power sum. A Teichmüller
representative has order dividing p−1 modulo p³. Write its least residue as
x+p*d. Two moments of d give every exponent in the given branch. -/
namespace OMA.TeichMomentsMestrovic
open Finset

private theorem quad {R : Type*} [CommRing R] (x y:R) (hy:y^3=0) (e:ℕ) :
    (x+y)^e=x^e+e*x^(e-1)*y+(e.choose 2:R)*x^(e-2)*y^2 := by
  cases e with
  | zero=>simp
  | succ e=>
    cases e with
    | zero=>simp
    | succ a=>
      induction a with
      | zero=>norm_num [pow_two];ring
      | succ a ih=>
        rw [pow_succ (x+y),ih,Nat.choose_succ_succ (a+2) 1]
        simp only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one,Nat.succ_sub_succ_eq_sub,
          Nat.sub_zero,Nat.cast_ofNat,pow_succ]
        linear_combination ((a+2).choose 2:R)*x^a*hy

private theorem power_mod {R : Type*} [CommRing R] {z:R} {h a b : ℕ}
    (root : z^h=1) (ab : a≡b [MOD h]) : z^a=z^b := by
  have reduce (t : ℕ) : z^t=z^(t%h) := calc
    z^t=z^(t%h+h*(t/h)) := congrArg (z^·) (Nat.mod_add_div t h).symm
    _=_ := by simp [pow_add,pow_mul,root]
  rw [reduce a,reduce b,show a%h=b%h from ab]

private theorem moments {R : Type*} [CommRing R] (z b : R) (h e k : ℕ) (d : ℕ→R)
    (nil : b^3=0) (root : z^h=1) (unit : IsUnit (z^k-1)) (ek : e≡k [MOD h])
    (e2 : 2≤e) (k2 : 2≤k) :
    (∑j∈range h,(z^j-b*d j)^e) =
      -e*b*(∑j∈range h,d j*(z^j)^(k-1)) +
      (e.choose 2:R)*b^2*(∑j∈range h,(d j)^2*(z^j)^(k-2)) := by
  have order (j : ℕ) : (z^j)^h=1 := by rw [←pow_mul,mul_comm,pow_mul,root,one_pow]
  have geom : ∑j∈range h,(z^k)^j=0 := by
    apply unit.mul_left_inj.mp
    rw [zero_mul,geom_sum_mul,order,sub_self]
  have first : ∑j∈range h,(z^j)^e=0 := by
    convert geom using 1
    apply sum_congr rfl
    intro j _
    rw [power_mod (order j) ek,←pow_mul,mul_comm,pow_mul]
  have term (j : ℕ) : (z^j-b*d j)^e = (z^j)^e +
      (-e*b)*(d j*(z^j)^(k-1)) + ((e.choose 2:R)*b^2)*((d j)^2*(z^j)^(k-2)) := by
    rw [sub_eq_add_neg,quad _ _ (by rw [neg_pow,mul_pow,nil];norm_num) e,
      power_mod (order j) (Nat.ModEq.sub_right (by omega : 1≤e) (by omega : 1≤k) ek),
      power_mod (order j) (Nat.ModEq.sub_right e2 k2 ek)]
    ring
  simp only [term,sum_add_distrib,←mul_sum,first,zero_add]

private theorem residues {p g : ℕ} (hp : p.Prime) (unit : IsUnit (g:ZMod p))
    (order : orderOf (g:ZMod p)=p-1) :
    (range (p-1)).image (fun j=>g^j%p)=Ico 1 p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have inj : Set.InjOn (fun j=>g^j%p) ↑(range (p-1)) := by
    intro i hi j hj eq
    apply (pow_injOn_Iio_orderOf (x:=(g:ZMod p)))
    · simpa [order] using hi
    · simpa [order] using hj
    · simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff ..).mpr (show g^i≡g^j [MOD p] from eq)
  apply eq_of_subset_of_card_le _ (by rw [card_image_of_injOn inj,card_range,Nat.card_Ico])
  intro x hx
  obtain ⟨j,_,rfl⟩:=mem_image.mp hx
  refine mem_Ico.mpr ⟨?_,Nat.mod_lt _ hp.pos⟩
  by_contra! z
  have zero : (g:ZMod p)^j=0 := by
    rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  exact (unit.pow j).ne_zero zero

/-- Original complete power sum modulo p³. The three generator hypotheses
are checked by modular powering; no Bernoulli numerators enter the formula. -/
theorem complete {p g k e : ℕ} (hp : p.Prime) (unit : IsUnit (g:ZMod p))
    (order : orderOf (g:ZMod p)=p-1) (root : (g:ZMod (p^3))^(p-1)=1)
    (unitk : IsUnit ((g:ZMod (p^3))^k-1)) (ek : e≡k [MOD p-1])
    (e2 : 2≤e) (k2 : 2≤k) :
    let R := ZMod (p^3)
    let d := fun j : ℕ => ((g^j%(p^3))/p : ℕ)
    (∑i∈Ico 1 p, (i:R)^e) =
      -e*(p:R)*(∑j∈range (p-1),(d j:R)*((g:R)^j)^(k-1)) +
      (e.choose 2:R)*(p:R)^2*(∑j∈range (p-1),(d j:R)^2*((g:R)^j)^(k-2)) := by
  dsimp only
  let _ : Fact p.Prime := ⟨hp⟩
  let s:=p^3
  have pd : p∣s := dvd_pow_self p (by decide : 3≠0)
  have split (j : ℕ) : ((g^j%p:ℕ):ZMod s) = (g:ZMod s)^j-p*((g^j%s)/p:ℕ) := by
    have eq := Nat.mod_add_div (g^j%s) p
    rw [Nat.mod_mod_of_dvd _ pd] at eq
    apply eq_sub_of_add_eq
    simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod,Nat.cast_pow] using congrArg (fun a:ℕ=>(a:ZMod s)) eq
  have inj : Set.InjOn (fun j=>g^j%p) ↑(range (p-1)) := by
    apply (Finset.card_image_iff.mp ?_)
    rw [residues hp unit order,Nat.card_Ico,card_range]
  have nil : (p:ZMod s)^3=0 := by rw [←Nat.cast_pow];exact ZMod.natCast_self s
  rw [←residues hp unit order,sum_image inj]
  simp only [split]
  exact moments (g:ZMod s) p (p-1) e k _ nil root unitk ek e2 k2

#print axioms complete

/-- Raising a primitive root modulo p to p² supplies the generator and unit
hypotheses used above. The numerical implementation uses its three base-p digits. -/
theorem lift {p b k : ℕ} (hp : p.Prime) (unit : IsUnit (b : ZMod p))
    (ord : orderOf (b:ZMod p)=p-1) (kp : 0<k) (kl : k<p-1) :
    let w:=b^(p^2)%(p^3)
    IsUnit (w:ZMod p) ∧ orderOf (w:ZMod p)=p-1 ∧
    (w:ZMod (p^3))^(p-1)=1 ∧ IsUnit ((w:ZMod (p^3))^k-1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let w:=b^(p^2)%(p^3)
  have red : (w:ZMod p)=(b:ZMod p) := calc
    (w:ZMod p) = (b^(p^2):ℕ) := (ZMod.natCast_eq_natCast_iff ..).mpr
      (Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide : 3≠0)))
    _ = (b:ZMod p) := by push_cast;rw [pow_two,pow_mul,ZMod.pow_card,ZMod.pow_card]
  change IsUnit (w:ZMod p) ∧ orderOf (w:ZMod p)=p-1 ∧ _
  refine ⟨red ▸ unit,red ▸ ord,?_,?_⟩
  · rw [ZMod.natCast_mod,Nat.cast_pow,←pow_mul]
    have cop := ((ZMod.isUnit_iff_coprime b p).mp unit).pow_right 3
    have lifted := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.pow_totient cop)
    simpa only [Nat.totient_prime_pow_succ hp,Nat.cast_pow,Nat.cast_one] using lifted
  · change IsUnit ((w:ZMod (p^3))^k-1)
    have wp : 0<w := Nat.pos_of_ne_zero (by
      intro zero
      exact unit.ne_zero (by rw [←red,zero,Nat.cast_zero]))
    have positive : 1≤w^k := Nat.one_le_pow k w wp
    rw [←Nat.cast_pow,←Nat.cast_one,←Nat.cast_sub positive]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<3)).mpr
    intro dv
    have eq := (ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.modEq_iff_dvd' positive).mpr dv)
    push_cast at eq
    rw [red] at eq
    have pk := orderOf_dvd_iff_pow_eq_one.mpr eq.symm
    rw [ord] at pk
    exact (not_le_of_gt kl) (Nat.le_of_dvd kp pk)

#print axioms lift
end OMA.TeichMomentsMestrovic

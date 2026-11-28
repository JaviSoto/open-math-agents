import Mathlib

/-! Prime-power layers of an odd order quotient produce distinct primitive
prime factors even when the base plus one is divisible by that small prime. -/
namespace OMA.Erdos1052PrimePowerOrder
open Nat Finset

private theorem growthFrom {x start k : ℕ} (hx : 2 ≤ x) (positive : 1 ≤ start)
    (initial : start * (x + 1) < x ^ start + 1) (sk : start ≤ k) :
    k * (x + 1) < x ^ k + 1 := by
  induction k, sk using Nat.le_induction with
  | base => exact initial
  | succ k hk ih =>
    rw [pow_succ]
    have hkx : k*(x+1)≤x^k := by omega
    have lower : (k+1)*(x+1) ≤ k*(x+1)*x := by
      calc
        _ ≤ (k*x)*(x+1) :=
          Nat.mul_le_mul_right (x+1) (by nlinarith only [positive,hk, Nat.mul_le_mul_left k hx])
        _ = _ := by ring
    exact lt_add_one_of_le (lower.trans (Nat.mul_le_mul_right x hkx))

private theorem growth {x k:ℕ} (hx:2≤x) (hk:3≤k) (regular:3≤x ∨ 4≤k) :
    k*(x+1)<x^k+1 := by
  rcases regular with bigger|longer
  · apply growthFrom hx (by decide : 1≤3) _ hk
    have square : 9≤x^2 := by nlinarith
    nlinarith only [Nat.mul_le_mul_right x square,bigger,show x^3=x^2*x by ring]
  · apply growthFrom hx (by decide : 1≤4) _ longer
    have square : 4≤x^2 := by nlinarith
    have twice : 2*x≤x^2 := by nlinarith
    nlinarith only [Nat.mul_le_mul_right (x^2) square,twice,hx,show x^4=x^2*x^2 by ring]

theorem prime_lift_general {x ell:ℕ} (hx:2≤x) (ep:ell.Prime) (eo:Odd ell)
    (regular:3≤x ∨ 4≤ell) :
    ∃ z:ℕ,z.Prime ∧ z∣x^ell+1 ∧ ¬z∣x+1 ∧ orderOf (-(x:ZMod z))=ell ∧ ell<z := by
  have oddD : x+1∣x^ell+1 := by simpa using eo.nat_add_dvd_pow_add_pow x 1
  obtain ⟨Q,fac⟩:=oddD
  have el : 3≤ell := by have := ep.two_le;have := Nat.odd_iff.mp eo;omega
  have qbig : ell<Q := by
    by_contra! le
    have b:=growth hx el regular
    rw [fac] at b
    exact b.not_ge (by simpa only [Nat.mul_comm ell (x+1)] using Nat.mul_le_mul_left (x+1) le)
  have qpos : Q≠0 := by omega
  let : Fact ell.Prime := ⟨ep⟩
  have vp : padicValNat ell Q≤1 := by
    by_cases epd : ell ∣ x+1
    · have nx : ¬ell∣x := by
        intro hd
        have sub := Nat.dvd_sub epd hd
        have one : ell∣1 := by simpa using sub
        have := Nat.le_of_dvd one_pos one;omega
      have lte:=padicValNat.pow_add_pow (p:=ell) eo (x:=x) (y:=1) epd nx (n:=ell) eo
      have mul : padicValNat ell ((x+1)*Q)=padicValNat ell (x+1)+padicValNat ell Q :=
        padicValNat.mul (by omega) qpos
      rw [one_pow,fac,mul,padicValNat.self ep.one_lt] at lte
      omega
    · by_contra! yes
      have d : ell∣Q := by
        simpa only [pow_one] using (padicValNat_dvd_iff_le (p:=ell) qpos).mpr (show 1≤padicValNat ell Q by omega)
      have whole : ell∣x^ell+1 := fac ▸ dvd_mul_of_dvd_right d _
      have field := ZMod.pow_card (x:ZMod ell)
      apply epd
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      have e := (ZMod.natCast_eq_zero_iff _ _).mpr whole
      push_cast at e ⊢
      simpa only [field] using e
  have nodouble : ¬ell^2∣Q := fun h=>by
    have above := (padicValNat_dvd_iff_le (p:=ell) qpos).mp h
    omega
  have find : ∃ z:ℕ,z.Prime ∧ z∣Q ∧ z≠ell := by
    by_cases d : ell∣Q
    · obtain ⟨g,hg⟩:=d
      have g1 : 1<g := by
        by_contra! sm
        have := Nat.mul_le_mul_left ell sm
        rw [←hg,mul_one] at this;omega
      obtain ⟨z,zp,zd⟩:=Nat.exists_prime_and_dvd (n:=g) (by omega)
      refine ⟨z,zp,zd.trans (hg ▸ dvd_mul_left g ell),?_⟩
      rintro rfl
      exact nodouble (by rw [hg,pow_two];exact Nat.mul_dvd_mul_left _ zd)
    · obtain ⟨z,zp,zd⟩:=Nat.exists_prime_and_dvd (n:=Q) (by omega)
      exact ⟨z,zp,zd,fun eq=>d (eq ▸ zd)⟩
  obtain ⟨z,zp,zd,ne⟩:=find
  let : Fact z.Prime := ⟨zp⟩
  have whole : z∣x^ell+1 := fac ▸ dvd_mul_of_dvd_right zd _
  have geom : (Q:ℤ)=∑ i∈range ell, (-(x:ℤ))^i := by
    apply mul_right_cancel₀ (show 1+(x:ℤ)≠0 by positivity)
    have sum:=geom_sum_mul_neg (-(x:ℤ)) ell
    rw [eo.neg_pow,sub_neg_eq_add,sub_neg_eq_add] at sum
    have eq : (x:ℤ)^ell+1=(x+1)*Q := by exact_mod_cast fac
    rw [sum];linarith
  have fresh : ¬z∣x+1 := by
    intro old
    have toZ:=congrArg (fun v:ℤ=>(v:ZMod z)) geom
    push_cast at toZ
    have z0 := (ZMod.natCast_eq_zero_iff _ _).mpr zd
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr old
    push_cast at e
    have one : -(x:ZMod z)=1 := by linear_combination -e
    rw [z0,one] at toZ
    have ell0 : (ell:ZMod z)=0 := by simpa using toZ.symm
    exact ne ((Nat.prime_dvd_prime_iff_eq zp ep).mp ((ZMod.natCast_eq_zero_iff _ _).mp ell0))
  have aa := (ZMod.natCast_eq_zero_iff _ _).mpr whole
  push_cast at aa
  have pow1 : (-(x:ZMod z))^ell=1 := by rw [eo.neg_pow];linear_combination -aa
  have sub : -(x:ZMod z)≠1 := by
    intro e; apply fresh;apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast;linear_combination -e
  have order := orderOf_eq_prime pow1 sub
  have nonzero : -(x:ZMod z)≠0 := by intro zz;rw [zz,zero_pow ep.ne_zero] at pow1;exact zero_ne_one pow1
  have div := ZMod.orderOf_dvd_card_sub_one nonzero
  rw [order] at div
  have up := Nat.le_of_dvd (show 0<z-1 by have := zp.two_le;omega) div
  exact ⟨z,zp,whole,fresh,order,by omega⟩

theorem prime_lift {x ell:ℕ} (hx:4≤x) (ep:ell.Prime) (eo:Odd ell) :
    ∃ z:ℕ,z.Prime ∧ z∣x^ell+1 ∧ ¬z∣x+1 ∧ orderOf (-(x:ZMod z))=ell ∧ ell<z :=
  prime_lift_general (by omega) ep eo (Or.inl (by omega))

#print axioms prime_lift_general

theorem tower_general {x ell j : ℕ} (hx:2≤x) (ep:ell.Prime) (eo:Odd ell)
    (positive:0<j) (regular:3≤x ∨ 4≤ell^j) :
    ∃ z:ℕ,z.Prime ∧ z∣x^(ell^j)+1 ∧ ¬z∣x^(ell^(j-1))+1 ∧
      orderOf (-(x:ZMod z))=ell^j ∧ ell^j<z := by
  let k:=ell^(j-1)
  let y:=x^k
  have ke : ell^j=k*ell := by rw [←Nat.sub_add_cancel (by omega : 1≤j),pow_succ]
  have ko : Odd k := eo.pow
  have kpos : 0<k := pow_pos ep.pos _
  have xle : x≤y := Nat.le_pow kpos
  have generic : 3≤y ∨ 4≤ell := by
    by_cases depth : 2≤j
    · have little : 2≤k := ep.two_le.trans (Nat.le_pow (show 0<j-1 by omega))
      have e : x^2≤x^k := Nat.pow_le_pow_right (by omega) little
      have xx : 3≤x^2 := by nlinarith
      exact Or.inl (xx.trans e)
    · have one : j=1 := by omega
      rw [one,pow_one] at regular
      exact regular.imp (fun le=>le.trans xle) id
  obtain ⟨z,zp,whole,fresh,ord,_⟩:=prime_lift_general (hx.trans xle) ep eo generic
  let : Fact z.Prime := ⟨zp⟩
  have lifted : (-(x:ZMod z))^k=-(y:ZMod z) := by rw [ko.neg_pow]; simp [y,Nat.cast_pow]
  have yes : (-(x:ZMod z))^(ell^j)=1 := by rw [ke,pow_mul,lifted,←ord,pow_orderOf_eq_one]
  have no : (-(x:ZMod z))^k≠1 := by
    rw [lifted];intro e;apply fresh;apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast;linear_combination -e
  obtain ⟨t,tj,tw⟩:=(Nat.dvd_prime_pow ep).mp (orderOf_dvd_of_pow_eq_one yes)
  have tEq : t=j := by
    by_contra ne
    have d : orderOf (-(x:ZMod z))∣k := by rw [tw];exact pow_dvd_pow _ (by omega)
    exact no (orderOf_dvd_iff_pow_eq_one.mp d)
  have exactOrder : orderOf (-(x:ZMod z))=ell^j := by simpa [tEq] using tw
  have nz : -(x:ZMod z)≠0 := by intro h;rw [h,zero_pow (pow_ne_zero _ ep.ne_zero)] at yes;exact zero_ne_one yes
  have size:=ZMod.orderOf_dvd_card_sub_one nz
  rw [exactOrder] at size
  have le:=Nat.le_of_dvd (by have := zp.two_le;omega : 0<z-1) size
  exact ⟨z,zp,by rw [ke,pow_mul];exact whole,fresh,exactOrder,by omega⟩

theorem tower {x ell j : ℕ} (hx:2≤x) (ep:ell.Prime) (eo:Odd ell) (deep:2≤j) :
    ∃ z:ℕ,z.Prime ∧ z∣x^(ell^j)+1 ∧ ¬z∣x^(ell^(j-1))+1 ∧
      orderOf (-(x:ZMod z))=ell^j ∧ ell^j<z := by
  have ell4 : 4≤ell^2 := by nlinarith only [ep.two_le]
  exact tower_general hx ep eo (by omega)
    (Or.inr (ell4.trans (Nat.pow_le_pow_right ep.pos deep)))

theorem companion_general {a c d ell j : ℕ} {S:Finset ℕ} (cp:0<c) (dp:0<d) (da:d∣a)
    (odd:Odd (a/d)) (support:∀ p∈S,p.Prime) (balance:2^a+1∣c*∏ p∈S,p)
    (ep:ell.Prime) (eo:Odd ell) (positive:0<j) (regular:3≤2^d ∨ 4≤ell^j)
    (large:c≤ell^j) (factor:ell^j∣a/d) :
    ∃ z∈S, z∣2^a+1 ∧ orderOf (-(2^d:ZMod z))=ell^j ∧ ell^j<z := by
  obtain ⟨t,mul⟩:=factor
  have oddT : Odd t := odd.of_dvd_nat (mul ▸ dvd_mul_left t (ell^j))
  have eq : a=(d*ell^j)*t := by rw [←Nat.mul_div_cancel' da,mul,mul_assoc]
  obtain ⟨z,zp,div,_,order,huge⟩:=tower_general (Nat.le_pow dp) ep eo positive regular
  have expand : (2^d)^(ell^j)+1∣2^a+1 := by
    rw [eq,pow_mul,pow_mul]
    simpa only [one_pow] using oddT.nat_add_dvd_pow_add_pow ((2^d)^(ell^j)) 1
  have seed:=div.trans expand
  have sc : ¬z∣c := fun h=>(Nat.le_of_dvd cp h).not_gt (large.trans_lt huge)
  have prod := (zp.dvd_mul.mp (seed.trans balance)).resolve_left sc
  obtain ⟨p,sp,hp⟩:=(Prime.dvd_finsetProd_iff zp.prime _).mp prod
  have same: z=p := (Nat.prime_dvd_prime_iff_eq zp (support p sp)).mp hp
  exact ⟨z,same ▸ sp,seed,by simpa using order,huge⟩

theorem companion {a c d ell j : ℕ} {S:Finset ℕ} (cp:0<c) (dp:0<d) (da:d∣a)
    (odd:Odd (a/d)) (support:∀ p∈S,p.Prime) (balance:2^a+1∣c*∏ p∈S,p)
    (ep:ell.Prime) (eo:Odd ell) (deep:2≤j) (large:c≤ell^j) (factor:ell^j∣a/d) :
    ∃ z∈S, z∣2^a+1 ∧ orderOf (-(2^d:ZMod z))=ell^j ∧ ell^j<z := by
  have ell4 : 4≤ell^2 := by nlinarith only [ep.two_le]
  exact companion_general cp dp da odd support balance ep eo (by omega)
    (Or.inr (ell4.trans (Nat.pow_le_pow_right ep.pos deep))) large factor

#print axioms tower
#print axioms companion
#print axioms companion_general
end OMA.Erdos1052PrimePowerOrder

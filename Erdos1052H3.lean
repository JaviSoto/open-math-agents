import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Exact modular powers in logarithmically many squarings, with a kernel
proof. Avoid constructing the enormous integer power just to reduce it. -/
namespace OMA.E1052H3.KernelModPower1052

def residue (m b : ℕ) (e : ℕ) : ℕ :=
  if h : e=0 then 1%m else
    let r:=residue m b (e/2)
    (r*r*(if e%2=0 then 1 else b))%m
termination_by e
decreasing_by omega

theorem correct (m b e : ℕ) : residue m b e=b^e%m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases z : e=0
    · subst e; simp [residue]
    have half:=ih (e/2) (by omega)
    have bit : (if e%2=0 then 1 else b)=b^(e%2) := by
      by_cases zero:e%2=0
      · simp [zero]
      · simp [show e%2=1 by omega]
    rw [residue,dif_neg z,bit,half]
    conv_rhs => rw [show e=e/2+e/2+e%2 by omega,pow_add,pow_add]
    have congr : b^(e/2)%m ≡ b^(e/2) [MOD m] := Nat.mod_modEq ..
    exact (congr.mul congr).mul (Nat.ModEq.refl _)

end OMA.E1052H3.KernelModPower1052

/-! Squarefree component obstruction in the odd two-exponent, 3^5 branch
of the unitary-divisor equation. -/
namespace OMA.E1052H3.Erdos1052OddSeedObstructions
open Nat Finset OMA.E1052H3.KernelModPower1052

structure Balance (a : ℕ) (P : Finset ℕ) : Prop where
  prime : ∀ p∈P, p.Prime ∧ 5≤p
  equation : (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p)

private theorem cancel_prefix {r v a z : ℕ} (hr : r.Prime) (large : 5≤r)
    (dvd : r^v ∣ 2^(a+1)*243*z) : r^v∣z := by
  have cp : (r^v).Coprime (2^(a+1)*243) := by
    have c2 := (((coprime_primes hr prime_two).mpr (by omega)).pow_left v).pow_right (a+1)
    have c3 := (((coprime_primes hr prime_three).mpr (by omega)).pow_left v).pow_right 5
    exact c2.mul_right c3
  exact cp.dvd_of_dvd_mul_left dvd

private theorem product_squarefree {a : ℕ} {P : Finset ℕ} (ok : Balance a P) :
    Squarefree (∏ p ∈ P, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq ne
    change IsRelPrime p q
    intro d dp dq
    have cop := (coprime_primes (ok.prime p hp).1 (ok.prime q hq).1).mpr ne
    change Nat.gcd p q=1 at cop
    have hd := Nat.dvd_gcd dp dq
    rw [cop] at hd
    exact Nat.isUnit_iff.mpr (Nat.dvd_one.mp hd)
  · intro p hp
    exact (ok.prime p hp).1.squarefree

private theorem no_square {a r : ℕ} {P : Finset ℕ} (ok : Balance a P) (hr : r.Prime) (large : 5≤r)
    (dvd : r^2∣(2^a+1)*244*(∏ p ∈ P, (p+1))) : False := by
  rw [ok.equation] at dvd
  have base := cancel_prefix hr large dvd
  have one : IsUnit r := product_squarefree ok r (by simpa [pow_two] using base)
  exact hr.ne_one (Nat.isUnit_iff.mp one)

private theorem in_support {a r : ℕ} {P : Finset ℕ} (ok : Balance a P) (hr : r.Prime) (large : 5≤r)
    (dvd : r∣(2^a+1)*244*(∏ p ∈ P, (p+1))) : r∈P := by
  rw [ok.equation] at dvd
  have base : r∣∏ p ∈ P,p := by
    simpa only [pow_one] using cancel_prefix (v:=1) hr large (by simpa [pow_one] using dvd)
  obtain ⟨p,hp,rp⟩ := ((Nat.prime_iff.mp hr).dvd_finsetProd_iff id).mp base
  rwa [(prime_dvd_prime_iff_eq hr (ok.prime p hp).1).mp rp]

theorem seed_lift {a d r : ℕ} (od : Odd a) (da : d∣a) (initial : r∣2^d+1) : r∣2^a+1 := by
  obtain ⟨k,hk⟩ := da
  have odd_k : Odd k := (Nat.odd_mul.mp (hk ▸ od)).2
  have lift : 2^d+1∣2^a+1 := by
    rw [hk,pow_mul]
    simpa only [one_pow] using odd_k.nat_add_dvd_pow_add_pow (2^d) 1
  exact initial.trans lift

theorem seed_of_dvd {a d r : ℕ} {P : Finset ℕ} (ok : Balance a P) (od : Odd a) (da : d∣a)
    (hr : r.Prime) (large : 5≤r) (initial : r∣2^d+1) : r∈P :=
  in_support ok hr large (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (seed_lift od da initial) _) _)

theorem seed {a d r : ℕ} {P : Finset ℕ} (ok : Balance a P) (od : Odd a) (da : d∣a)
    (hr : r.Prime) (large : 5≤r) (cert : residue r 2 d=r-1) : r∈P := by
  apply seed_of_dvd ok od da hr large
  rw [correct] at cert
  apply dvd_of_mod_eq_zero
  rw [Nat.add_mod,cert]
  have id : r-1+1%r=r := by simp [Nat.mod_eq_of_lt hr.one_lt];omega
  rw [id,Nat.mod_self]

theorem child {a p r : ℕ} {P : Finset ℕ} (ok : Balance a P) (hp : p∈P)
    (hr : r.Prime) (large : 5≤r) (dvd : r∣p+1) : r∈P :=
  in_support ok hr large (dvd_mul_of_dvd_right (dvd.trans (dvd_prod_of_mem (·+1) hp)) _)

private theorem two_factors {p q u v : ℕ} {P : Finset ℕ} (hp : p∈P) (hq : q∈P)
    (ne : p≠q) (left : u∣p+1) (right : v∣q+1) : u*v∣∏ t∈P,(t+1) := by
  have qmem : q∈P.erase p := mem_erase.mpr ⟨ne.symm,hq⟩
  have pr := dvd_prod_of_mem (·+1) qmem
  rw [←prod_erase_mul _ (·+1) hp,Nat.mul_comm u v]
  exact Nat.mul_dvd_mul (right.trans pr) left

theorem duplicate {a p q r : ℕ} {P : Finset ℕ} (ok : Balance a P) (hp : p∈P) (hq : q∈P)
    (ne : p≠q) (hr : r.Prime) (large : 5≤r) (left : r∣p+1) (right : r∣q+1) : False :=
  no_square ok hr large (dvd_mul_of_dvd_right (by simpa [pow_two] using two_factors hp hq ne left right) _)

theorem six_threes_impossible {a : ℕ} {P : Finset ℕ} (ok : Balance a P)
    (total : 3^6∣(2^a+1)*244*(∏ p∈P,(p+1))) : False := by
  rw [ok.equation] at total
  have simpProd : 2^(a+1)*243*(∏ p∈P,p)=3^5*(2^(a+1)*(∏ p∈P,p)) := by
    rw [show 243=3^5 by decide]
    ac_rfl
  rw [simpProd,show (3:ℕ)^6=3^5*3 by decide] at total
  have h := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3^5) total
  rcases (prime_three.dvd_mul).mp h with h2|hprod
  · exact (by decide : ¬3∣2) (prime_three.dvd_of_dvd_pow h2)
  · obtain ⟨p,hp,d⟩ := ((Nat.prime_iff.mp prime_three).dvd_finsetProd_iff id).mp hprod
    obtain ⟨pr,ge⟩ := ok.prime p hp
    have e := (prime_dvd_prime_iff_eq prime_three pr).mp d
    omega

theorem term_square {a p r : ℕ} {P : Finset ℕ} (ok : Balance a P) (hp : p∈P)
    (hr : r.Prime) (large : 5≤r) (dvd : r^2∣p+1) : False :=
  no_square ok hr large (dvd_mul_of_dvd_right (dvd.trans (dvd_prod_of_mem (·+1) hp)) _)

theorem core {a : ℕ} {P : Finset ℕ} (ok : Balance a P) : 61∈P :=
  in_support ok (by norm_num) (by decide)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 61∣244) _) _)

theorem excludes_263 {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (od : Odd a) : ¬263∣a := by
  intro div
  have h := seed ok od div (by norm_num : Nat.Prime 1579) (by decide) (by decide +kernel)
  have q := child ok h (by norm_num : Nat.Prime 79) (by decide) (by decide)
  exact duplicate ok h q (by decide) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide)

theorem excludes_283 {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (od : Odd a) : ¬283∣a := by
  intro div
  have h := seed ok od div (by norm_num : Nat.Prime 1699) (by decide) (by decide +kernel)
  exact term_square ok h (by decide : Nat.Prime 5) (by decide) (by decide)

theorem excludes_293 {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (od : Odd a) : ¬293∣a := by
  intro div
  have h := seed ok od div (by norm_num : Nat.Prime 587) (by decide) (by decide +kernel)
  exact term_square ok h (by decide : Nat.Prime 7) (by decide) (by decide)

theorem excludes_337 {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (od : Odd a) : ¬337∣a := by
  intro div
  have h := seed ok od div (by norm_num : Nat.Prime 21569) (by decide) (by decide +kernel)
  have q := child ok h (by norm_num : Nat.Prime 719) (by decide) (by decide)
  exact duplicate ok h q (by decide) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide)

theorem excludes_367 {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (od : Odd a) : ¬367∣a := by
  intro div
  have h := seed ok od div (by norm_num : Nat.Prime 19819) (by decide) (by decide +kernel)
  have q := seed ok od div (by norm_num : Nat.Prime 2203) (by decide) (by decide +kernel)
  have t := child ok q (by norm_num : Nat.Prime 19) (by decide) (by decide)
  exact duplicate ok h t (by decide) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide)

theorem excludes_397 {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (od : Odd a) : ¬397∣a := by
  intro div
  have h := seed ok od div (by norm_num : Nat.Prime 13499) (by decide) (by decide +kernel)
  exact term_square ok h (by decide : Nat.Prime 5) (by decide) (by decide)

theorem excludes_443 {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (od : Odd a) : ¬443∣a := by
  intro div
  have h := seed ok od div (by norm_num : Nat.Prime 48731) (by decide) (by decide +kernel)
  exact duplicate ok (core ok) h (by decide) (by decide : Nat.Prime 31) (by decide) (by decide) (by decide)

theorem excludes_449 {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (od : Odd a) : ¬449∣a := by
  intro div
  have h := seed ok od div (by norm_num : Nat.Prime 194867) (by decide) (by decide +kernel)
  have q := seed ok od div (by norm_num : Nat.Prime 4332851) (by decide) (by decide +kernel)
  have z := two_factors h q (by decide) (by decide : 3^2∣194867+1) (by decide : 3^4∣4332851+1)
  have dv : (3:ℕ)^6∣∏ p∈P,(p+1) := by simpa only [←pow_add] using z
  exact six_threes_impossible ok (dvd_mul_of_dvd_right dv _)

end OMA.E1052H3.Erdos1052OddSeedObstructions

/-! Every prime-power layer of a two-exponent factor congruent to 2 mod 3
forces a different simple component that contributes a factor of three. -/
namespace OMA.E1052H3.Erdos1052ThreeAdicLayers
open Nat Finset
open OMA.E1052H3.Erdos1052OddSeedObstructions

private theorem factor_two_mod_three {N : ℕ} (re : N%3=2) :
    ∃ p : ℕ, p.Prime ∧ p∣N ∧ p%3=2 := by
  by_contra! no
  have n0 : N≠0 := by omega
  have eq := congrArg (fun v : ℕ => (v:ZMod 3)) (prod_primeFactors_pow_factorization n0)
  push_cast at eq
  have each (p : ℕ) (hp : p∈N.primeFactors) : (p:ZMod 3)^N.factorization p=1 := by
    obtain ⟨pp,dvd,_⟩ := mem_primeFactors.mp hp
    have poss := no p pp dvd
    have skip : p%3≠0 := by
      intro zero
      have d := (dvd_of_mod_eq_zero zero).trans dvd
      have congr := Nat.mod_eq_zero_of_dvd d
      omega
    have rem : p%3=1 := by omega
    have pc : (p:ZMod 3)=1 := by
      rw [←ZMod.natCast_mod p 3,rem,Nat.cast_one]
    rw [pc,one_pow]
  rw [Finset.prod_congr rfl each] at eq
  have val := congrArg ZMod.val eq
  have impossible : (2:ℕ)=1 := by
    simpa only [Finset.prod_const_one,ZMod.val_natCast,re,ZMod.val_one] using val
  omega

private theorem primitive {r j : ℕ} (rp : r.Prime) (odd : Odd r) (large : 5≤r)
    (r3 : r%3=2) (pos : 0<j) :
    ∃ q : ℕ, q.Prime ∧ 5≤q ∧ q%3=2 ∧ q∣2^(r^j)+1 ∧ orderOf (-(2:ZMod q))=r^j := by
  let k := r^(j-1)
  let x := 2^k
  have ke : r^j=k*r := by rw [←Nat.sub_add_cancel (by omega : 1≤j),pow_succ]
  have ko : Odd k := odd.pow
  have ordLift : x+1∣x^r+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow x 1
  obtain ⟨Q,fac⟩ := ordLift
  have geom : (Q:ℤ)=∑ i∈range r, (-(x:ℤ))^i := by
    apply mul_right_cancel₀ (show 1+(x:ℤ)≠0 by positivity)
    have sum := geom_sum_mul_neg (-(x:ℤ)) r
    rw [odd.neg_pow,sub_neg_eq_add,sub_neg_eq_add] at sum
    have eq : (x:ℤ)^r+1=(x+1)*Q := by exact_mod_cast fac
    rw [sum]
    linarith
  have x3 : (x:ZMod 3)=-1 := by
    dsimp [x]
    rw [Nat.cast_pow]
    change (2:ZMod 3)^k=-1
    rw [show (2:ZMod 3)=-1 by decide,ko.neg_pow,one_pow]
  have Q3 : Q%3=2 := by
    have mod3 := congrArg (fun v : ℤ => (v:ZMod 3)) geom
    push_cast at mod3
    rw [x3,neg_neg] at mod3
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_one] at mod3
    have vals := congrArg ZMod.val mod3
    simpa only [ZMod.val_natCast,r3] using vals
  obtain ⟨q,qp,dq,modq⟩ := factor_two_mod_three Q3
  have facall : q∣x^r+1 := fac ▸ dvd_mul_of_dvd_right dq _
  have whole : q∣2^(r^j)+1 := by rw [ke,pow_mul];exact facall
  have qlarge : 5≤q := by
    have q2 : q≠2 := by
      intro same
      subst q
      have even : Even (2^(r^j)+1) := even_iff_two_dvd.mpr whole
      have modpow := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (pow_ne_zero j rp.ne_zero))
      have par : (2^(r^j)+1)%2=1 := by
        rw [Nat.add_mod,modpow]
      exact (by omega : ¬(2^(r^j)+1)%2=0) (Nat.even_iff.mp even)
    have two := qp.two_le
    omega
  have fresh : ¬q∣x+1 := by
    intro h
    have modq' := congrArg (fun v : ℤ => (v:ZMod q)) geom
    push_cast at modq'
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dq
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at e
    have one : -(x:ZMod q)=1 := by linear_combination -e
    rw [zero,one] at modq'
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_one] at modq'
    have qr := (prime_dvd_prime_iff_eq qp rp).mp ((ZMod.natCast_eq_zero_iff _ _).mp modq'.symm)
    subst q
    let : Fact r.Prime := ⟨rp⟩
    have fixed (s : ℕ) : (2:ZMod r)^(r^s)=2 := by
      induction s with
      | zero => simp
      | succ s ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
    have xx : (x:ZMod r)=2 := by simpa only [x,k,Nat.cast_pow,Nat.cast_ofNat] using fixed (j-1)
    rw [xx] at one
    have z3 : (3:ZMod r)=0 := by linear_combination -one
    have d := (ZMod.natCast_eq_zero_iff 3 r).mp z3
    have le := Nat.le_of_dvd (by decide : 0<3) d
    omega
  let : Fact q.Prime := ⟨qp⟩
  have yes : (-(2:ZMod q))^(r^j)=1 := by
    rw [(odd.pow : Odd (r^j)).neg_pow]
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr whole
    push_cast at z
    linear_combination -z
  have nope : (-(2:ZMod q))^k≠1 := by
    intro e
    rw [ko.neg_pow] at e
    apply fresh
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [x]
    push_cast
    linear_combination -e
  obtain ⟨t,tj,te⟩ := (Nat.dvd_prime_pow rp).mp (orderOf_dvd_of_pow_eq_one yes)
  have teq : t=j := by
    by_contra ne
    have order : orderOf (-(2:ZMod q))∣k := by
      rw [te]
      exact pow_dvd_pow _ (by omega)
    exact nope (orderOf_dvd_iff_pow_eq_one.mp order)
  exact ⟨q,qp,qlarge,modq,whole,by simpa [teq] using te⟩

private theorem threes_budget {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a) :
    (P.filter fun q=>q%3=2).card+a.factorization 3≤4 := by
  let Z := P.filter fun q=>q%3=2
  let : Fact (Nat.Prime 3) := ⟨prime_three⟩
  change Z.card+a.factorization 3≤4
  have basic := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (n:=a)
    (by decide : Odd 3) (by decide : 3∣2+1) (by decide : ¬3∣2) odd
  rw [one_pow,padicValNat.self prime_three.one_lt] at basic
  change padicValNat 3 (2^a+1)=1+padicValNat 3 a at basic
  rw [←Nat.factorization_def a prime_three] at basic
  have d : 3^(1+a.factorization 3)∣2^a+1 :=
    (padicValNat_dvd_iff_le (p:=3) (by positivity : 2^a+1≠0)).mpr (by omega)
  have comp : (∏ q∈Z,(3:ℕ))∣∏ q∈Z,(q+1) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun q hq => dvd_of_mod_eq_zero (by
      have r := (mem_filter.mp hq).2
      omega)
  have exposed : 3^Z.card∣∏ q∈P,(q+1) :=
    (by simpa only [Finset.prod_const] using comp :
      3^Z.card∣∏ q∈Z,(q+1)).trans (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset ..))
  have all := Nat.mul_dvd_mul (dvd_mul_of_dvd_left d 244) exposed
  rw [←pow_add] at all
  by_contra! many
  exact six_threes_impossible ok ((pow_dvd_pow 3 (by omega)).trans all)

theorem layer_places {a : ℕ} {P excluded : Finset ℕ} (ok : Balance a P) (odd : Odd a)
    (avoid : ∀ p∈excluded, ¬p∣2^a+1) :
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)≤
      ((P.filter fun p=>p%3=2) \ excluded).card := by
  let R := a.primeFactors.filter (fun p=>p%3=2)
  let Z := (P.filter fun p=>p%3=2) \ excluded
  let D := R.sigma (fun r=>Icc 1 (a.factorization r))
  have a0 : a≠0 := by obtain ⟨s,hs⟩ := odd;omega
  have data {x : Σ (_ : ℕ), ℕ} (mem : x∈D) :
      x.1.Prime ∧ Odd x.1 ∧ 5≤x.1 ∧ x.1%3=2 ∧ 0<x.2 ∧ x.1^x.2∣a := by
    obtain ⟨hr,hj⟩ := mem_sigma.mp mem
    obtain ⟨r,modr⟩ := mem_filter.mp hr
    obtain ⟨pr,div,_⟩ := mem_primeFactors.mp r
    have od : Odd x.1 := odd.of_dvd_nat div
    have large : 5≤x.1 := by have := pr.two_le;have := Nat.odd_iff.mp od;omega
    exact ⟨pr,od,large,modr,(mem_Icc.mp hj).1,(pr.pow_dvd_iff_le_factorization a0).mpr (mem_Icc.mp hj).2⟩
  have supply (x : Σ (_ : ℕ), ℕ) (mem : x∈D) :
      ∃ q∈Z, orderOf (-(2:ZMod q))=x.1^x.2 := by
    obtain ⟨pr,od,lr,rm,jp,div⟩ := data mem
    obtain ⟨q,qp,lq,qm,seed_dvd,ord⟩ := primitive pr od lr rm jp
    have skip : q∉excluded := fun h => (avoid q h) (seed_lift odd div seed_dvd)
    exact ⟨q,mem_sdiff.mpr ⟨mem_filter.mpr ⟨seed_of_dvd ok odd div qp lq seed_dvd,qm⟩,skip⟩,ord⟩
  let q (x : Σ (_ : ℕ), ℕ) := if h:x∈D then Classical.choose (supply x h) else 0
  have specs (x : Σ (_ : ℕ), ℕ) (mem : x∈D) :
      q x∈Z ∧ orderOf (-(2:ZMod (q x)))=x.1^x.2 := by
    have same : q x=Classical.choose (supply x mem) := by simp only [q,dif_pos mem]
    rw [same]
    exact Classical.choose_spec (supply x mem)
  have inj : Set.InjOn q D := by
    rintro ⟨r,i⟩ hx ⟨s,j⟩ hy eq
    have rp := (data hx).1
    have sp := (data hy).1
    have ip := (data hx).2.2.2.2.1
    have h := (specs _ hx).2
    rw [eq,(specs _ hy).2] at h
    change s^j=r^i at h
    have rd : r∣s^j := h ▸ dvd_pow_self r ip.ne'
    have rs := (prime_dvd_prime_iff_eq rp sp).mp (rp.dvd_of_dvd_pow rd)
    change r=s at rs
    subst s
    have ex : j=i := (pow_right_injective₀ rp.pos rp.ne_one) h
    subst j
    rfl
  have cards : D.card≤Z.card := Finset.card_le_card_of_injOn q (fun x hx => (specs x hx).1) inj
  have sum_card : D.card=∑ r∈R,a.factorization r := by
    simp only [D,Finset.card_sigma,Nat.card_Icc,Nat.add_sub_cancel]
  rw [sum_card] at cards
  exact cards

theorem layer_budget {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a) :
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)+a.factorization 3≤4 := by
  have count := layer_places (excluded:=∅) ok odd (by simp)
  rw [Finset.sdiff_empty] at count
  exact (Nat.add_le_add_right count _).trans (threes_budget ok odd)

private theorem five_not_seed {a : ℕ} (odd : Odd a) : ¬5∣2^a+1 := by
  rintro h
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at zero
  have minus : (2:ZMod 5)^a=-1 := by linear_combination zero
  obtain ⟨k,hk⟩ := odd
  rw [hk,pow_add,pow_mul,show (2:ZMod 5)^2=-1 by decide,pow_one] at minus
  rcases Nat.even_or_odd k with ev|od
  · rw [ev.neg_pow,one_pow,one_mul] at minus
    exact (by decide : (2:ZMod 5)≠-1) minus
  · rw [od.neg_pow,one_pow] at minus
    exact (by decide : (-1:ZMod 5)*2≠-1) minus

/-- Nine forces the simple prime 5. Its contribution of 3 is additional
to every primary seed layer, because 5 cannot divide the two-component. -/
theorem layer_budget_at_nine {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a) (nine : 9∣a) :
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)+a.factorization 3≤3 := by
  have x := seed_of_dvd ok odd nine (by decide : Nat.Prime 19) (by decide) (by decide +kernel)
  have five := child ok x (by decide : Nat.Prime 5) (by decide) (by decide)
  let Z := P.filter fun p=>p%3=2
  have add5 : 5∈Z := mem_filter.mpr ⟨five,by decide⟩
  have count := layer_places (excluded:={5}) ok odd fun p hp => by
    rw [mem_singleton.mp hp]
    exact five_not_seed odd
  have other : (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)≤(Z.erase 5).card := by
    simpa only [Z,Finset.sdiff_singleton_eq_erase] using count
  have use := threes_budget ok odd
  change Z.card+a.factorization 3≤4 at use
  have give := Finset.card_erase_add_one add5
  omega

end OMA.E1052H3.Erdos1052ThreeAdicLayers

/-! Translate the checked odd-exponent obstructions back to the original
unitary-perfect condition. -/
namespace OMA.E1052H3.Erdos1052OddSeedOriginal
open Nat Finset OMA.E1052H3.Erdos1052OddSeedObstructions
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul sum_udiv_of_isUnitaryPerfect)

private theorem balance {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd_two : Odd (padicValNat 2 n)) :
    Balance (padicValNat 2 n) ((n.primeFactors.erase 2).erase 3) := by
  let P := (n.primeFactors.erase 2).erase 3
  let a := padicValNat 2 n
  have hn := (sum_udiv_of_isUnitaryPerfect perfect).1.ne'
  have h2val : n.factorization 2=a := Nat.factorization_def n prime_two
  have a1 : 1≤a := by obtain ⟨k,h⟩ := odd_two; change a=2*k+1 at h; omega
  have h2 : 2∈n.primeFactors :=
    mem_primeFactors.mpr ⟨prime_two,(prime_two.dvd_iff_one_le_factorization hn).mpr (by rw [h2val]; exact a1),hn⟩
  have h3 : 3∈n.primeFactors := mem_primeFactors.mpr ⟨prime_three,
    (prime_three.dvd_iff_one_le_factorization hn).mpr (by rw [c3];decide),hn⟩
  have h3' : 3∈n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,h3⟩
  have props (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p∣n := by
    have t := mem_erase.mp hp
    have u := mem_erase.mp t.2
    obtain ⟨hp,hd,_⟩ := mem_primeFactors.mp u.2
    exact ⟨hp,u.1,t.1,hd⟩
  have un (p : ℕ) (hp : p∈P) : n.factorization p=1 := by
    obtain ⟨pr,p2,p3,dp⟩ := props p hp
    have positive := pr.factorization_pos_of_dvd hn dp
    by_contra! different
    have pd := (pr.pow_dvd_iff_le_factorization hn).mpr (show 2≤n.factorization p by omega)
    exact p3 ((single p).mp ⟨pr,p2,pd⟩)
  have split (f : ℕ→ℕ) : ∏ p∈n.primeFactors,f p = (∏ p∈P,f p)*f 3*f 2 := by
    dsimp only [P]
    rw [prod_erase_mul _ f h3',prod_erase_mul _ f h2]
  constructor
  · intro p hp
    obtain ⟨pr,p2,p3,_⟩ := props p hp
    refine ⟨pr,?_⟩
    have low := pr.two_le
    by_contra! lt
    have eq : p=4 := by omega
    exact (by decide : ¬Nat.Prime 4) (eq ▸ pr)
  · have plus : (∏ p∈P,(1+p^n.factorization p)) = ∏ p∈P,(p+1) := by
      apply prod_congr rfl
      intro p hp
      rw [un p hp,pow_one,add_comm]
    have simple : (∏ p∈P,p^n.factorization p) = ∏ p∈P,p := by
      apply prod_congr rfl
      intro p hp
      rw [un p hp,pow_one]
    have numer := split (fun p => 1+p^n.factorization p)
    rw [h2val,c3,plus] at numer
    have size : n=2^a*243*(∏ p∈P,p) := calc
      n = ∏ p∈n.primeFactors,p^n.factorization p := prod_primeFactors_pow_factorization hn
      _ = _ := by
        have s := split (fun p => p^n.factorization p)
        rw [c3,h2val,simple] at s
        rw [s]
        ring
    have eq := prod_eq_two_mul perfect
    rw [numer] at eq
    nth_rw 1 [size] at eq
    change (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p)
    rw [pow_succ]
    linear_combination eq

theorem checked_divisors {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd_two : Odd (padicValNat 2 n)) :
    ∀ d∈({263,283,293,337,367,397,443,449}:Finset ℕ), ¬d∣padicValNat 2 n := by
  have ok := balance perfect single c3 odd_two
  intro d hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excludes_263 ok odd_two
  · exact excludes_283 ok odd_two
  · exact excludes_293 ok odd_two
  · exact excludes_337 ok odd_two
  · exact excludes_367 ok odd_two
  · exact excludes_397 ok odd_two
  · exact excludes_443 ok odd_two
  · exact excludes_449 ok odd_two

theorem odd_order_layer_budget {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd_two : Odd (padicValNat 2 n)) :
    let a := padicValNat 2 n
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)+a.factorization 3≤4 :=
  OMA.E1052H3.Erdos1052ThreeAdicLayers.layer_budget (balance perfect single c3 odd_two) odd_two

theorem odd_order_layer_budget_sharp {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd_two : Odd (padicValNat 2 n)) :
    let a := padicValNat 2 n
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)+a.factorization 3+
      (if 9∣a then 1 else 0)≤4 := by
  dsimp only
  by_cases yes : 9∣padicValNat 2 n
  · rw [if_pos yes]
    have sharp := OMA.E1052H3.Erdos1052ThreeAdicLayers.layer_budget_at_nine
      (balance perfect single c3 odd_two) odd_two yes
    omega
  · simpa only [if_neg yes,add_zero] using odd_order_layer_budget perfect single c3 odd_two

end OMA.E1052H3.Erdos1052OddSeedOriginal

/-! Even a prime divisor of the dyadic exponent that is 1 modulo 3 consumes
a place in the three-adic budget, possibly through one additional edge. -/
namespace OMA.E1052H3.Erdos1052AllOddSeeds
open Nat Finset OMA.E1052H3.Erdos1052OddSeedObstructions

private theorem factor_three_mod_four {N : ℕ} (re : N%4=3) :
    ∃ p : ℕ, p.Prime ∧ p∣N ∧ p%4=3 := by
  by_contra! no
  have n0 : N≠0 := by omega
  have eq := congrArg (fun v : ℕ => (v:ZMod 4)) (prod_primeFactors_pow_factorization n0)
  push_cast at eq
  have each (p : ℕ) (hp : p∈N.primeFactors) : (p:ZMod 4)^N.factorization p=1 := by
    obtain ⟨pp,dvd,_⟩ := mem_primeFactors.mp hp
    have p2 : p≠2 := fun h => (by omega : ¬2∣N) (h ▸ dvd)
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
    have rem : p%4=1 := by have := no p pp dvd; omega
    have pc : (p:ZMod 4)=1 := by rw [←ZMod.natCast_mod p 4,rem,Nat.cast_one]
    rw [pc,one_pow]
  rw [Finset.prod_congr rfl each] at eq
  have val := congrArg ZMod.val eq
  have one : (1:ZMod 4).val=1 := by decide
  have impossible : (3:ℕ)=1 := by
    simpa only [Finset.prod_const_one,ZMod.val_natCast,re,one] using val
  omega

private theorem minus_two_power {p d : ℕ} (odd : Odd d) (seed : p∣2^d+1) :
    (-(2:ZMod p))^d=1 := by
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr seed
  push_cast at zero
  rw [odd.neg_pow]
  linear_combination -zero

theorem primitive_three_mod_eight {r : ℕ} (rp : r.Prime) (rl : 5≤r) :
    ∃ p : ℕ, p.Prime ∧ 5≤p ∧ p%8=3 ∧ p∣2^r+1 ∧ orderOf (-(2:ZMod p))=r := by
  let : Fact (Nat.Prime 3) := ⟨prime_three⟩
  have ro := rp.odd_of_ne_two (by omega)
  have h : 3∣2^r+1 := seed_lift (d:=1) ro (one_dvd _) (by decide)
  obtain ⟨M,fac⟩ := h
  have two : 4∣2^r := pow_dvd_pow 2 (by omega : 2≤r)
  have mod4 := Nat.mod_eq_zero_of_dvd two
  have mr : M%4=3 := by omega
  have rn : ¬3∣r := fun h => (by omega : (3:ℕ)≠r)
    ((prime_dvd_prime_iff_eq prime_three rp).mp h)
  have val := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (n:=r)
    (by decide : Odd 3) (by decide : 3∣2+1) (by decide : ¬3∣2) ro
  rw [one_pow,padicValNat.self prime_three.one_lt,←Nat.factorization_def r prime_three,
    factorization_eq_zero_of_not_dvd rn,add_zero] at val
  have no3 : ¬3∣M := by
    intro h
    have sq : 3^2∣2^r+1 := by rw [fac,pow_two]; exact Nat.mul_dvd_mul (dvd_refl 3) h
    have low := (padicValNat_dvd_iff_le (p:=3) (by positivity : 2^r+1≠0)).mp sq
    omega
  obtain ⟨p,pp,pm,p4⟩ := factor_three_mod_four mr
  have large : 5≤p := by have := pp.two_le; have : p≠3 := fun h => no3 (h ▸ pm); omega
  let : Fact p.Prime := ⟨pp⟩
  have seed : p∣2^r+1 := fac ▸ dvd_mul_of_dvd_right pm 3
  have yes := minus_two_power ro seed
  have square : IsSquare (-(2:ZMod p)) := by
    obtain ⟨k,hk⟩ := ro
    refine ⟨(-(2:ZMod p))^(k+1),?_⟩
    rw [←pow_add,show k+1+(k+1)=r+1 by omega,pow_succ,yes,one_mul]
  have residues := (ZMod.exists_sq_eq_neg_two_iff (by omega : p≠2)).mp square
  have p8 : p%8=3 := by omega
  have order := orderOf_dvd_of_pow_eq_one yes
  have one : (-(2:ZMod p))≠1 := by
    intro same
    have z : (3:ZMod p)=0 := by linear_combination -same
    have large' := Nat.le_of_dvd (by decide : 0<3) ((ZMod.natCast_eq_zero_iff 3 p).mp z)
    omega
  exact ⟨p,pp,large,p8,seed,(Nat.dvd_prime rp).mp order |>.resolve_left
    (fun h => one (by simpa [h] using pow_orderOf_eq_one (-(2:ZMod p))))⟩

private theorem charge_from_eight {a p : ℕ} {P : Finset ℕ} (ok : Balance a P)
    (pm : p∈P) (p8 : p%8=3) : ∃ q∈P, q%3=2 ∧ (q=p ∨ q∣p+1) := by
  obtain ⟨pp,pl⟩ := ok.prime p pm
  by_cases yes : p%3=2
  · exact ⟨p,pm,yes,Or.inl rfl⟩
  have p0 : p%3≠0 := fun h => (by omega : (3:ℕ)≠p)
    ((prime_dvd_prime_iff_eq prime_three pp).mp (Nat.dvd_of_mod_eq_zero h))
  have four : 4∣p+1 := by omega
  obtain ⟨M,form⟩ := four
  have m3 : M%3=2 := by omega
  have m2 : ¬2∣M := by omega
  obtain ⟨q,qp,qm,q3⟩ := OMA.E1052H3.Erdos1052ThreeAdicLayers.factor_two_mod_three m3
  have q2 : q≠2 := fun e => m2 (e ▸ qm)
  have large : 5≤q := by have := qp.two_le; omega
  have dvd : q∣p+1 := form ▸ dvd_mul_of_dvd_right qm 4
  exact ⟨q,child ok pm qp large dvd,q3,Or.inr dvd⟩

private theorem seed_cannot_be_child {a p q : ℕ} {P : Finset ℕ} (ok : Balance a P)
    (pm : p∈P) (qp : q.Prime) (ql : 5≤q) (seed : q∣2^a+1) (link : q∣p+1) : False := by
  apply OMA.E1052H3.Erdos1052OddSeedObstructions.no_square ok qp ql
  rw [pow_two]
  exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left seed 244)
    (link.trans (Finset.dvd_prod_of_mem (fun r=>r+1) pm))

private theorem distinct_targets {a x y b c : ℕ} {P : Finset ℕ} (ok : Balance a P)
    (xm : x∈P) (ym : y∈P) (distinct : x≠y)
    (xs : x∣2^a+1) (ys : y∣2^a+1) (bm : b∈P)
    (xb : b=x ∨ b∣x+1) (yc : c=y ∨ c∣y+1) : b≠c := by
  rintro rfl
  obtain ⟨bp,bl⟩ := ok.prime b bm
  rcases xb with eq|left <;> rcases yc with same|right
  · exact distinct (eq.symm.trans same)
  · exact seed_cannot_be_child ok ym bp bl (eq.symm ▸ xs) right
  · exact seed_cannot_be_child ok xm bp bl (same.symm ▸ ys) left
  · exact duplicate ok xm ym distinct bp bl left right

/-- Every exceptional seed needs its own three-adic place, regardless of
whether it uses a direct or one-step contribution. -/
theorem exceptional_budget {a : ℕ} {P S : Finset ℕ} (ok : Balance a P) (odd : Odd a)
    (seeds : ∀ p∈S, p.Prime ∧ 5≤p ∧ p∣2^a+1 ∧ (p%3=2 ∨ p%8=3)) :
    S.card+a.factorization 3≤4 := by
  classical
  let Z := P.filter (fun q=>q%3=2)
  have eligible {p : ℕ} (pm : p∈S) : p∈P := by
    obtain ⟨pp,pl,ps,_⟩ := seeds p pm
    exact seed_of_dvd ok odd (dvd_refl a) pp pl ps
  have paths (p : ℕ) (pm : p∈S) : ∃ q∈Z, q=p ∨ q∣p+1 := by
    rcases (seeds p pm).2.2.2 with p3|p8
    · exact ⟨p,mem_filter.mpr ⟨eligible pm,p3⟩,Or.inl rfl⟩
    · obtain ⟨q,qm,q3,route⟩ := charge_from_eight ok (eligible pm) p8
      exact ⟨q,mem_filter.mpr ⟨qm,q3⟩,route⟩
  let f (p : ℕ) := if h:p∈S then Classical.choose (paths p h) else 0
  have uses {p : ℕ} (pm : p∈S) : f p∈Z ∧ (f p=p ∨ f p∣p+1) := by
    simpa only [f,dif_pos pm] using Classical.choose_spec (paths p pm)
  have inject : Set.InjOn f S := by
    intro p pm q qm eq
    by_contra ne
    have le := distinct_targets ok (eligible pm) (eligible qm) ne (seeds p pm).2.2.1
      (seeds q qm).2.2.1 (mem_filter.mp (uses pm).1).1 (uses pm).2 (uses qm).2
    exact le eq
  have count := Finset.card_le_card_of_injOn f (fun _ pm=> (uses pm).1) inject
  have bound := OMA.E1052H3.Erdos1052ThreeAdicLayers.threes_budget ok odd
  exact (Nat.add_le_add_right count _).trans bound

private structure Charge (a : ℕ) (P : Finset ℕ) (r j carrier dest : ℕ) : Prop where
  source_mem : carrier∈P
  dest_mem : dest∈P
  mod_three : dest%3=2
  root : carrier∣2^a+1
  order : orderOf (-(2:ZMod carrier))=r^j
  route : dest=carrier ∨ dest∣carrier+1

private theorem charge {a r j : ℕ} {P : Finset ℕ} (ok : Balance a P) (od : Odd a)
    (rp : r.Prime) (rl : 5≤r) (pos : 0<j) (rj : r^j∣a) (small : r%3≠2 → j=1) :
    ∃ p q, Charge a P r j p q := by
  have ra := (dvd_pow_self r pos.ne').trans rj
  by_cases r3 : r%3=2
  · obtain ⟨p,pp,pl,p3,whole,order⟩ := OMA.E1052H3.Erdos1052ThreeAdicLayers.primitive rp (od.of_dvd_nat ra) rl r3 pos
    have pm := seed_of_dvd ok od rj pp pl whole
    exact ⟨p,p,⟨pm,pm,p3,seed_lift od rj whole,order,Or.inl rfl⟩⟩
  · have j1 := small r3
    subst j
    obtain ⟨p,pp,pl,p8,whole,order⟩ := primitive_three_mod_eight rp rl
    have pm := seed_of_dvd ok od ra pp pl whole
    obtain ⟨q,qm,q3,route⟩ := charge_from_eight ok pm p8
    exact ⟨p,q,⟨pm,qm,q3,seed_lift od ra whole,by simpa only [pow_one] using order,route⟩⟩

private theorem distinct_charges {a r j s k p q x y : ℕ} {P : Finset ℕ} (ok : Balance a P)
    (first : Charge a P r j p q) (second : Charge a P s k x y) (different : r^j≠s^k) : q≠y := by
  have px : p≠x := by
    intro same
    subst x
    exact different (first.order.symm.trans second.order)
  exact distinct_targets ok first.source_mem second.source_mem px first.root second.root first.dest_mem first.route second.route

private theorem keep_five {a r j p q : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a)
    (nine : 9∣a) (rp : r.Prime) (rl : 5≤r) (jp : 0<j) (item : Charge a P r j p q) : q≠5 := by
  intro h
  subst q
  rcases item.route with eq|dvd
  · exact OMA.E1052H3.Erdos1052ThreeAdicLayers.five_not_seed odd (eq.symm ▸ item.root)
  · have other : p≠19 := by
      intro eq
      subst p
      have order := orderOf_dvd_of_pow_eq_one (by decide +kernel : (-(2:ZMod 19))^9=1)
      rw [item.order] at order
      have rd : r∣3^2 := (dvd_pow_self r jp.ne').trans order
      have three := (prime_dvd_prime_iff_eq rp prime_three).mp (rp.dvd_of_dvd_pow rd)
      omega
    have nineteen := seed_of_dvd ok odd nine (by decide : Nat.Prime 19) (by decide) (by decide +kernel)
    exact duplicate ok item.source_mem nineteen other (by decide : Nat.Prime 5) (by decide) dvd (by decide)

/-- A first layer for each prime, and all subsequent layers for primes 2 mod 3. -/
def weight (a p : ℕ) : ℕ := if p%3=2 then a.factorization p else 1

theorem all_budget {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a) :
    (∑ r∈a.primeFactors.erase 3,weight a r)+a.factorization 3+(if 9∣a then 1 else 0)≤4 := by
  classical
  let R := a.primeFactors.erase 3
  let D := R.sigma (fun r=>Icc 1 (weight a r))
  let Z := P.filter (fun q=>q%3=2)
  have data {x : Σ (_ : ℕ), ℕ} (h : x∈D) :
      x.1.Prime ∧ 5≤x.1 ∧ 0<x.2 ∧ x.1^x.2∣a ∧ (x.1%3≠2 → x.2=1) := by
    obtain ⟨hr,hj⟩ := mem_sigma.mp h
    obtain ⟨ne,member⟩ := mem_erase.mp hr
    obtain ⟨prime,div,a0⟩ := mem_primeFactors.mp member
    have od := Nat.odd_iff.mp (odd.of_dvd_nat div)
    have large : 5≤x.1 := by have := prime.two_le; omega
    have jp := (mem_Icc.mp hj).1
    obtain ⟨_,hi⟩ := mem_Icc.mp hj
    refine ⟨prime,large,by omega,?_,?_⟩
    · by_cases yes : x.1%3=2
      · exact (prime.pow_dvd_iff_le_factorization a0).mpr (by simpa only [weight,if_pos yes] using hi)
      · have e : x.2=1 := by rw [weight,if_neg yes] at hi; omega
        simpa only [e,pow_one] using div
    · intro no
      rw [weight,if_neg no] at hi
      omega
  have choice (x : Σ (_ : ℕ), ℕ) (h : x∈D) : ∃ b : ℕ×ℕ, Charge a P x.1 x.2 b.1 b.2 := by
    obtain ⟨rp,rl,jp,dvd,t⟩ := data h
    obtain ⟨p,q,step⟩ := charge ok odd rp rl jp dvd t
    exact ⟨(p,q),step⟩
  let chosen (x : Σ (_ : ℕ), ℕ) : ℕ×ℕ := if h:x∈D then Classical.choose (choice x h) else (0,0)
  have cert (x : Σ (_ : ℕ), ℕ) (h : x∈D) : Charge a P x.1 x.2 (chosen x).1 (chosen x).2 := by
    simpa only [chosen,dif_pos h] using Classical.choose_spec (choice x h)
  let f := fun x=>(chosen x).2
  have inject : Set.InjOn f D := by
    rintro ⟨r,j⟩ hx ⟨s,k⟩ hy same
    by_contra! different
    have separate : r^j≠s^k := by
      intro powers
      have rp := (data hx).1
      have sp := (data hy).1
      have jp := (data hx).2.2.1
      have div : r∣s^k := powers ▸ dvd_pow_self r jp.ne'
      have eq := (prime_dvd_prime_iff_eq rp sp).mp (rp.dvd_of_dvd_pow div)
      change r=s at eq
      subst s
      have e : j=k := (pow_right_injective₀ rp.pos rp.ne_one) powers
      subst k
      exact different rfl
    exact distinct_charges ok (cert _ hx) (cert _ hy) separate same
  have fits {x : Σ (_ : ℕ), ℕ} (hx : x∈D) : f x∈Z :=
    mem_filter.mpr ⟨(cert x hx).dest_mem,(cert x hx).mod_three⟩
  have count : D.card=∑ r∈R,weight a r := by
    simp only [D,Finset.card_sigma,Nat.card_Icc,Nat.add_sub_cancel]
  have budget := OMA.E1052H3.Erdos1052ThreeAdicLayers.threes_budget ok odd
  change Z.card+a.factorization 3≤4 at budget
  change (∑ r∈R,weight a r)+a.factorization 3+(if 9∣a then 1 else 0)≤4
  rw [←count]
  by_cases nine : 9∣a
  · have nineteen := seed_of_dvd ok odd nine (by decide : Nat.Prime 19) (by decide) (by decide +kernel)
    have present : 5∈Z := mem_filter.mpr ⟨child ok nineteen (by decide : Nat.Prime 5) (by decide) (by decide),by decide⟩
    have leaves (x : Σ (_ : ℕ), ℕ) (hx : x∈D) : f x∈Z.erase 5 := by
      obtain ⟨rp,rl,jp,_,_⟩ := data hx
      exact mem_erase.mpr ⟨keep_five ok odd nine rp rl jp (cert x hx),fits hx⟩
    have card := Finset.card_le_card_of_injOn f leaves inject
    have one := Finset.card_erase_add_one present
    rw [if_pos nine]
    omega
  · have card := Finset.card_le_card_of_injOn f (fun _ hx=>fits hx) inject
    rw [if_neg nine]
    omega

theorem original {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd : Odd (padicValNat 2 n)) :
    let a := padicValNat 2 n
    (∑ r∈a.primeFactors.erase 3,weight a r)+a.factorization 3+(if 9∣a then 1 else 0)≤4 :=
  all_budget (OMA.E1052H3.Erdos1052OddSeedOriginal.balance perfect single c3 odd) odd

theorem shape_at_three_squared {a : ℕ} (apos : 0<a)
    (v3 : a.factorization 3=2)
    (bound : (∑ r∈a.primeFactors.erase 3,weight a r)+a.factorization 3+(if 9∣a then 1 else 0)≤4) :
    a=9 ∨ ∃ p e : ℕ, p.Prime ∧ p≠3 ∧ 0<e ∧ a=9*p^e ∧ (p%3=2 → e=1) := by
  have nine : 9∣a := (prime_three.pow_dvd_iff_le_factorization (k:=2) apos.ne').mpr v3.ge
  have three : 3∈a.primeFactors := mem_primeFactors.mpr ⟨prime_three,(by decide : 3∣9).trans nine,apos.ne'⟩
  let R := a.primeFactors.erase 3
  have each (r : ℕ) (hr : r∈R) : 1≤weight a r := by
    obtain ⟨pr,dvd,_⟩ := mem_primeFactors.mp (mem_erase.mp hr).2
    unfold weight
    split
    · exact pr.factorization_pos_of_dvd apos.ne' dvd
    · omega
  rw [if_pos nine,v3] at bound
  have cap : (∑ r∈R,weight a r)≤1 := by change (∑ r∈R,weight a r)+2+1≤4 at bound; omega
  have card : R.card≤1 := by
    calc
      R.card = ∑ _r∈R,(1:ℕ) := by simp
      _ ≤ ∑ r∈R,weight a r := Finset.sum_le_sum each
      _ ≤ 1 := cap
  have prod := prod_primeFactors_pow_factorization apos.ne'
  rw [←insert_erase three] at prod
  change a = ∏ p∈insert 3 R,p^a.factorization p at prod
  rw [prod_insert (notMem_erase 3 a.primeFactors),v3] at prod
  change a = 9*(∏ p∈R,p^a.factorization p) at prod
  by_cases empty : R=∅
  · left
    simpa [empty] using prod
  · have one : R.card=1 := by have := Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr empty); omega
    obtain ⟨p,single⟩ := Finset.card_eq_one.mp one
    have pm : p∈R := by simp [single]
    obtain ⟨ne,pm⟩ := mem_erase.mp pm
    have pp := prime_of_mem_primeFactors pm
    have pos := pp.factorization_pos_of_dvd apos.ne' (dvd_of_mem_primeFactors pm)
    rw [single,prod_singleton] at prod
    refine Or.inr ⟨p,a.factorization p,pp,ne,pos,by simpa using prod,?_⟩
    intro p3
    rw [single,sum_singleton,weight,if_pos p3] at cap
    omega

private theorem dyadic_budget {a k : ℕ} {P : Finset ℕ} (ok : Balance a P)
    (powers : 2^k∣∏ p∈P,(p+1)) : k+2≤a+1 := by
  by_contra! excess
  have first : 2^2∣(2^a+1)*244 := dvd_mul_of_dvd_right (by decide : 2^2∣244) _
  have left : 2^(2+k)∣(2^a+1)*244*(∏ p∈P,(p+1)) := by
    simpa only [←pow_add] using Nat.mul_dvd_mul first powers
  have impossible := (pow_dvd_pow 2 (show a+2≤2+k by omega)).trans left
  rw [ok.equation] at impossible
  have odd_product (U : Finset ℕ) (included : U⊆P) : Odd (∏ p∈U,p) := by
    classical
    induction U using Finset.induction_on with
    | empty => simp
    | @insert p U fresh ih =>
      rw [prod_insert fresh]
      obtain ⟨pp,pl⟩ := ok.prime p (included (mem_insert_self p U))
      exact (pp.odd_of_ne_two (by omega)).mul (ih fun _ h=>included (mem_insert_of_mem h))
  have tail : Odd (243*(∏ p∈P,p)) := (by decide : Odd 243).mul (odd_product P Subset.rfl)
  have d : 2∣243*(∏ p∈P,p) := by
    apply (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos (a+1)))
    rw [←pow_succ, ←mul_assoc]
    exact impossible
  exact (Nat.not_even_iff_odd.mpr tail) (even_iff_two_dvd.mpr d)

/-- The four forced simple components alone need eleven factors of two,
whereas the a=9 branch has only ten. -/
theorem excludes_nine {P : Finset ℕ} (ok : Balance 9 P) : False := by
  have nineteen := seed_of_dvd ok (by decide : Odd 9) (dvd_refl 9)
    (by decide : Nat.Prime 19) (by decide) (by decide +kernel)
  have five := child ok nineteen (by decide : Nat.Prime 5) (by decide) (by decide)
  let forced : Finset ℕ := {5,19,31,61}
  have sub : forced⊆P := by
    intro p hp
    simp only [forced,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact five
    · exact nineteen
    · exact child ok (core ok) (by decide : Nat.Prime 31) (by decide) (by decide)
    · exact core ok
  have powers : 2^9∣∏ p∈P,(p+1) :=
    (by decide +kernel : 2^9∣∏ p∈forced,(p+1)).trans (prod_dvd_prod_of_subset _ _ _ sub)
  have budget := dyadic_budget ok powers
  omega

theorem original_at_three_squared {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd : Odd (padicValNat 2 n))
    (v3 : (padicValNat 2 n).factorization 3=2) :
    ∃ p e : ℕ, p.Prime ∧ 5≤p ∧ 0<e ∧ padicValNat 2 n=9*p^e ∧ (p%3=2 → e=1) := by
  have ok := OMA.E1052H3.Erdos1052OddSeedOriginal.balance perfect single c3 odd
  rcases shape_at_three_squared odd.pos v3 (all_budget ok odd) with nine|⟨p,e,pp,p3,ep,form,limit⟩
  · exact False.elim (excludes_nine (nine ▸ ok))
  · have divisibility : p∣padicValNat 2 n := form ▸ dvd_mul_of_dvd_right (dvd_pow_self p ep.ne') 9
    have pod := Nat.odd_iff.mp (odd.of_dvd_nat divisibility)
    have large : 5≤p := by have := pp.two_le;omega
    exact ⟨p,e,pp,large,ep,form,limit⟩

/-- When the exponent has exactly two factors of three, at most one seed
other than 19 can be 2 mod 3 or 3 mod 8. -/
theorem at_most_one_exceptional_seed {a x y : ℕ} {P : Finset ℕ} (ok : Balance a P)
    (odd : Odd a) (v3 : a.factorization 3=2)
    (xp : x.Prime) (xl : 5≤x) (xs : x∣2^a+1) (xn : x≠19) (excX : x%3=2 ∨ x%8=3)
    (yp : y.Prime) (yl : 5≤y) (ys : y∣2^a+1) (yn : y≠19) (excY : y%3=2 ∨ y%8=3) :
    x=y := by
  classical
  by_contra distinct
  let Z := P.filter (fun q=>q%3=2)
  have nine : 9∣a := (prime_three.pow_dvd_iff_le_factorization (k:=2) odd.pos.ne').mpr v3.ge
  have nineteen := seed_of_dvd ok odd nine (by decide : Nat.Prime 19) (by decide) (by decide +kernel)
  have five : 5∈Z := mem_filter.mpr ⟨child ok nineteen (by decide : Nat.Prime 5) (by decide) (by decide),by decide⟩
  have target {p : ℕ} (pp : p.Prime) (pl : 5≤p) (ps : p∣2^a+1) (pn : p≠19)
      (exceptional : p%3=2 ∨ p%8=3) :
      p∈P ∧ ∃ q∈Z, q≠5 ∧ (q=p ∨ q∣p+1) := by
    have pm := seed_of_dvd ok odd (dvd_refl a) pp pl ps
    refine ⟨pm,?_⟩
    obtain ⟨q,qm,q3,route⟩ : ∃ q∈P, q%3=2 ∧ (q=p ∨ q∣p+1) := by
      rcases exceptional with p3|p8
      · exact ⟨p,pm,p3,Or.inl rfl⟩
      · exact charge_from_eight ok pm p8
    refine ⟨q,mem_filter.mpr ⟨qm,q3⟩,?_,route⟩
    rintro rfl
    rcases route with eq|link
    · exact OMA.E1052H3.Erdos1052ThreeAdicLayers.five_not_seed odd (eq.symm ▸ ps)
    · exact duplicate ok pm nineteen pn (by decide : Nat.Prime 5) (by decide) link (by decide)
  obtain ⟨xm,b,bm,b5,xb⟩ := target xp xl xs xn excX
  obtain ⟨ym,c,cm,c5,yc⟩ := target yp yl ys yn excY
  have bnc := distinct_targets ok xm ym distinct xs ys (mem_filter.mp bm).1 xb yc
  have three : ({5,b,c}:Finset ℕ).card=3 := by simp [bnc,Ne.symm b5,Ne.symm c5]
  have at_least := Finset.card_le_card (show ({5,b,c}:Finset ℕ)⊆Z from by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> assumption)
  have at_most := OMA.E1052H3.Erdos1052ThreeAdicLayers.threes_budget ok odd
  change Z.card+a.factorization 3≤4 at at_most
  omega

/-- Except for 3, 19, and one additional prime that is 3 mod 8, every
prime divisor of the initial unitary factor is 1 mod 24. -/
theorem original_seed_pattern {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd : Odd (padicValNat 2 n))
    (v3 : (padicValNat 2 n).factorization 3=2) :
    let a := padicValNat 2 n
    ∃ q : ℕ, q.Prime ∧ q≠19 ∧ q%8=3 ∧ q∣2^a+1 ∧
      ∀ p : ℕ, p.Prime → p∣2^a+1 → p=3 ∨ p=19 ∨ p=q ∨ p%24=1 := by
  let a := padicValNat 2 n
  have ok := OMA.E1052H3.Erdos1052OddSeedOriginal.balance perfect single c3 odd
  obtain ⟨r,e,rp,rl,ep,form,_⟩ := original_at_three_squared perfect single c3 odd v3
  change a=9*r^e at form
  have rd : r∣a := form ▸ dvd_mul_of_dvd_right (dvd_pow_self r ep.ne') 9
  obtain ⟨q,qp,ql,q8,base,order⟩ := primitive_three_mod_eight rp rl
  have q19 : q≠19 := by
    rintro rfl
    have small := orderOf_dvd_of_pow_eq_one (by decide +kernel : (-(2:ZMod 19))^9=1)
    rw [order] at small
    have r3 := (prime_dvd_prime_iff_eq rp prime_three).mp (rp.dvd_of_dvd_pow (show r∣3^2 from small))
    omega
  have qs := seed_lift odd rd base
  refine ⟨q,qp,q19,q8,qs,?_⟩
  intro p pp ps
  by_cases p3 : p=3
  · exact Or.inl p3
  by_cases p19 : p=19
  · exact Or.inr (Or.inl p19)
  by_cases pq : p=q
  · exact Or.inr (Or.inr (Or.inl pq))
  right; right; right
  change p∣2^a+1 at ps
  have p2 : p≠2 := by
    rintro rfl
    have d : 2∣2^a := (dvd_pow_self 2 odd.pos.ne')
    omega
  have pl : 5≤p := by have := pp.two_le; have := Nat.odd_iff.mp (pp.odd_of_ne_two p2); omega
  have regular : ¬(p%3=2 ∨ p%8=3) := fun h=>pq
    (at_most_one_exceptional_seed ok odd v3 pp pl ps p19 h qp ql qs q19 (Or.inr q8))
  have p0 : p%3≠0 := fun h=>p3 ((prime_dvd_prime_iff_eq prime_three pp).mp (dvd_of_mod_eq_zero h)).symm
  let : Fact p.Prime := ⟨pp⟩
  have square : IsSquare (-(2:ZMod p)) := by
    have one := minus_two_power odd ps
    obtain ⟨k,hk⟩ := odd
    refine ⟨(-(2:ZMod p))^(k+1),?_⟩
    rw [←pow_add,show k+1+(k+1)=a+1 by omega,pow_succ,one,one_mul]
  have residue := (ZMod.exists_sq_eq_neg_two_iff p2).mp square
  omega

end OMA.E1052H3.Erdos1052AllOddSeeds

/-! The order `r` and order `3r` factors force separate three-adic charges.
Consequently the odd branch with exactly two threes in `v₂(n)` is empty. -/
namespace OMA.E1052H3.Erdos1052TwoThreesImpossible
open Nat Finset OMA.E1052H3.Erdos1052OddSeedObstructions OMA.E1052H3.Erdos1052AllOddSeeds

private theorem order_at_nineteen : orderOf ((-(2:ZMod 19))^3)=3 := by
  let : Fact (Nat.Prime 3) := ⟨prime_three⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)

private theorem extra_seed {r : ℕ} (rp : r.Prime) (rl : 5≤r) :
    ∃ p : ℕ, p.Prime ∧ 5≤p ∧ p%8=3 ∧ p≠19 ∧ p∣2^(3*r)+1 ∧
      (p∣2^r+1 → p^2∣2^(3*r)+1) := by
  have ro := rp.odd_of_ne_two (by omega)
  have triple_odd := (by decide : Odd 3).mul ro
  let x := (2:ℕ)^r
  have three : 3∣x+1 := seed_lift (d:=1) ro (one_dvd _) (by decide)
  have xform : x=3*(x/3)+2 := by omega
  let M := 3*(x/3)*(x/3+1)+1
  have factored : 2^(3*r)+1=(x+1)*(3*M) := by
    rw [mul_comm 3 r,pow_mul]
    change x^3+1=(x+1)*(3*M)
    generalize hx : x/3 = u at xform
    simp only [M,hx]
    rw [xform]
    ring
  have x4 : x%4=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 2≤r))
  have lhs : ((2^(3*r)+1):ℕ)%4=1 := by
    rw [mul_comm 3 r,pow_mul]
    change (x^3+1)%4=1
    have z : (x^3)%4=0 := by rw [Nat.pow_mod,x4]
    rw [Nat.add_mod,z]
  have base : (x+1)%4=1 := by omega
  rw [factored,Nat.mul_mod,base,one_mul,Nat.mod_mod] at lhs
  have M4 : M%4=3 := by omega
  have M3 : M%3=1 := by dsimp only [M]; rw [mul_assoc]; omega
  obtain ⟨p,pp,pm,p4⟩ := OMA.E1052H3.Erdos1052AllOddSeeds.factor_three_mod_four M4
  have p3 : p≠3 := by rintro rfl; omega
  have pl : 5≤p := by have := pp.two_le; omega
  have seed : p∣2^(3*r)+1 := factored ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right pm 3) (x+1)
  let : Fact p.Prime := ⟨pp⟩
  have square : IsSquare (-(2:ZMod p)) := by
    have yes := OMA.E1052H3.Erdos1052AllOddSeeds.minus_two_power triple_odd seed
    obtain ⟨k,hk⟩ := triple_odd
    refine ⟨(-(2:ZMod p))^(k+1),?_⟩
    rw [←pow_add,show k+1+(k+1)=3*r+1 by omega,pow_succ,yes,one_mul]
  have residue := (ZMod.exists_sq_eq_neg_two_iff (by omega : p≠2)).mp square
  have p19 : p≠19 := by
    rintro rfl
    have vanishes := OMA.E1052H3.Erdos1052AllOddSeeds.minus_two_power triple_odd seed
    rw [pow_mul] at vanishes
    have division := orderOf_dvd_of_pow_eq_one vanishes
    rw [order_at_nineteen] at division
    exact (by omega : (3:ℕ)≠r) ((prime_dvd_prime_iff_eq prime_three rp).mp division)
  refine ⟨p,pp,pl,by omega,p19,seed,?_⟩
  intro repeat_seed
  rw [factored,pow_two]
  exact Nat.mul_dvd_mul repeat_seed (dvd_mul_of_dvd_right pm 3)

theorem original {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd : Odd (padicValNat 2 n)) :
    (padicValNat 2 n).factorization 3≠2 := by
  intro v3
  let a := padicValNat 2 n
  have ok := OMA.E1052H3.Erdos1052OddSeedOriginal.balance perfect single c3 odd
  obtain ⟨r,e,rp,rl,ep,form,_⟩ := original_at_three_squared perfect single c3 odd v3
  change a=9*r^e at form
  have rd : r∣a := form ▸ dvd_mul_of_dvd_right (dvd_pow_self r ep.ne') 9
  have trd : 3*r∣a := form ▸ Nat.mul_dvd_mul (by decide : 3∣9) (dvd_pow_self r ep.ne')
  obtain ⟨x,xp,xl,x8,xseed,order⟩ := primitive_three_mod_eight rp rl
  have x19 : x≠19 := by
    rintro rfl
    have div := orderOf_dvd_of_pow_eq_one (by decide +kernel : (-(2:ZMod 19))^9=1)
    rw [order] at div
    have odd_prime := rp.dvd_of_dvd_pow (show r∣3^2 from div)
    exact (by omega : r≠3) ((prime_dvd_prime_iff_eq rp prime_three).mp odd_prime)
  obtain ⟨y,yp,yl,y8,y19,yseed,repeated⟩ := extra_seed rp rl
  have same := at_most_one_exceptional_seed ok odd v3 xp xl (seed_lift odd rd xseed) x19 (Or.inr x8)
    yp yl (seed_lift odd trd yseed) y19 (Or.inr y8)
  have square : y^2∣2^a+1 := seed_lift odd trd (repeated (same ▸ xseed))
  exact OMA.E1052H3.Erdos1052OddSeedObstructions.no_square ok yp yl
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left square 244) _)

private theorem no_twenty_seven {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a) : ¬27∣a := by
  intro divisor
  have v3 : 3≤a.factorization 3 := (prime_three.pow_dvd_iff_le_factorization odd.pos.ne').mp divisor
  have nine : 9∣a := (by decide : 9∣27).trans divisor
  have nineteen := seed_of_dvd ok odd nine (by decide : Nat.Prime 19) (by decide) (by decide +kernel)
  have five := child ok nineteen (by decide : Nat.Prime 5) (by decide) (by decide)
  have root := seed_of_dvd ok odd divisor (by norm_num : Nat.Prime 87211) (by decide) (by decide +kernel)
  have another := child ok root (by norm_num : Nat.Prime 21803) (by decide) (by decide)
  let Z := P.filter (fun q=>q%3=2)
  have lower : 2≤Z.card := by
    have included : ({5,21803}:Finset ℕ)⊆Z := by
      intro q member
      simp only [mem_insert,mem_singleton] at member
      rcases member with rfl|rfl
      · exact mem_filter.mpr ⟨five,by decide⟩
      · exact mem_filter.mpr ⟨another,by decide⟩
    exact (by decide : 2≤({5,21803}:Finset ℕ).card).trans (Finset.card_le_card included)
  have upper := OMA.E1052H3.Erdos1052ThreeAdicLayers.threes_budget ok odd
  change Z.card+a.factorization 3≤4 at upper
  omega

/-- This conclusion does not rely on the small-divisor exclusions attached
to the current project problem: no odd branch with this support has `9 ∣ a`. -/
theorem no_nine {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd : Odd (padicValNat 2 n)) : ¬9∣padicValNat 2 n := by
  intro divisor
  have lo : 2≤(padicValNat 2 n).factorization 3 :=
    (prime_three.pow_dvd_iff_le_factorization odd.pos.ne').mp divisor
  have high : 3≤(padicValNat 2 n).factorization 3 := by
    have ne := original perfect single c3 odd
    omega
  exact no_twenty_seven (OMA.E1052H3.Erdos1052OddSeedOriginal.balance perfect single c3 odd) odd
    ((prime_three.pow_dvd_iff_le_factorization odd.pos.ne').mpr high)

end OMA.E1052H3.Erdos1052TwoThreesImpossible

/-- The third branch is empty because the odd dyadic exponent is not divisible by nine. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1.H3 := by
  refine ⟨0,?_⟩
  intro n perfect single c3 a _ _ _ odd _ _ v3 _ _
  exact False.elim (OMA.E1052H3.Erdos1052TwoThreesImpossible.original perfect single c3 odd v3)

import Erdos1052OddSeedObstructions

/-! Every prime-power layer of a two-exponent factor congruent to 2 mod 3
forces a different simple component that contributes a factor of three. -/
namespace OMA.Erdos1052ThreeAdicLayers
open Nat Finset
open OMA.Erdos1052OddSeedObstructions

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

#print axioms primitive
#print axioms layer_budget
#print axioms layer_budget_at_nine
end OMA.Erdos1052ThreeAdicLayers

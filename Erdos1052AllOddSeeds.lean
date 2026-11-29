import Erdos1052OddSeedOriginal
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Even a prime divisor of the dyadic exponent that is 1 modulo 3 consumes
a place in the three-adic budget, possibly through one additional edge. -/
namespace OMA.Erdos1052AllOddSeeds
open Nat Finset OMA.Erdos1052OddSeedObstructions
open private OMA.Erdos1052ThreeAdicLayers.factor_two_mod_three from Erdos1052ThreeAdicLayers
open private OMA.Erdos1052ThreeAdicLayers.primitive OMA.Erdos1052ThreeAdicLayers.threes_budget
  OMA.Erdos1052ThreeAdicLayers.five_not_seed from Erdos1052ThreeAdicLayers
open private OMA.Erdos1052OddSeedObstructions.no_square from Erdos1052OddSeedObstructions
open private OMA.Erdos1052OddSeedOriginal.balance from Erdos1052OddSeedOriginal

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
  obtain ⟨q,qp,qm,q3⟩ := OMA.Erdos1052ThreeAdicLayers.factor_two_mod_three m3
  have q2 : q≠2 := fun e => m2 (e ▸ qm)
  have large : 5≤q := by have := qp.two_le; omega
  have dvd : q∣p+1 := form ▸ dvd_mul_of_dvd_right qm 4
  exact ⟨q,child ok pm qp large dvd,q3,Or.inr dvd⟩

private theorem seed_cannot_be_child {a p q : ℕ} {P : Finset ℕ} (ok : Balance a P)
    (pm : p∈P) (qp : q.Prime) (ql : 5≤q) (seed : q∣2^a+1) (link : q∣p+1) : False := by
  apply OMA.Erdos1052OddSeedObstructions.no_square ok qp ql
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
  have bound := OMA.Erdos1052ThreeAdicLayers.threes_budget ok odd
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
  · obtain ⟨p,pp,pl,p3,whole,order⟩ := OMA.Erdos1052ThreeAdicLayers.primitive rp (od.of_dvd_nat ra) rl r3 pos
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
  · exact OMA.Erdos1052ThreeAdicLayers.five_not_seed odd (eq.symm ▸ item.root)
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
  have budget := OMA.Erdos1052ThreeAdicLayers.threes_budget ok odd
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
  all_budget (OMA.Erdos1052OddSeedOriginal.balance perfect single c3 odd) odd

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
  have ok := OMA.Erdos1052OddSeedOriginal.balance perfect single c3 odd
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
    · exact OMA.Erdos1052ThreeAdicLayers.five_not_seed odd (eq.symm ▸ ps)
    · exact duplicate ok pm nineteen pn (by decide : Nat.Prime 5) (by decide) link (by decide)
  obtain ⟨xm,b,bm,b5,xb⟩ := target xp xl xs xn excX
  obtain ⟨ym,c,cm,c5,yc⟩ := target yp yl ys yn excY
  have bnc := distinct_targets ok xm ym distinct xs ys (mem_filter.mp bm).1 xb yc
  have three : ({5,b,c}:Finset ℕ).card=3 := by simp [bnc,Ne.symm b5,Ne.symm c5]
  have at_least := Finset.card_le_card (show ({5,b,c}:Finset ℕ)⊆Z from by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> assumption)
  have at_most := OMA.Erdos1052ThreeAdicLayers.threes_budget ok odd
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
  have ok := OMA.Erdos1052OddSeedOriginal.balance perfect single c3 odd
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

#print axioms primitive_three_mod_eight
#print axioms exceptional_budget
#print axioms all_budget
#print axioms original
#print axioms shape_at_three_squared
#print axioms excludes_nine
#print axioms original_at_three_squared
#print axioms at_most_one_exceptional_seed
#print axioms original_seed_pattern
end OMA.Erdos1052AllOddSeeds

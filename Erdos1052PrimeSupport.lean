import Erdos1052OneThree

/-! Mixed products of distinct primes force further exceptional seed orders.
This bounds the number of primes in the odd dyadic exponent. -/
namespace OMA.Erdos1052PrimeSupport
open Nat Finset OMA.Erdos1052OddSeedObstructions OMA.Erdos1052OneThree
open private OMA.Erdos1052AllOddSeeds.factor_three_mod_four
  OMA.Erdos1052AllOddSeeds.minus_two_power from Erdos1052AllOddSeeds
open private OMA.Erdos1052OneThree.seed_of_order_dvd
  OMA.Erdos1052OneThree.full_order OMA.Erdos1052OneThree.first_order from Erdos1052OneThree
open private OMA.Erdos1052OddSeedObstructions.no_square from Erdos1052OddSeedObstructions
open private OMA.Erdos1052OddSeedOriginal.balance from Erdos1052OddSeedOriginal

private theorem divide_three {d : ℕ} (odd : Odd d) (large : 2≤d) (nd : ¬3∣d) :
    ∃ A, 2^d+1=3*A ∧ A%4=3 ∧ ¬3∣A := by
  obtain ⟨A,form⟩ := seed_lift (d:=1) odd (one_dvd _) (by decide : 3∣2^1+1)
  have d4 : 4∣2^d := pow_dvd_pow 2 large
  have mod4 := Nat.mod_eq_zero_of_dvd d4
  have val := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (n:=d)
    (by decide : Odd 3) (by decide : 3∣2+1) (by decide : ¬3∣2) odd
  rw [one_pow,padicValNat.self prime_three.one_lt,←Nat.factorization_def d prime_three,
    factorization_eq_zero_of_not_dvd nd,add_zero] at val
  refine ⟨A,form,by omega,?_⟩
  intro bad
  have sq : 3^2∣2^d+1 := by rw [form,pow_two]; exact Nat.mul_dvd_mul (dvd_refl 3) bad
  have low := (padicValNat_dvd_iff_le (p:=3) (by positivity : 2^d+1≠0)).mp sq
  omega

private theorem coprime_quotients {r s A B : ℕ} (rp : r.Prime) (sp : s.Prime) (rs : r≠s)
    (ro : Odd r) (so : Odd s) (af : 2^r+1=3*A) (bf : 2^s+1=3*B)
    (a4 : A%4=3) (an : ¬3∣A) : A.Coprime B := by
  by_contra bad
  change A.gcd B≠1 at bad
  obtain ⟨q,qp,div⟩ := Nat.exists_prime_and_dvd bad
  have da := div.trans (Nat.gcd_dvd_left A B)
  have db := div.trans (Nat.gcd_dvd_right A B)
  have q2 : q≠2 := by rintro rfl; omega
  have q3 : q≠3 := by rintro rfl; exact an da
  have ql : 5≤q := by have := qp.two_le; have := Nat.odd_iff.mp (qp.odd_of_ne_two q2); omega
  have first := orderOf_dvd_of_pow_eq_one (OMA.Erdos1052AllOddSeeds.minus_two_power ro
    (af ▸ dvd_mul_of_dvd_right da 3))
  have second := orderOf_dvd_of_pow_eq_one (OMA.Erdos1052AllOddSeeds.minus_two_power so
    (bf ▸ dvd_mul_of_dvd_right db 3))
  have rgcd : r.gcd s=1 := (coprime_primes rp sp).mpr rs
  have one : orderOf (-(2:ZMod q))∣1 := by
    have common := Nat.dvd_gcd first second
    rwa [rgcd] at common
  have too_small := Nat.le_of_dvd (by decide : 0<(2:ℕ)^1+1)
    (OMA.Erdos1052OneThree.seed_of_order_dvd (by decide : Odd 1) one)
  omega

theorem mixed_order {a r s : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a)
    (rp : r.Prime) (sp : s.Prime) (rl : 5≤r) (sl : 5 ≤ s) (rs : r≠s) (rd : r*s∣a) :
    ExceptionalOrder a (r*s) := by
  have ro := rp.odd_of_ne_two (by omega)
  have so := sp.odd_of_ne_two (by omega)
  have r3 : ¬3∣r := fun d => (by omega : (3:ℕ)≠r) ((prime_dvd_prime_iff_eq prime_three rp).mp d)
  have s3 : ¬3∣s := fun d => (by omega : (3:ℕ)≠s) ((prime_dvd_prime_iff_eq prime_three sp).mp d)
  obtain ⟨A,af,a4,an⟩ := divide_three ro (by omega) r3
  obtain ⟨B,bf,b4,_⟩ := divide_three so (by omega) s3
  have total_odd := ro.mul so
  have minimum : 2≤r*s := (by decide : 2≤5*5).trans (Nat.mul_le_mul rl sl)
  obtain ⟨U,uf,u4,un⟩ := divide_three total_odd minimum (fun d=>(prime_three.dvd_mul.mp d).elim r3 s3)
  have AU : A∣U := by
    have h := seed_lift total_odd (dvd_mul_right r s) (dvd_refl (2^r+1))
    rw [af,uf] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) h
  have BU : B∣U := by
    have h := seed_lift total_odd (dvd_mul_left s r) (dvd_refl (2^s+1))
    rw [bf,uf] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) h
  obtain ⟨M,hM⟩ := (coprime_quotients rp sp rs ro so af bf a4 an).mul_dvd_of_dvd_of_dvd AU BU
  have ab : (A*B)%4=1 := by rw [Nat.mul_mod,a4,b4]
  rw [hM,Nat.mul_mod,ab,one_mul,Nat.mod_mod] at u4
  obtain ⟨p,pp,pM,p4⟩ := OMA.Erdos1052AllOddSeeds.factor_three_mod_four u4
  have pU : p∣U := hM ▸ dvd_mul_of_dvd_right pM (A*B)
  have p3 : p≠3 := by rintro rfl; exact un pU
  have pl : 5≤p := by have := pp.two_le; omega
  have seed : p∣2^(r*s)+1 := uf ▸ dvd_mul_of_dvd_right pU 3
  let o := orderOf (-(2:ZMod p))
  have power := OMA.Erdos1052AllOddSeeds.minus_two_power total_odd seed
  have ord := orderOf_dvd_of_pow_eq_one power
  have not_two (square : p^2∣U) : False := OMA.Erdos1052OddSeedObstructions.no_square ok pp pl
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (seed_lift odd rd (uf ▸ dvd_mul_of_dvd_right square 3)) 244) _)
  have not_r : ¬o∣r := by
    intro d
    have source := OMA.Erdos1052OneThree.seed_of_order_dvd ro d
    rw [af] at source
    have pA := (pp.dvd_mul.mp source).resolve_left (fun d3=>p3 ((prime_dvd_prime_iff_eq pp prime_three).mp d3))
    apply not_two
    rw [hM,pow_two]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left pA B) pM
  have not_s : ¬o∣s := by
    intro d
    have source := OMA.Erdos1052OneThree.seed_of_order_dvd so d
    rw [bf] at source
    have pB := (pp.dvd_mul.mp source).resolve_left (fun d3=>p3 ((prime_dvd_prime_iff_eq pp prime_three).mp d3))
    apply not_two
    rw [hM,pow_two]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right pB A) pM
  let : Fact p.Prime := ⟨pp⟩
  have square : IsSquare (-(2:ZMod p)) := by
    obtain ⟨k,hk⟩ := total_odd
    refine ⟨(-(2:ZMod p))^(k+1),?_⟩
    rw [←pow_add,show k+1+(k+1)=r*s+1 by omega,pow_succ,power,one_mul]
  have residue := (ZMod.exists_sq_eq_neg_two_iff (by omega : p≠2)).mp square
  exact ⟨p,pp,pl,seed_lift odd rd seed,Or.inr (by omega),
    OMA.Erdos1052OneThree.full_order rp sp ord not_r not_s⟩

private theorem prime_not_product {p r s : ℕ} (pp : p.Prime) (rp : r.Prime) (sp : s.Prime) : p≠r*s := by
  intro eq
  exact not_prime_of_mul_eq rfl rp.ne_one sp.ne_one (eq ▸ pp)

theorem at_most_two {a : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a) (no3 : ¬3∣a) :
    a.primeFactors.card≤2 := by
  by_contra! large
  obtain ⟨r,rm⟩ := Finset.card_pos.mp (show 0<a.primeFactors.card by omega)
  have more := Finset.card_erase_add_one rm
  obtain ⟨s,sm,t,tm,st⟩ := Finset.one_lt_card.mp (show 1<(a.primeFactors.erase r).card by omega)
  obtain ⟨sr,sm⟩ := mem_erase.mp sm
  obtain ⟨tr,tm⟩ := mem_erase.mp tm
  have info {p : ℕ} (pm : p∈a.primeFactors) : p.Prime ∧ 5≤p ∧ p∣a := by
    obtain ⟨pp,pd,_⟩ := mem_primeFactors.mp pm
    have p3 : p≠3 := fun eq => no3 (eq ▸ pd)
    have po := Nat.odd_iff.mp (odd.of_dvd_nat pd)
    exact ⟨pp,by have := pp.two_le;omega,pd⟩
  obtain ⟨rp,rl,rd⟩ := info rm
  obtain ⟨sp,sl,sd⟩ := info sm
  obtain ⟨tp,tl,td⟩ := info tm
  have prod_div {p : ℕ} (pp : p.Prime) (ne : r≠p) (pd : p∣a) : r*p∣a :=
    ((coprime_primes rp pp).mpr ne).mul_dvd_of_dvd_of_dvd rd pd
  have separated : r*s≠r*t := fun eq=>st (Nat.eq_of_mul_eq_mul_left rp.pos eq)
  let D : Finset ℕ := {r,s,t,r*s,r*t}
  have card : D.card=5 := by
    simp [D,sr.symm,tr.symm,st,separated,prime_not_product rp rp sp,prime_not_product rp rp tp,
      prime_not_product sp rp sp,prime_not_product sp rp tp,prime_not_product tp rp sp,prime_not_product tp rp tp]
  have count := order_budget ok odd (D:=D) (by
    intro d m
    simp only [D,mem_insert,mem_singleton] at m
    rcases m with h|h|h|h|h <;> subst d
    · exact OMA.Erdos1052OneThree.first_order odd rp rl rd
    · exact OMA.Erdos1052OneThree.first_order odd sp sl sd
    · exact OMA.Erdos1052OneThree.first_order odd tp tl td
    · exact mixed_order ok odd rp sp rl sl sr.symm (prod_div sp sr.symm sd)
    · exact mixed_order ok odd rp tp rl tl tr.symm (prod_div tp tr.symm td))
  omega

theorem original {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd : Odd (padicValNat 2 n)) :
    (padicValNat 2 n).primeFactors.card≤2 := by
  let a := padicValNat 2 n
  have ok := OMA.Erdos1052OddSeedOriginal.balance perfect single c3 odd
  by_cases three : 3∣a
  · have a0 : a≠0 := odd.pos.ne'
    have pos : 0<a.factorization 3 := prime_three.factorization_pos_of_dvd a0 three
    have no9 := OMA.Erdos1052TwoThreesImpossible.no_nine perfect single c3 odd
    change ¬9∣a at no9
    have upper : ¬2≤a.factorization 3 := fun h=>
      no9 ((prime_three.pow_dvd_iff_le_factorization (k:=2) a0).mpr h)
    have k : a.factorization 3=1 := by omega
    obtain ⟨r,e,rp,rl,ep,eq,_⟩ := OMA.Erdos1052OneThree.original perfect single c3 odd k
    rw [eq,Nat.primeFactors_mul (by decide : (3:ℕ)≠0) (pow_ne_zero e rp.ne_zero),
      Nat.primeFactors_pow _ ep.ne',prime_three.primeFactors,rp.primeFactors]
    simp [show (3:ℕ)≠r by omega]
  · exact at_most_two ok odd three

#print axioms mixed_order
#print axioms original
end OMA.Erdos1052PrimeSupport

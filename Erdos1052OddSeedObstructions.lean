import KernelModPower1052

/-! Squarefree component obstruction in the odd two-exponent, 3^5 branch
of the unitary-divisor equation. -/
namespace OMA.Erdos1052OddSeedObstructions
open Nat Finset OMA.KernelModPower1052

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

#print axioms excludes_263
#print axioms excludes_283
#print axioms excludes_367
#print axioms excludes_443
#print axioms excludes_449
end OMA.Erdos1052OddSeedObstructions

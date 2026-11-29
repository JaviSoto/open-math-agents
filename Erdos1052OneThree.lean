import Erdos1052TwoThreesImpossible

/-! One factor of three in the dyadic exponent leaves space for at most one
other prime divisor: each odd prime `r` forces seeds of orders `r` and `3r`. -/
namespace OMA.Erdos1052OneThree
open Nat Finset OMA.Erdos1052OddSeedObstructions OMA.Erdos1052AllOddSeeds
open private OMA.Erdos1052AllOddSeeds.minus_two_power
  OMA.Erdos1052AllOddSeeds.dyadic_budget from Erdos1052AllOddSeeds
open private OMA.Erdos1052TwoThreesImpossible.extra_seed from Erdos1052TwoThreesImpossible
open private OMA.Erdos1052OddSeedObstructions.no_square from Erdos1052OddSeedObstructions
open private OMA.Erdos1052OddSeedOriginal.balance from Erdos1052OddSeedOriginal
open private OMA.Erdos1052ThreeAdicLayers.primitive from Erdos1052ThreeAdicLayers

private theorem seed_of_order_dvd {p d : ℕ} (odd : Odd d)
    (ord : orderOf (-(2:ZMod p))∣d) : p∣2^d+1 := by
  have one := orderOf_dvd_iff_pow_eq_one.mp ord
  rw [odd.neg_pow] at one
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -one

private theorem full_order {r s o : ℕ} (rp : r.Prime) (sp : s.Prime)
    (ord : o∣r*s) (not_r : ¬o∣r) (not_s : ¬o∣s) : o=r*s := by
  obtain ⟨m,eq⟩ := ord
  by_contra improper
  have nontrivial : m≠1 := fun one=>improper (by simpa [one] using eq.symm)
  obtain ⟨q,qp,qm⟩ := Nat.exists_prime_and_dvd nontrivial
  have qr : q∣r*s := eq ▸ dvd_mul_of_dvd_right qm o
  rcases qp.dvd_mul.mp qr with first|second
  · have qeq := (prime_dvd_prime_iff_eq qp rp).mp first
    obtain ⟨k,hk⟩ := qm
    subst q
    have cancel : r*s=r*(o*k) := by rw [eq,hk]; ring
    exact not_s ⟨k,Nat.eq_of_mul_eq_mul_left rp.pos cancel⟩
  · have qeq := (prime_dvd_prime_iff_eq qp sp).mp second
    obtain ⟨k,hk⟩ := qm
    subst q
    have cancel : s*r=s*(o*k) := by rw [mul_comm s r,eq,hk]; ring
    exact not_r ⟨k,Nat.eq_of_mul_eq_mul_left sp.pos cancel⟩

/-- The second seed has full order `3r`, using the squarefree balance to
exclude reuse of a seed from the smaller divisor `r`. -/
private theorem second_seed {a r : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a)
    (rp : r.Prime) (rl : 5≤r) (trd : 3*r∣a) :
    ∃ p, p.Prime ∧ 5≤p ∧ p%8=3 ∧ p∣2^a+1 ∧ orderOf (-(2:ZMod p))=3*r := by
  have ro := rp.odd_of_ne_two (by omega)
  obtain ⟨p,pp,pl,p8,_,ps,repeat_seed⟩ := OMA.Erdos1052TwoThreesImpossible.extra_seed rp rl
  let o := orderOf (-(2:ZMod p))
  have ord := orderOf_dvd_of_pow_eq_one
    (OMA.Erdos1052AllOddSeeds.minus_two_power ((by decide : Odd 3).mul ro) ps)
  have not_r : ¬o∣r := by
    intro d
    have sq := seed_lift odd trd (repeat_seed (seed_of_order_dvd ro d))
    exact OMA.Erdos1052OddSeedObstructions.no_square ok pp pl
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left sq 244) _)
  have not_three : ¬o∣3 := by
    intro d
    have seed := seed_of_order_dvd (by decide : Odd 3) d
    have three := (prime_dvd_prime_iff_eq pp prime_three).mp
      (pp.dvd_of_dvd_pow (show p∣3^2 from seed))
    omega
  exact ⟨p,pp,pl,p8,seed_lift odd trd ps,full_order prime_three rp ord not_three not_r⟩

def ExceptionalOrder (a d : ℕ) : Prop :=
  ∃ p, p.Prime ∧ 5≤p ∧ p∣2^a+1 ∧ (p%3=2 ∨ p%8=3) ∧ orderOf (-(2:ZMod p))=d

theorem order_budget {a : ℕ} {P D : Finset ℕ} (ok : Balance a P) (odd : Odd a)
    (orders : ∀ d∈D, ExceptionalOrder a d) : D.card+a.factorization 3≤4 := by
  classical
  let f (d : ℕ) := if h:d∈D then Classical.choose (orders d h) else 0
  have property {d : ℕ} (m : d∈D) : (f d).Prime ∧ 5≤f d ∧ f d∣2^a+1 ∧
      (f d%3=2 ∨ f d%8=3) ∧ orderOf (-(2:ZMod (f d)))=d := by
    have chosen : f d=Classical.choose (orders d m) := by simp only [f,dif_pos m]
    rw [chosen]
    exact Classical.choose_spec (orders d m)
  have inject : Set.InjOn f D := by
    intro d dm e em eq
    exact ((property dm).2.2.2.2.symm.trans (congrArg (fun p=>orderOf (-(2:ZMod p))) eq)).trans
      (property em).2.2.2.2
  have bound := exceptional_budget ok odd (S:=D.image f) (by
    intro p pm
    obtain ⟨d,dm,rfl⟩ := mem_image.mp pm
    obtain ⟨prime,large,div,residue,_⟩ := property dm
    exact ⟨prime,large,div,residue⟩)
  simpa only [Finset.card_image_of_injOn inject] using bound

private theorem first_order {a r : ℕ} (odd : Odd a) (rp : r.Prime) (rl : 5≤r) (rd : r∣a) :
    ExceptionalOrder a r := by
  obtain ⟨x,xp,xl,x8,xd,xo⟩ := primitive_three_mod_eight rp rl
  exact ⟨x,xp,xl,seed_lift odd rd xd,Or.inr x8,xo⟩

private theorem second_order {a r : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a)
    (rp : r.Prime) (rl : 5≤r) (rd : 3*r∣a) : ExceptionalOrder a (3*r) := by
  obtain ⟨x,xp,xl,x8,xd,xo⟩ := second_seed ok odd rp rl rd
  exact ⟨x,xp,xl,xd,Or.inr x8,xo⟩

private theorem not_three_mul {r s : ℕ} (rp : r.Prime) (large : 5≤r) : r≠3*s := by
  intro eq
  have three : 3∣r := eq ▸ dvd_mul_right 3 s
  have same := (prime_dvd_prime_iff_eq prime_three rp).mp three
  omega

theorem unique_prime_divisor {a r s : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a)
    (v3 : a.factorization 3=1) (rp : r.Prime) (rl : 5≤r) (rd : r∣a)
    (sp : s.Prime) (sl : 5 ≤ s) (sd : s∣a) : r=s := by
  by_contra different
  have three : 3∣a := (prime_three.dvd_iff_one_le_factorization odd.pos.ne').mpr v3.ge
  have multiply {t : ℕ} (tp : t.Prime) (tl : 5≤t) (td : t∣a) : 3*t∣a :=
    ((coprime_primes prime_three tp).mpr (by omega)).mul_dvd_of_dvd_of_dvd three td
  let D : Finset ℕ := {r,3*r,s,3*s}
  have card : D.card=4 := by
    have rr := not_three_mul (s:=r) rp rl
    have rs := not_three_mul (s:=s) rp rl
    have sr := not_three_mul (s:=r) sp sl
    have ss := not_three_mul (s:=s) sp sl
    have rrss : 3*r≠3*s := by omega
    simp [D,rr,rs,sr.symm,ss,different,rrss]
  have bound := order_budget ok odd (D:=D) (by
    intro d member
    simp only [D,mem_insert,mem_singleton] at member
    rcases member with h|h|h|h <;> subst d
    · exact first_order odd rp rl rd
    · exact second_order ok odd rp rl (multiply rp rl rd)
    · exact first_order odd sp sl sd
    · exact second_order ok odd sp sl (multiply sp sl sd))
  omega

private theorem excludes_three {P : Finset ℕ} (ok : Balance 3 P) : False := by
  have first := core ok
  have second := child ok first (by decide : Nat.Prime 31) (by decide) (by decide)
  have sub : ({31,61}:Finset ℕ)⊆P := by
    intro p pm
    simp only [mem_insert,mem_singleton] at pm
    rcases pm with rfl|rfl <;> assumption
  have powers : 2^6∣∏ p∈P,(p+1) :=
    (by decide : 2^6∣∏ p∈({31,61}:Finset ℕ),(p+1)).trans (prod_dvd_prod_of_subset _ _ _ sub)
  have cap := OMA.Erdos1052AllOddSeeds.dyadic_budget ok powers
  omega

private theorem two_layer_cap {a p e : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a)
    (v3 : a.factorization 3=1) (pp : p.Prime) (pl : 5≤p) (p3 : p%3=2) (form : a=3*p^e) : e≤2 := by
  by_contra! excess
  have dp (j : ℕ) (jle : j≤e) : p^j∣a := form ▸ dvd_mul_of_dvd_right (pow_dvd_pow p jle) 3
  have po := pp.odd_of_ne_two (by omega)
  have order (j : ℕ) (jp : 0<j) (jle : j≤e) : ExceptionalOrder a (p^j) := by
    obtain ⟨x,xp,xl,x3,xd,xo⟩ := OMA.Erdos1052ThreeAdicLayers.primitive pp po pl p3 jp
    exact ⟨x,xp,xl,seed_lift odd (dp j jle) xd,Or.inl x3,xo⟩
  have mult : 3*p∣a := form ▸ Nat.mul_dvd_mul (dvd_refl 3) (dvd_pow_self p (by omega))
  have nonthree (j : ℕ) : p^j≠3*p := by
    intro same
    have div : 3∣p^j := same ▸ dvd_mul_right 3 p
    have pc := (prime_dvd_prime_iff_eq prime_three pp).mp (prime_three.dvd_of_dvd_pow div)
    omega
  have ne {i j : ℕ} (diff : i≠j) : p^i≠p^j := fun eq=>diff ((pow_right_injective₀ pp.pos pp.ne_one) eq)
  let D : Finset ℕ := {p^1,p^2,p^3,3*p}
  have card : D.card=4 := by
    have u12 : p≠p^2 := by simpa only [pow_one] using ne (by decide : (1:ℕ)≠2)
    have u13 : p≠p^3 := by simpa only [pow_one] using ne (by decide : (1:ℕ)≠3)
    have u23 := ne (by decide : (2:ℕ)≠3)
    have pmore : p≠3*p := by simpa only [pow_one] using nonthree 1
    simp [D,u12,u13,pmore,u23,nonthree 2,nonthree 3]
  have bound := order_budget ok odd (D:=D) (by
    intro d m
    simp only [D,mem_insert,mem_singleton] at m
    rcases m with h|h|h|h <;> subst d
    · exact order 1 (by decide) (by omega)
    · exact order 2 (by decide) (by omega)
    · exact order 3 (by decide) (by omega)
    · exact second_order ok odd pp pl mult)
  omega

theorem original {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd : Odd (padicValNat 2 n))
    (v3 : (padicValNat 2 n).factorization 3=1) :
    ∃ p e : ℕ, p.Prime ∧ 5≤p ∧ 0<e ∧ padicValNat 2 n=3*p^e ∧ (p%3=2 → e≤2) := by
  let a := padicValNat 2 n
  change a.factorization 3=1 at v3
  have ok := OMA.Erdos1052OddSeedOriginal.balance perfect single c3 odd
  have a0 : a≠0 := odd.pos.ne'
  have three : 3∈a.primeFactors := mem_primeFactors.mpr ⟨prime_three,
    (prime_three.dvd_iff_one_le_factorization a0).mpr v3.ge,a0⟩
  let R := a.primeFactors.erase 3
  have info {r : ℕ} (rm : r∈R) : r.Prime ∧ 5≤r ∧ r∣a := by
    obtain ⟨r3,m⟩ := mem_erase.mp rm
    obtain ⟨rp,rd,_⟩ := mem_primeFactors.mp m
    have od := Nat.odd_iff.mp (odd.of_dvd_nat rd)
    have large : 5≤r := by have := rp.two_le; omega
    exact ⟨rp,large,rd⟩
  have cap : R.card≤1 := by
    by_contra! high
    obtain ⟨r,rm,s,sm,different⟩ := Finset.one_lt_card.mp high
    obtain ⟨rp,rl,rd⟩ := info rm
    obtain ⟨sp,sl,sd⟩ := info sm
    exact different (unique_prime_divisor ok odd v3 rp rl rd sp sl sd)
  have prod := prod_primeFactors_pow_factorization a0
  rw [←insert_erase three] at prod
  change a=∏ p∈insert 3 R,p^a.factorization p at prod
  rw [prod_insert (notMem_erase 3 a.primeFactors),v3,pow_one] at prod
  change a=3*(∏ p∈R,p^a.factorization p) at prod
  have nonempty : R.Nonempty := by
    by_contra empty
    have a3 : a=3 := by simpa [Finset.not_nonempty_iff_eq_empty.mp empty] using prod
    change Balance a _ at ok
    exact excludes_three (a3 ▸ ok)
  have one : R.card=1 := by have := Finset.card_pos.mpr nonempty; omega
  obtain ⟨p,only⟩ := Finset.card_eq_one.mp one
  have pm : p∈R := by simp [only]
  obtain ⟨pp,pl,pd⟩ := info pm
  have positive := pp.factorization_pos_of_dvd a0 pd
  rw [only,prod_singleton] at prod
  exact ⟨p,a.factorization p,pp,pl,positive,prod,
    fun p3=>two_layer_cap ok odd v3 pp pl p3 prod⟩

#print axioms unique_prime_divisor
#print axioms original
end OMA.Erdos1052OneThree

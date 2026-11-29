import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! The three-column of the unitary divisor product is already exhausted by 5
in the 11-only branch. It forces the parity of the number of remaining primes. -/
namespace OMA.Erdos1052ElevenParity
open Nat Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private def term (n p : ℕ) : ℕ := 1+p^n.factorization p

theorem ledger {n r : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (r2 : r ≠ 2) :
    ∑ p∈n.primeFactors, (term n p).factorization r = n.factorization r := by
  have nn (p : ℕ) (_ : p∈n.primeFactors) : term n p ≠ 0 := by unfold term; omega
  rw [←Nat.factorization_prod_apply nn]
  unfold term
  rw [prod_eq_two_mul perfect, Nat.factorization_mul (by decide : 2 ≠ 0) perfect.2.ne',
      Finsupp.add_apply, prime_two.factorization, Finsupp.single_eq_of_ne r2, zero_add]

private theorem from_term {n p q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (pm : p ∈ n.primeFactors) (qp : q.Prime) (q2 : q ≠ 2) (d : q ∣ term n p) :
    q ∈ n.primeFactors := by
  have t := d.trans (Finset.dvd_prod_of_mem (term n) pm)
  unfold term at t
  rw [prod_eq_two_mul perfect] at t
  have no : ¬q ∣ 2 := fun v => q2 ((prime_dvd_prime_iff_eq qp prime_two).mp v)
  exact mem_primeFactors.mpr ⟨qp, (qp.dvd_mul.mp t).resolve_left no, perfect.2.ne'⟩

private theorem simple {n p : ℕ} (nn : n ≠ 0)
    (unique : ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=11)
    (pm : p ∈ n.primeFactors) (p2 : p ≠ 2) (p11 : p ≠ 11) : n.factorization p = 1 := by
  have pp := prime_of_mem_primeFactors pm
  have lower := (pp.dvd_iff_one_le_factorization nn).mp (dvd_of_mem_primeFactors pm)
  by_contra! ne
  have two : 2 ≤ n.factorization p := by omega
  exact p11 ((unique p).mp ⟨pp,p2,(pp.pow_dvd_iff_le_factorization nn).mpr two⟩)

private theorem small {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=11)
    (a : n.factorization 2 % 4 = 2) :
    3 ∈ n.primeFactors ∧ 5 ∈ n.primeFactors ∧ n.factorization 3=1 ∧ n.factorization 5=1 := by
  have two : 2∈n.primeFactors := mem_primeFactors.mpr ⟨prime_two,
    (prime_two.dvd_iff_one_le_factorization perfect.2.ne').mpr (by omega),perfect.2.ne'⟩
  have shape : n.factorization 2=2*(2*(n.factorization 2/4)+1) := by omega
  have tOdd : Odd (2*(n.factorization 2/4)+1) := ⟨_,rfl⟩
  have root : 5 ∣ term n 2 := by
    unfold term
    rw [shape,pow_mul,add_comm 1]
    change 4+1 ∣ 4^(2*(n.factorization 2/4)+1)+1
    simpa only [one_pow] using tOdd.nat_add_dvd_pow_add_pow 4 1
  have five := from_term perfect two (by decide : Nat.Prime 5) (by decide) root
  have e5 := simple perfect.2.ne' unique five (by decide) (by decide)
  have three := from_term perfect five prime_three (by decide)
    (show 3 ∣ term n 5 by simp [term,e5])
  exact ⟨three,five,simple perfect.2.ne' unique three (by decide) (by decide),e5⟩

theorem other_prime {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=11)
    (a : n.factorization 2%4=2) (pm : p ∈ n.primeFactors)
    (p2 : p ≠ 2) (p3 : p ≠ 3) (p5 : p ≠ 5) (p11 : p ≠ 11) : p%3=1 := by
  obtain ⟨_,five,e3,e5⟩ := small perfect unique a
  let weight := fun q => (term n q).factorization 3
  have total : ∑ q∈n.primeFactors, weight q = 1 := (ledger perfect (r:=3) (by decide)).trans e3
  have fiveWeight : weight 5=1 := by
    dsimp [weight,term]
    rw [e5]
    norm_num [show (1+5:ℕ)=3*2 by decide, Nat.factorization_mul (by decide : (3:ℕ)≠0)
      (by decide : (2:ℕ)≠0), Finsupp.add_apply]
  have rest := sum_erase_add n.primeFactors weight five
  rw [total,fiveWeight] at rest
  have upper := single_le_sum (f:=weight) (fun _ _=>Nat.zero_le _) (mem_erase.mpr ⟨p5,pm⟩)
  have zero : weight p=0 := by omega
  have gp := prime_of_mem_primeFactors pm
  have no : p%3≠0 := fun eq => p3 ((prime_dvd_prime_iff_eq prime_three gp).1 (dvd_of_mod_eq_zero eq)).symm
  by_contra! wrong
  have d : 3 ∣ term n p := by
    unfold term
    rw [simple perfect.2.ne' unique pm p2 p11,pow_one]
    have eq : p%3=2 := by omega
    exact dvd_of_mod_eq_zero (by omega)
  have ge := (prime_three.dvd_iff_one_le_factorization (show term n p≠0 by unfold term; omega)).mp d
  change 1≤weight p at ge
  omega

theorem rank_odd {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=11)
    (a : n.factorization 2%4=2) (e : n.factorization 11%4=2) : Odd n.primeFactors.card := by
  obtain ⟨three,five,e3,e5⟩ := small perfect unique a
  let P := (n.primeFactors.erase 5).erase 3
  have three' : 3∈n.primeFactors.erase 5 := mem_erase.mpr ⟨by decide,three⟩
  let lhs := ∏ p∈P, term n p
  let rhs := ∏ p∈P, p^n.factorization p
  have left : lhs * 4 * 6 = 2*n := by
    have h := prod_eq_two_mul perfect
    change ∏ p∈n.primeFactors, term n p = 2*n at h
    rw [←prod_erase_mul _ (term n) five, ←prod_erase_mul _ (term n) three'] at h
    simpa only [lhs,P,term,e3,e5,pow_one,show 1+3=4 by decide,show 1+5=6 by decide] using h
  have right : rhs * 3 * 5 = n := by
    have h : ∏ p∈n.primeFactors, p^n.factorization p = n := by
      rw [←Nat.prod_factorization_eq_prod_primeFactors]
      exact Nat.prod_factorization_pow_eq_self perfect.2.ne'
    rw [←prod_erase_mul _ (fun p=>p^n.factorization p) five,
      ←prod_erase_mul _ (fun p=>p^n.factorization p) three'] at h
    simpa only [e3,e5,pow_one] using h
  have rel : 4*lhs = 5*rhs := by omega
  have vals {p : ℕ} (hp : p∈P) : (p:ZMod 3)^n.factorization p=1 := by
    have ne3 := (mem_erase.mp hp).1
    have ne5 := (mem_erase.mp (mem_erase.mp hp).2).1
    have mem := (mem_erase.mp (mem_erase.mp hp).2).2
    by_cases h2 : p=2
    · subst p
      have ev : Even (n.factorization 2) := ⟨n.factorization 2/2, by omega⟩
      change (2:ZMod 3)^n.factorization 2=1
      rw [show (2:ZMod 3)=-1 by decide,ev.neg_pow,one_pow]
    by_cases h11 : p=11
    · subst p
      have ev : Even (n.factorization 11) := ⟨n.factorization 11/2, by omega⟩
      change (11:ZMod 3)^n.factorization 11=1
      rw [show (11:ZMod 3)=-1 by decide,ev.neg_pow,one_pow]
    have mod := other_prime perfect unique a mem h2 ne3 ne5 h11
    have cast : (p:ZMod 3)=1 := by
      rw [←ZMod.natCast_mod p 3,mod]
      rfl
    rw [cast,one_pow]
  have q1 : (rhs:ZMod 3)=1 := by
    dsimp [rhs]
    push_cast
    exact prod_eq_one (fun _ h=>vals h)
  have q2 : (lhs:ZMod 3)=(-1)^P.card := by
    dsimp [lhs]
    push_cast [term]
    rw [←prod_const]
    apply prod_congr rfl
    intro p hp
    rw [vals hp]
    decide
  have z := congrArg (fun u:ℕ => (u:ZMod 3)) rel
  push_cast at z
  rw [q1,q2,show (4:ZMod 3)=1 by decide, one_mul, mul_one,show (5:ZMod 3)=-1 by decide] at z
  have odd : Odd P.card := by
    rcases Nat.even_or_odd P.card with ev | od
    · rw [ev.neg_pow,one_pow] at z
      exact ((by decide : (1:ZMod 3)≠-1) z).elim
    · exact od
  have size : P.card+2=n.primeFactors.card := by
    dsimp [P]
    rw [card_erase_of_mem three',card_erase_of_mem five]
    have a : 0<(n.primeFactors.erase 5).card := card_pos.mpr ⟨_,three'⟩
    rw [card_erase_of_mem five] at a
    omega
  obtain ⟨k,hk⟩ := odd
  exact ⟨k+1, by omega⟩

theorem tail_even {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=11)
    (a : n.factorization 2%4=2) (e : n.factorization 11%4=2) (d7 : 7∣n) :
    Even ((n.primeFactors.filter fun p=>11<p ∧ n.factorization p=1).card) := by
  obtain ⟨three,five,_,_⟩ := small perfect unique a
  have nn := perfect.2.ne'
  have mem {p : ℕ} (pp : p.Prime) (pos : 1≤n.factorization p) : p∈n.primeFactors :=
    mem_primeFactors.mpr ⟨pp,(pp.dvd_iff_one_le_factorization nn).mpr pos,nn⟩
  have two := mem prime_two (by omega)
  have eleven := mem (by decide : Nat.Prime 11) (by omega)
  have seven : 7∈n.primeFactors := mem_primeFactors.mpr ⟨by decide,d7,nn⟩
  have smallPart : n.primeFactors.filter (fun p=>p≤11) = {2,3,5,7,11} := by
    ext p
    constructor
    · intro h
      obtain ⟨hp,le⟩ := mem_filter.mp h
      have pp := prime_of_mem_primeFactors hp
      interval_cases p <;> norm_num at pp <;> decide
    · intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl
      all_goals exact mem_filter.mpr ⟨by assumption,by decide⟩
  have tailPart : (n.primeFactors.filter fun p=>11<p ∧ n.factorization p=1) =
      n.primeFactors.filter (fun p=>¬p≤11) := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨hp,large,_⟩
      exact ⟨hp,by omega⟩
    · rintro ⟨hp,large⟩
      exact ⟨hp,by omega,simple nn unique hp (by omega) (by omega)⟩
  have counts := Finset.card_filter_add_card_filter_not
    (s:=n.primeFactors) (fun p=>p≤11)
  rw [smallPart,←tailPart] at counts
  change (5:ℕ) + _ = _ at counts
  obtain ⟨j,hj⟩ := rank_odd perfect unique a e
  refine ⟨j-2,?_⟩
  omega

/-- A squarefree prime in n has at most one donor in the unitary product. -/
theorem unique_donor {n r p q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (rp : r.Prime)
    (r2 : r ≠ 2) (once : n.factorization r=1) (pm : p∈n.primeFactors)
    (qm : q∈n.primeFactors) (pq : p≠q) : ¬(r∣term n p ∧ r∣term n q) := by
  rintro ⟨dp,dq⟩
  let weight := fun z => (term n z).factorization r
  have total : ∑ z∈n.primeFactors, weight z = 1 := (ledger perfect r2).trans once
  have pw : 1≤weight p := (rp.dvd_iff_one_le_factorization (show term n p≠0 by unfold term; omega)).mp dp
  have qw : 1≤weight q := (rp.dvd_iff_one_le_factorization (show term n q≠0 by unfold term; omega)).mp dq
  have cut := sum_erase_add n.primeFactors weight pm
  have upper := single_le_sum (f:=weight) (fun _ _=>Nat.zero_le _) (mem_erase.mpr ⟨pq.symm,qm⟩)
  omega

theorem distinct_seven_branches {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=11) (seven : 7 ∣ n) :
    ¬(223∣n ∧ 307∣n) := by
  rintro ⟨l,r⟩
  have pos := perfect.2.ne'
  have lmem : 223∈n.primeFactors := mem_primeFactors.mpr ⟨by norm_num,l,pos⟩
  have rmem : 307∈n.primeFactors := mem_primeFactors.mpr ⟨by norm_num,r,pos⟩
  have smem : 7∈n.primeFactors := mem_primeFactors.mpr ⟨by decide,seven,pos⟩
  exact unique_donor perfect (by decide : Nat.Prime 7) (by decide)
    (simple pos unique smem (by decide) (by decide)) lmem rmem (by decide)
    ⟨by simp [term,simple pos unique lmem (by decide) (by decide)],
     by simp [term,simple pos unique rmem (by decide) (by decide)]⟩

#print axioms ledger
#print axioms other_prime
#print axioms rank_odd
#print axioms tail_even
#print axioms distinct_seven_branches
end OMA.Erdos1052ElevenParity

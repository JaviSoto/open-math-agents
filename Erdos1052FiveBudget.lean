import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! The weight in the 5-column, including a saturated 257 supplier
and the resulting descending prime chain. -/
namespace OMA.Erdos1052FiveBudget
open Nat Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private def sources (n : ℕ) := (n.primeFactors.erase 2).erase 5
private def value (n p : ℕ) := 1+p^n.factorization p
private def five (n p : ℕ) := (value n p).factorization 5

theorem five_budget {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (root : 4 ∣ n.factorization 2) :
    ∑ p ∈ (n.primeFactors.erase 2).erase 5, (1+p^n.factorization p).factorization 5 =
      n.factorization 5 := by
  have root_zero : five n 2=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have z := (ZMod.natCast_eq_zero_iff _ _).2 h
    obtain ⟨j,hj⟩ := root
    have power : (2:ZMod 5)^n.factorization 2=1 := by
      rw [hj,pow_mul,show (2:ZMod 5)^4=1 by decide,one_pow]
    change ((1+2^n.factorization 2:ℕ):ZMod 5)=0 at z
    push_cast at z
    rw [power] at z
    norm_num at z
    exact (by decide : (2:ZMod 5)≠0) z
  have diagonal : five n 5=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have z := (ZMod.natCast_eq_zero_iff _ _).2 h
    change ((1+5^n.factorization 5:ℕ):ZMod 5)=0 at z
    push_cast at z
    rcases Nat.eq_zero_or_pos (n.factorization 5) with e|e
    · rw [e,pow_zero] at z
      norm_num at z
      exact (by decide : (2:ZMod 5)≠0) z
    · rw [show (5:ZMod 5)=0 by decide,zero_pow e.ne'] at z
      norm_num at z
      exact (by decide : (1:ZMod 5)≠0) z
  have total : ∑ p∈n.primeFactors, five n p = n.factorization 5 := by
    have nn (p : ℕ) (_ : p∈n.primeFactors) : value n p≠0 := by unfold value; omega
    unfold five
    rw [←Nat.factorization_prod_apply nn]
    unfold value
    rw [prod_eq_two_mul perfect,Nat.factorization_mul (by decide : 2≠0) perfect.2.ne',
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣2),zero_add]
  change ∑ p∈sources n, five n p = n.factorization 5
  rwa [sources,Finset.sum_erase _ diagonal,Finset.sum_erase _ root_zero]

private theorem lift_double {p e : ℕ} (he : e%4=2) : 1+p^2 ∣ 1+p^e := by
  have decomp : e=2*(2*(e/4)+1) := by omega
  have parity : Odd (2*(e/4)+1) := ⟨e/4,rfl⟩
  rw [decomp,pow_mul,add_comm 1 (p^2),add_comm 1 ((p^2)^(2*(e/4)+1))]
  simpa only [one_pow] using parity.nat_add_dvd_pow_add_pow (p^2) 1

theorem valuation257 {e : ℕ} (he : e%4=2) :
    (1+257^e).factorization 5=2+e.factorization 5 := by
  have prime : Nat.Prime 5 := by decide
  let _ : Fact (Nat.Prime 5) := ⟨prime⟩
  let t := 2*(e/4)+1
  have shape : e=2*t := by dsimp [t]; omega
  have odd : Odd t := ⟨e/4,rfl⟩
  have pos : t≠0 := by dsimp [t]; omega
  have norm : padicValNat 5 (257^2+1)=2 := by
    rw [←Nat.factorization_def _ prime]
    have nz : (257^2+1:ℕ)≠0 := by decide
    have lo := (prime.pow_dvd_iff_le_factorization (k:=2) nz).mp (by decide)
    have hi : ¬3≤(257^2+1:ℕ).factorization 5 := fun h =>
      (by decide : ¬5^3∣257^2+1) ((prime.pow_dvd_iff_le_factorization nz).mpr h)
    omega
  have zero2 : padicValNat 5 2=0 := by
    rw [←Nat.factorization_def _ prime]
    exact Nat.factorization_eq_zero_of_not_dvd (by decide)
  have v := padicValNat.pow_add_pow (p:=5) (x:=257^2) (y:=1) (n:=t)
    (by decide) (by decide) (by decide) odd
  rw [one_pow,norm] at v
  have val : padicValNat 5 e=padicValNat 5 t := by
    rw [shape,padicValNat.mul (by decide : 2≠0) pos,zero2,zero_add]
  rw [Nat.factorization_def _ prime,Nat.factorization_def _ prime,val]
  conv_lhs => rw [shape,pow_mul,add_comm 1]
  exact v

private theorem saturation {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (root : 4 ∣ n.factorization 2) (e5 : n.factorization 5=2)
    (e257 : n.factorization 257%4=2) :
    five n 257=2 ∧ ∀ p∈sources n, p≠257 → five n p=0 := by
  have p257 : Nat.Prime 257 := by norm_num
  have pos : 1≤n.factorization 257 := by omega
  have mem : 257∈sources n :=
    mem_erase.mpr ⟨by decide,mem_erase.mpr ⟨by decide,mem_primeFactors.mpr
      ⟨p257,(p257.dvd_iff_one_le_factorization perfect.2.ne').mpr pos,perfect.2.ne'⟩⟩⟩
  have dv : 5^2∣value n 257 := dvd_trans (by decide) (lift_double e257)
  have nz : value n 257≠0 := by unfold value; positivity
  have claimed : 2≤five n 257 :=
    ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization nz).mp dv
  have total := five_budget perfect root
  change ∑ p∈sources n, five n p = n.factorization 5 at total
  rw [e5] at total
  have add := Finset.sum_erase_add (sources n) (five n) mem
  rw [total] at add
  have z : ∑ p∈(sources n).erase 257, five n p = 0 := by omega
  refine ⟨by omega,?_⟩
  intro p hp ne
  have le := Finset.single_le_sum (f:=five n) (fun i _=>Nat.zero_le (five n i))
    (mem_erase.mpr ⟨ne,hp⟩)
  exact Nat.eq_zero_of_le_zero (le.trans_eq z)

theorem no_second_five {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (root : 4 ∣ n.factorization 2) (e5 : n.factorization 5=2)
    (e257 : n.factorization 257%4=2) (hp : p∈n.primeFactors)
    (p2 : p≠2) (p5 : p≠5) (p257 : p≠257) :
    ¬5∣1+p^n.factorization p := by
  have zero := (saturation perfect root e5 e257).2 p (mem_erase.mpr ⟨p5,mem_erase.mpr ⟨p2,hp⟩⟩) p257
  intro d
  have lower := ((by decide : Nat.Prime 5).dvd_iff_one_le_factorization
    (show value n p≠0 by unfold value; omega)).mp d
  change 1≤five n p at lower
  omega

theorem supplier_exponent {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (root : 4 ∣ n.factorization 2) (e5 : n.factorization 5=2)
    (e257 : n.factorization 257%4=2) : ¬5∣n.factorization 257 := by
  have h := (saturation perfect root e5 e257).1
  change (1+257^n.factorization 257).factorization 5=2 at h
  rw [valuation257 e257] at h
  intro d
  have nz : n.factorization 257≠0 := by omega
  have lower := ((by decide : Nat.Prime 5).dvd_iff_one_le_factorization nz).mp d
  omega

private theorem child {n p q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (qp : q.Prime) (q2 : q≠2) (d : q∣value n p) :
    q∈n.primeFactors := by
  have z := d.trans (Finset.dvd_prod_of_mem (value n) hp)
  unfold value at z
  rw [prod_eq_two_mul perfect] at z
  have no : ¬q∣2 := fun h=>q2 ((prime_dvd_prime_iff_eq qp prime_two).mp h)
  exact mem_primeFactors.mpr ⟨qp,(qp.dvd_mul.mp z).resolve_left no,perfect.2.ne'⟩

theorem chain257 {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (root : 4∣n.factorization 2) (e5 : n.factorization 5=2)
    (e257 : n.factorization 257%4=2)
    (even : ∀ q∈n.primeFactors, q%3=2 → n.factorization q%2=0) :
    2≤n.factorization 1321 ∨ 2≤n.factorization 661 ∨ 2≤n.factorization 331 ∨
      (4≤n.factorization 83 ∧ 4∣n.factorization 83) := by
  have mem {p : ℕ} (pr : p.Prime) (pos : 1≤n.factorization p) : p∈n.primeFactors :=
    mem_primeFactors.mpr ⟨pr,(pr.dvd_iff_one_le_factorization perfect.2.ne').mpr pos,perfect.2.ne'⟩
  have positive {p : ℕ} (h : p∈n.primeFactors) : 1≤n.factorization p :=
    ((prime_of_mem_primeFactors h).dvd_iff_one_le_factorization perfect.2.ne').mp (dvd_of_mem_primeFactors h)
  have q257 := mem (by norm_num : Nat.Prime 257) (by omega)
  have q1321 := child perfect q257 (by norm_num : Nat.Prime 1321) (by decide)
    (dvd_trans (by decide : 1321∣1+257^2) (lift_double e257))
  by_cases one1321 : n.factorization 1321=1
  · have q661 := child perfect q1321 (by norm_num : Nat.Prime 661) (by decide)
      (by unfold value; rw [one1321]; decide)
    by_cases one661 : n.factorization 661=1
    · have q331 := child perfect q661 (by norm_num : Nat.Prime 331) (by decide)
        (by unfold value; rw [one661]; decide)
      by_cases one331 : n.factorization 331=1
      · have q83 := child perfect q331 (by norm_num : Nat.Prime 83) (by decide)
          (by unfold value; rw [one331]; decide)
        have even83 := even 83 q83 (by decide)
        have no83 := no_second_five perfect root e5 e257 q83 (by decide) (by decide) (by decide)
        have mod : n.factorization 83%4≠2 := fun h =>
          no83 (dvd_trans (by decide : 5∣1+83^2) (lift_double h))
        have pos := positive q83
        exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))
      · exact Or.inr (Or.inr (Or.inl (by have := positive q331; omega)))
    · exact Or.inr (Or.inl (by have := positive q661; omega))
  · exact Or.inl (by have := positive q1321; omega)

#print axioms five_budget
#print axioms valuation257
#print axioms no_second_five
#print axioms supplier_exponent
#print axioms chain257
end OMA.Erdos1052FiveBudget

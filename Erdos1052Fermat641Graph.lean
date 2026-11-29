import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! A single odd column of the factor-parity graph forces an actual
neighbor, and the 641 column can be decided at the root. -/
namespace OMA.Erdos1052Fermat641Graph
open Nat Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem odd_neighbor {n r p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (mem : r∈n.primeFactors) (pr : p.Prime) (p2 : p≠2)
    (even : Even (n.factorization p)) (source : Odd ((1+r^n.factorization r).factorization p)) :
    ∃ s∈n.primeFactors, s≠r ∧ Odd ((1+s^n.factorization s).factorization p) := by
  let f (s : ℕ) := (1+s^n.factorization s).factorization p
  have hF (s : ℕ) (_ : s∈n.primeFactors) : 1+s^n.factorization s≠0 := by positivity
  have nd : ¬p∣2 := fun hd => p2 ((prime_dvd_prime_iff_eq pr prime_two).mp hd)
  have total : (∑ s∈n.primeFactors,f s)=n.factorization p := by
    rw [←Nat.factorization_prod_apply hF,prod_eq_two_mul perfect,
      Nat.factorization_mul (by decide : 2≠0) perfect.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
  have leftover : Odd (∑ s∈n.primeFactors.erase r,f s) := by
    have parity := Nat.even_iff.mp (total.symm ▸ even)
    have one : f r%2=1 := Nat.odd_iff.mp source
    rw [←sum_erase_add _ _ mem] at parity
    exact Nat.odd_iff.mpr (by omega)
  have positive := Nat.odd_iff.mp ((Finset.odd_sum_iff_odd_card_odd f).mp leftover)
  have nonempty : 0<((n.primeFactors.erase r).filter (fun s=>Odd (f s))).card := by omega
  obtain ⟨s,hs⟩ := Finset.card_pos.mp nonempty
  obtain ⟨hs,odd⟩ := mem_filter.mp hs
  exact ⟨s,(mem_erase.mp hs).2,(mem_erase.mp hs).1,odd⟩

private theorem prime641 : Nat.Prime 641 := by norm_num

theorem fermat_multiplicity {p d a : ℕ} (prime : p.Prime) (p2 : p≠2)
    (d0 : d≠0) (modulo : a%(2*d)=d) (pd : ¬p∣d)
    (single : padicValNat p (2^d+1)=1) :
    (2^a+1).factorization p=1+a.factorization p := by
  let : Fact p.Prime := ⟨prime⟩
  let k := a/(2*d)
  have form : a=d*(2*k+1) := by
    calc
      a = a%(2*d)+(2*d)*k := (Nat.mod_add_div a (2*d)).symm
      _ = d*(2*k+1) := by rw [modulo]; ring
  have odd : Odd (2*k+1) := ⟨k,rfl⟩
  have n0 : 2*k+1≠0 := by omega
  have pdiv : p∣2^d+1 := by
    apply Nat.dvd_of_factorization_pos
    rw [Nat.factorization_def _ prime, single]
    decide
  have pn2 : ¬p∣2^d := fun hd => p2 ((prime_dvd_prime_iff_eq prime prime_two).mp (prime.dvd_of_dvd_pow hd))
  have plain : padicValNat p d=0 := by
    rw [←Nat.factorization_def _ prime, Nat.factorization_eq_zero_of_not_dvd pd]
  have lte := padicValNat.pow_add_pow (p:=p) (x:=2^d) (y:=1) (n:=2*k+1)
    (prime.odd_of_ne_two p2) pdiv pn2 odd
  rw [one_pow,single] at lte
  rw [Nat.factorization_def _ prime,Nat.factorization_def _ prime,form,pow_mul,
    padicValNat.mul d0 n0,plain,zero_add]
  exact lte

theorem multiplicity {a : ℕ} (mod64 : a%64=32) :
    (2^a+1).factorization 641=1+a.factorization 641 :=
  fermat_multiplicity (d:=32) prime641 (by decide) (by decide) mod64 (by decide) (by decide +kernel)

theorem multiplicity_second {a : ℕ} (prime : Nat.Prime 67280421310721) (mod128 : a%128=64) :
    (2^a+1).factorization 67280421310721=1+a.factorization 67280421310721 :=
  fermat_multiplicity (d:=64) prime (by decide) (by decide) mod128 (by decide) (by decide +kernel)

theorem root_column {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (prime : p.Prime) (p2 : p≠2)
    (apos : 0 < padicValNat 2 n)
    (formula : (2^(padicValNat 2 n)+1).factorization p=1+(padicValNat 2 n).factorization p)
    (even_input : Even ((padicValNat 2 n).factorization p)) (even_output : Even (n.factorization p)) :
    ∃ s∈n.primeFactors, s≠2 ∧
      Odd ((1+2^n.factorization 2).factorization p) ∧ Odd ((1+s^n.factorization s).factorization p) := by
  have val : n.factorization 2=padicValNat 2 n := Nat.factorization_def n prime_two
  have first : 1≤n.factorization 2 := by rw [val];omega
  have two : 2∈n.primeFactors := mem_primeFactors.mpr
    ⟨prime_two,(prime_two.dvd_iff_one_le_factorization perfect.2.ne').mpr first,perfect.2.ne'⟩
  have source : Odd ((1+2^n.factorization 2).factorization p) := by
    rw [val,add_comm 1,formula,add_comm 1]
    exact even_input.add_one
  obtain ⟨s,sm,s2,parity⟩ := odd_neighbor perfect two prime p2 even_output source
  exact ⟨s,sm,s2,source,parity⟩

theorem first_column {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (mod64 : padicValNat 2 n%64=32) (even_input : Even ((padicValNat 2 n).factorization 641))
    (even_output : Even (n.factorization 641)) :
    ∃ s∈n.primeFactors, s≠2 ∧
      Odd ((1+2^n.factorization 2).factorization 641) ∧ Odd ((1+s^n.factorization s).factorization 641) :=
  root_column perfect prime641 (by decide) (by omega) (multiplicity mod64) even_input even_output

theorem second_column {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (prime : Nat.Prime 67280421310721)
    (mod128 : padicValNat 2 n%128=64) (even_input : Even ((padicValNat 2 n).factorization 67280421310721))
    (even_output : Even (n.factorization 67280421310721)) :
    ∃ s∈n.primeFactors, s≠2 ∧
      Odd ((1+2^n.factorization 2).factorization 67280421310721) ∧
        Odd ((1+s^n.factorization s).factorization 67280421310721) :=
  root_column perfect prime (by decide) (by omega) (multiplicity_second prime mod128) even_input even_output

private theorem residues : ∀ t∈Finset.range 641, (t:ZMod 641)^5=-1 →
    t∈({79,110,169,284,640}:Finset ℕ) := by decide +kernel

theorem odd_order {p s e t m : ℕ} (prime : p.Prime) (odd : Odd e) (factor : p∣1+s^e)
    (decomp : p-1=2^t*m) : orderOf (-(s:ZMod p))∣e ∧ orderOf (-(s:ZMod p))∣m := by
  let : Fact p.Prime := ⟨prime⟩
  let x := -(s:ZMod p)
  have pos : 0<e := by obtain ⟨k,hk⟩ := odd;omega
  have yes : x^e=1 := by
    dsimp [x]
    rw [odd.neg_pow]
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr factor
    push_cast at zero
    linear_combination -zero
  have nz : x≠0 := by
    intro e0
    rw [e0,zero_pow pos.ne'] at yes
    exact zero_ne_one yes
  have orde := orderOf_dvd_of_pow_eq_one yes
  have oo : Odd (orderOf x) := odd.of_dvd_nat orde
  have group_order := ZMod.orderOf_dvd_card_sub_one nz
  have co : (orderOf x).Coprime (2^t) := (Nat.coprime_two_right.mpr oo).pow_right t
  rw [decomp] at group_order
  exact ⟨orde,co.dvd_of_dvd_mul_left group_order⟩

theorem second_odd_neighbor_order {s e : ℕ} (prime : Nat.Prime 67280421310721)
    (odd : Odd e) (factor : 67280421310721∣1+s^e) :
    orderOf (-(s:ZMod 67280421310721))∣e ∧ orderOf (-(s:ZMod 67280421310721))∣262814145745 :=
  odd_order (t:=8) prime odd factor (by decide)

theorem odd_neighbor_residue {s e : ℕ} (odd : Odd e) (factor : 641∣1+s^e) :
    s%641∈({79,110,169,284,640}:Finset ℕ) ∧ (s%641≠640 → 5∣e) := by
  let x := -(s:ZMod 641)
  obtain ⟨orde,order5⟩ := odd_order (t:=7) (m:=5) prime641 odd factor (by decide)
  change orderOf x∣e at orde
  change orderOf x∣5 at order5
  have fifth : (s:ZMod 641)^5=-1 := by
    have xp := orderOf_dvd_iff_pow_eq_one.mp order5
    change (-(s:ZMod 641))^5=1 at xp
    rw [(by decide : Odd 5).neg_pow] at xp
    linear_combination -xp
  refine ⟨residues _ (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
    (by simpa only [ZMod.natCast_mod] using fifth),?_⟩
  intro other
  have notOne : x≠1 := by
    intro same
    have z : (s:ZMod 641)=-1 := by dsimp [x] at same;linear_combination -same
    have v := congrArg ZMod.val z
    simp only [ZMod.val_natCast] at v
    exact other (v.trans (by decide))
  have exactly : orderOf x=5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp order5 |>.resolve_left
    (fun one => notOne (by simpa [one] using (pow_orderOf_eq_one x)))
  simpa only [exactly] using orde

theorem negative_residue_weight {X : ℕ} (X0 : X≠0) (negative : X%3=2) :
    Odd (∑ p∈X.primeFactors.filter (fun p=>p%3=2), X.factorization p) := by
  classical
  let P := X.primeFactors
  let w := fun p => if p%3=2 then X.factorization p else 0
  have mul : (X:ZMod 3)=(-1)^(∑ p∈P,w p) := by
    have factors := congrArg (fun x : ℕ => (x:ZMod 3))
      (OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self X0)
    push_cast at factors
    rw [←factors,←Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have p0 : p%3≠0 := fun h => (by omega : ¬3∣X)
      ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hp))
    rcases (by omega : p%3=1 ∨ p%3=2) with h | h
    · have cast : (p:ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff' p 1 3).mpr h
      simp [w,cast,show p%3≠2 by omega]
    · have cast : (p:ZMod 3)=-1 := ((ZMod.natCast_eq_natCast_iff' p 2 3).mpr h).trans (by decide)
      simp [w,cast,h]
  rw [Finset.sum_filter]
  change Odd (∑ p∈P,w p)
  by_contra h
  rw [(Nat.not_odd_iff_even.mp h).neg_one_pow] at mul
  have cast : (X:ZMod 3)=-1 := ((ZMod.natCast_eq_natCast_iff' X 2 3).mpr negative).trans (by decide)
  rw [cast] at mul
  exact (by decide : (-1:ZMod 3)≠1) mul

theorem another_odd_column {X p : ℕ} (negative : X%3=2) (pr : p.Prime) (p2 : p≠2) (p3 : p%3=2)
    (twoOdd : Odd (X.factorization 2)) (pOdd : Odd (X.factorization p)) :
    ∃ q∈X.primeFactors, q≠2 ∧ q≠p ∧ q%3=2 ∧ Odd (X.factorization q) := by
  classical
  let P := X.primeFactors.filter (fun q=>q%3=2)
  have X0 : X≠0 := by omega
  have mem (q : ℕ) (h : q.Prime) (m : q%3=2) (o : Odd (X.factorization q)) : q∈P :=
    mem_filter.mpr ⟨mem_primeFactors.mpr
      ⟨h,Nat.dvd_of_factorization_pos (by have := Nat.odd_iff.mp o; omega),X0⟩,m⟩
  have two : 2∈P := mem 2 prime_two (by decide) twoOdd
  have pin : p∈P.erase 2 := mem_erase.mpr ⟨p2,mem p pr p3 pOdd⟩
  have total := Nat.odd_iff.mp (negative_residue_weight X0 negative)
  change (∑ q∈P,X.factorization q)%2=1 at total
  rw [←sum_erase_add _ _ two, ←sum_erase_add _ _ pin] at total
  have leftOdd : Odd (∑ q∈(P.erase 2).erase p,X.factorization q) :=
    Nat.odd_iff.mpr (by have := Nat.odd_iff.mp twoOdd; have := Nat.odd_iff.mp pOdd; omega)
  have positive := Nat.odd_iff.mp ((Finset.odd_sum_iff_odd_card_odd _).mp leftOdd)
  have nonempty : 0<(((P.erase 2).erase p).filter (fun q=>Odd (X.factorization q))).card := by omega
  obtain ⟨q,hq⟩ := Finset.card_pos.mp nonempty
  obtain ⟨hq,qo⟩ := mem_filter.mp hq
  obtain ⟨qp,hq⟩ := mem_erase.mp hq
  obtain ⟨q2,hq⟩ := mem_erase.mp hq
  obtain ⟨qm,q3⟩ := mem_filter.mp hq
  exact ⟨q,qm,q2,qp,q3,qo⟩

theorem simple_continuation {n s p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (sm : s∈n.primeFactors) (simple : n.factorization s=1) (s3 : s%3=1)
    (pPrime : p.Prime) (p2 : p≠2) (p3 : p%3=2)
    (entered : Odd ((1+s).factorization p)) (twoOdd : Odd ((1+s).factorization 2))
    (evenColumns : ∀ q∈n.primeFactors, q%3=2 → Even (n.factorization q)) :
    ∃ q, q.Prime ∧ q≠2 ∧ q≠p ∧ q%3=2 ∧ Odd ((1+s).factorization q) ∧
      ∃ t∈n.primeFactors, t≠s ∧ Odd ((1+t^n.factorization t).factorization q) := by
  obtain ⟨q,qm,q2,qp,q3,qo⟩ := another_odd_column (X:=1+s) (by omega) pPrime p2 p3 twoOdd entered
  have pr := prime_of_mem_primeFactors qm
  have qEven : Even (n.factorization q) := by
    by_cases m : q∈n.primeFactors
    · exact evenColumns q m q3
    · have nd : ¬ q∣n := fun d => m (mem_primeFactors.mpr ⟨pr,d,perfect.2.ne'⟩)
      rw [factorization_eq_zero_of_not_dvd nd]
      decide
  have source : Odd ((1+s^n.factorization s).factorization q) := by simpa [simple] using qo
  exact ⟨q,pr,q2,qp,q3,qo,odd_neighbor perfect sm pr q2 qEven source⟩

#print axioms odd_neighbor
#print axioms first_column
#print axioms second_column
#print axioms odd_neighbor_residue
#print axioms second_odd_neighbor_order
#print axioms another_odd_column
#print axioms simple_continuation
end OMA.Erdos1052Fermat641Graph

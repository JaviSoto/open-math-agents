import Erdos1052PrimeSupport

/-! The portion of `2^a+1` above order `3*r`, when `a=3*r^e`,
contains at most one exceptional seed. Its residue modulo 24 is then rigid. -/
namespace OMA.Erdos1052HigherLayers
open Nat Finset OMA.Erdos1052OddSeedObstructions OMA.Erdos1052AllOddSeeds
open private OMA.Erdos1052OddSeedObstructions.no_square from Erdos1052OddSeedObstructions
open private OMA.Erdos1052OddSeedOriginal.balance from Erdos1052OddSeedOriginal
open private OMA.Erdos1052AllOddSeeds.minus_two_power from Erdos1052AllOddSeeds
open private OMA.Erdos1052OneThree.second_seed OMA.Erdos1052OneThree.seed_of_order_dvd
  from Erdos1052OneThree
open private OMA.Erdos1052ThreeAdicLayers.factor_two_mod_three from Erdos1052ThreeAdicLayers

private theorem quotient_data {b t : ℕ} (bo : Odd b) (ot : Odd t) (b3 : 3≤b) :
    ∃ Q, 2^(b*t)+1=(2^b+1)*Q ∧ Q%8=1 ∧ Q%3=t%3 := by
  let x := 2^b
  obtain ⟨Q,fac⟩ : x+1∣x^t+1 := by
    simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow x 1
  have geom : (Q:ℤ)=∑ i∈range t, (-(x:ℤ))^i := by
    apply mul_right_cancel₀ (show 1+(x:ℤ)≠0 by positivity)
    have sum := geom_sum_mul_neg (-(x:ℤ)) t
    rw [ot.neg_pow,sub_neg_eq_add,sub_neg_eq_add] at sum
    have eq : (x:ℤ)^t+1=(x+1)*Q := by exact_mod_cast fac
    rw [sum]
    linarith
  have x3 : (x:ZMod 3)=-1 := by
    dsimp [x]
    rw [Nat.cast_pow]
    change (2:ZMod 3)^b=-1
    rw [show (2:ZMod 3)=-1 by decide,bo.neg_pow,one_pow]
  have Q3 : Q%3=t%3 := by
    have mod3 := congrArg (fun v : ℤ => (v:ZMod 3)) geom
    push_cast at mod3
    rw [x3,neg_neg] at mod3
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_one] at mod3
    exact congrArg ZMod.val mod3
  have x8 : x%8=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 b3)
  have xt8 : x^t%8=0 := Nat.mod_eq_zero_of_dvd
    ((Nat.dvd_of_mod_eq_zero x8).trans (dvd_pow_self x ot.pos.ne'))
  have xb : (x+1)%8=1 := by rw [Nat.add_mod,x8]
  have xtb : (x^t+1)%8=1 := by rw [Nat.add_mod,xt8]
  have q8 : Q%8=1 := by
    have same := congrArg (·%8) fac
    rw [xtb,Nat.mul_mod,xb,one_mul,Nat.mod_mod] at same
    exact same.symm
  exact ⟨Q,by simpa only [x,pow_mul] using fac,q8,Q3⟩

private theorem seedClass {a p : ℕ} (odd : Odd a) (pp : p.Prime) (pl : 5≤p)
    (seed : p∣2^a+1) : p%24=1 ∨ p%3=2 ∨ p%8=3 := by
  let : Fact p.Prime := ⟨pp⟩
  have yes := OMA.Erdos1052AllOddSeeds.minus_two_power odd seed
  obtain ⟨j,aj⟩ := odd
  have sq : IsSquare (-(2:ZMod p)) := by
    refine ⟨(-(2:ZMod p))^(j+1),?_⟩
    rw [←pow_add,show j+1+(j+1)=a+1 by omega,pow_succ,yes,one_mul]
  have residue := (ZMod.exists_sq_eq_neg_two_iff (by omega : p≠2)).mp sq
  have p0 : p%3≠0 := fun zero => (by omega : (3:ℕ)≠p)
    ((prime_dvd_prime_iff_eq prime_three pp).mp (Nat.dvd_of_mod_eq_zero zero))
  omega

/-- Once the smaller divisor's seeds use all but at most one place, the
higher quotient cannot have two exceptional primes. Its residue fixes the last place. -/
theorem split_residue {a b t : ℕ} {P E : Finset ℕ} (ok : Balance a P)
    (odd : Odd a) (bo : Odd b) (ot : Odd t) (b3 : 3≤b) (ae : a=b*t)
    (t3 : t%3≠0) (spent : 3≤E.card+a.factorization 3)
    (lower : ∀ p∈E, p.Prime ∧ 5≤p ∧ p∣2^b+1 ∧ (p%3=2 ∨ p%8=3)) :
    ∃ Q, 2^a+1=(2^b+1)*Q ∧
      (∀ p, p.Prime → p∣Q → p%8=1) ∧
      (t%3=1 → ∀ p, p.Prime → p∣Q → p%24=1) ∧
      (t%3=2 → ∃! p, p.Prime ∧ p∣Q ∧ p%24=17) := by
  obtain ⟨Q,eq,Q8,Q3⟩ := quotient_data bo ot b3
  rw [←ae] at eq
  have Q0 : Q≠0 := by intro z; rw [z,mul_zero] at eq; omega
  have Q3n : Q%3≠0 := Q3.symm ▸ t3
  have qualified {p : ℕ} (pp : p.Prime) (pd : p∣Q) : 5≤p ∧ p∣2^a+1 := by
    have p2 : p≠2 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd pd; omega
    have p3 : p≠3 := fun h => Q3n (Nat.mod_eq_zero_of_dvd (h ▸ pd))
    have p4 : p≠4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ pp)
    exact ⟨by have := pp.two_le;omega,eq ▸ dvd_mul_of_dvd_right pd _⟩
  have independent {p : ℕ} (pp : p.Prime) (pd : p∣Q) (seed : p∣2^b+1) : False := by
    apply OMA.Erdos1052OddSeedObstructions.no_square ok pp (qualified pp pd).1
    rw [pow_two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (eq ▸ Nat.mul_dvd_mul seed pd) _) _
  have bdiv : b∣a := ae ▸ dvd_mul_right b t
  have not_lower {p : ℕ} (pp : p.Prime) (pd : p∣Q) : p∉E := fun pm =>
    independent pp pd (lower p pm).2.2.1
  have unique {p q : ℕ} (pp : p.Prime) (pd : p∣Q) (pe : p%3=2 ∨ p%8=3)
      (qp : q.Prime) (qd : q∣Q) (qe : q%3=2 ∨ q%8=3) : p=q := by
    classical
    by_contra pq
    have pc := qualified pp pd
    have qc := qualified qp qd
    have cap := exceptional_budget ok odd (S:=insert p (insert q E)) (by
      intro z zm
      simp only [mem_insert] at zm
      rcases zm with rfl|rfl|zm
      · exact ⟨pp,pc.1,pc.2,pe⟩
      · exact ⟨qp,qc.1,qc.2,qe⟩
      · obtain ⟨zp,zl,zd,ze⟩ := lower z zm
        exact ⟨zp,zl,seed_lift odd bdiv zd,ze⟩)
    have pn := not_lower pp pd
    have qn := not_lower qp qd
    rw [card_insert_of_notMem (by simp [pq,pn]),card_insert_of_notMem qn] at cap
    omega
  have exponents {p : ℕ} (pm : p∈Q.primeFactors) : Q.factorization p=1 := by
    obtain ⟨pp,pd,_⟩ := mem_primeFactors.mp pm
    have nz := pp.factorization_pos_of_dvd Q0 pd
    by_contra h
    have sq := (pp.pow_dvd_iff_le_factorization Q0).mpr (show 2≤Q.factorization p by omega)
    have whole := eq ▸ dvd_mul_of_dvd_right sq (2^b+1)
    exact OMA.Erdos1052OddSeedObstructions.no_square ok pp (qualified pp pd).1
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left whole _) _)
  have product : ∏ p∈Q.primeFactors,p=Q := calc
    _ = ∏ p∈Q.primeFactors,p^Q.factorization p :=
      prod_congr rfl (fun p pm => by rw [exponents pm,pow_one])
    _ = Q := (Nat.prod_primeFactors_pow_factorization Q0).symm
  have residue {p : ℕ} (pp : p.Prime) (pd : p∣Q) (pe : p%3=2 ∨ p%8=3) : Q%24=p%24 := by
    have pm : p∈Q.primeFactors := mem_primeFactors.mpr ⟨pp,pd,Q0⟩
    have castProduct : (∏ q∈Q.primeFactors,(q:ZMod 24))=(Q:ZMod 24) := by
      simpa only [Nat.cast_prod] using congrArg (fun n:ℕ => (n:ZMod 24)) product
    rw [prod_eq_single_of_mem p pm] at castProduct
    · exact (congrArg ZMod.val castProduct).symm
    · intro q qm ne
      obtain ⟨qp,qd,_⟩ := mem_primeFactors.mp qm
      have qc := qualified qp qd
      have q1 := (seedClass odd qp qc.1 qc.2).resolve_right (fun qe=>ne (unique qp qd qe pp pd pe))
      rw [←ZMod.natCast_mod q 24,q1,Nat.cast_one]
  refine ⟨Q,eq,?_,?_,?_⟩
  · intro p pp pd
    have pc := qualified pp pd
    rcases seedClass odd pp pc.1 pc.2 with h|h|h
    · omega
    · have := residue pp pd (Or.inl h)
      omega
    · have := residue pp pd (Or.inr h)
      omega
  · intro t1 p pp pd
    have pc := qualified pp pd
    rcases seedClass odd pp pc.1 pc.2 with h|h|h
    · exact h
    · have := residue pp pd (Or.inl h)
      omega
    · have := residue pp pd (Or.inr h)
      omega
  · intro t2
    have qtwo : Q%3=2 := Q3.trans t2
    obtain ⟨p,pp,pd,p3⟩ := OMA.Erdos1052ThreeAdicLayers.factor_two_mod_three qtwo
    have pr := residue pp pd (Or.inl p3)
    refine ⟨p,⟨pp,pd,by omega⟩,?_⟩
    intro q ⟨qp,qd,q17⟩
    exact unique qp qd (Or.inl (by omega)) pp pd (Or.inl p3)

theorem higher {a r e : ℕ} {P : Finset ℕ} (ok : Balance a P)
    (odd : Odd a) (v3 : a.factorization 3=1) (rp : r.Prime) (rl : 5≤r)
    (ep : 0<e) (form : a=3*r^e) :
    ∃ Q, 2^a+1=(2^(3*r)+1)*Q ∧
      (∀ p, p.Prime → p∣Q → p%8=1) ∧
      (r%3=1 → ∀ p, p.Prime → p∣Q → p%24=1) ∧
      (r%3=2 → e=2 → ∃! p, p.Prime ∧ p∣Q ∧ p%24=17) := by
  let b := 3*r
  let t := r^(e-1)
  have ro := rp.odd_of_ne_two (by omega)
  have bo : Odd b := (by decide : Odd 3).mul ro
  have ae : a=b*t := by rw [form,←Nat.sub_add_cancel ep, pow_succ]; dsimp [b,t]; ring
  have t3 : t%3≠0 := by
    intro h
    have d : 3∣t := Nat.dvd_of_mod_eq_zero h
    have r3 := (prime_dvd_prime_iff_eq prime_three rp).mp (prime_three.dvd_of_dvd_pow d)
    omega
  obtain ⟨u,up,ul,u8,us,uo⟩ := primitive_three_mod_eight rp rl
  obtain ⟨v,vp,vl,v8,_,vo⟩ := OMA.Erdos1052OneThree.second_seed ok odd rp rl
    (show b∣a by rw [ae];exact dvd_mul_right _ _)
  have ub := seed_lift bo (show r∣b by exact dvd_mul_left r 3) us
  have vb := OMA.Erdos1052OneThree.seed_of_order_dvd bo
    (show orderOf (-(2:ZMod v))∣b by rw [vo])
  have uv : u≠v := by rintro rfl; rw [uo] at vo; omega
  obtain ⟨Q,eq,all8,one,two⟩ := split_residue ok odd bo (ro.pow : Odd t) (by dsimp [b];omega) ae t3
    (E:=({u,v}:Finset ℕ)) (by simp [uv,v3]) (by
      intro p pm
      simp only [mem_insert,mem_singleton] at pm
      rcases pm with rfl|rfl
      · exact ⟨up,ul,ub,Or.inr u8⟩
      · exact ⟨vp,vl,vb,Or.inr v8⟩)
  exact ⟨Q,eq,all8,fun r1=>one (by simp [Nat.pow_mod,r1]),
    fun r2 e2=>two (by simp [e2,r2])⟩

/-- With two distinct base primes, the seeds of orders `r`, `s`, and `r*s`
leave at most one exceptional seed above the initial mixed factor. -/
theorem two_base {a r s t : ℕ} {P : Finset ℕ} (ok : Balance a P) (odd : Odd a)
    (rp : r.Prime) (sp : s.Prime) (rl : 5 ≤ r) (sl : 5 ≤ s) (rs : r ≠ s)
    (ae : a=(r*s)*t) (t3 : t%3≠0) :
    ∃ Q, 2^a+1=(2^(r*s)+1)*Q ∧
      (∀ p, p.Prime → p∣Q → p%8=1) ∧
      (t%3=1 → ∀ p, p.Prime → p∣Q → p%24=1) ∧
      (t%3=2 → ∃! p, p.Prime ∧ p∣Q ∧ p%24=17) := by
  let b := r*s
  have bo : Odd b := (rp.odd_of_ne_two (by omega)).mul (sp.odd_of_ne_two (by omega))
  have ot : Odd t := (Nat.odd_mul.mp (ae ▸ odd)).2
  have bd : b∣a := ae ▸ dvd_mul_right b t
  obtain ⟨x,xp,xl,x8,xs,xo⟩ := primitive_three_mod_eight rp rl
  obtain ⟨y,yp,yl,y8,ys,yo⟩ := primitive_three_mod_eight sp sl
  obtain ⟨z,zp,zl,_,ze,zo⟩ := OMA.Erdos1052PrimeSupport.mixed_order ok odd rp sp rl sl rs bd
  have xb := seed_lift bo (show r∣b by exact dvd_mul_right r s) xs
  have yb := seed_lift bo (show s∣b by exact dvd_mul_left s r) ys
  have zb := OMA.Erdos1052OneThree.seed_of_order_dvd bo
    (show orderOf (-(2:ZMod z))∣b by rw [zo])
  have rlt : r < r*s := by nlinarith only [rp.pos,Nat.mul_le_mul_left r (show 2 ≤ s by omega)]
  have slt : s < r*s := by nlinarith only [sp.pos,Nat.mul_le_mul_right s (show 2 ≤ r by omega)]
  have xy : x≠y := by rintro rfl; exact rs (xo.symm.trans yo)
  have xz : x≠z := by rintro rfl; exact rlt.ne (xo.symm.trans zo)
  have yz : y≠z := by rintro rfl; exact slt.ne (yo.symm.trans zo)
  apply split_residue ok odd bo ot (by dsimp [b];omega) ae t3 (E:=({x,y,z}:Finset ℕ))
  · simp [xy,xz,yz]
  · intro p pm
    simp only [mem_insert,mem_singleton] at pm
    rcases pm with rfl|rfl|rfl
    · exact ⟨xp,xl,xb,Or.inr x8⟩
    · exact ⟨yp,yl,yb,Or.inr y8⟩
    · exact ⟨zp,zl,zb,ze⟩

theorem original {n r e : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd : Odd (padicValNat 2 n))
    (v3 : (padicValNat 2 n).factorization 3=1) (rp : r.Prime) (rl : 5≤r) (ep : 0<e)
    (form : padicValNat 2 n=3*r^e) :
    ∃ Q, 2^(padicValNat 2 n)+1=(2^(3*r)+1)*Q ∧
      (∀ p, p.Prime → p∣Q → p%8=1) ∧
      (r%3=1 → ∀ p, p.Prime → p∣Q → p%24=1) ∧
      (r%3=2 → e=2 → ∃! p, p.Prime ∧ p∣Q ∧ p%24=17) :=
  higher (OMA.Erdos1052OddSeedOriginal.balance perfect single c3 odd) odd v3 rp rl ep form

#print axioms original
#print axioms two_base
end OMA.Erdos1052HigherLayers

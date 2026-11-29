import Erdos1052AllOddSeeds

/-! The order `r` and order `3r` factors force separate three-adic charges.
Consequently the odd branch with exactly two threes in `v₂(n)` is empty. -/
namespace OMA.Erdos1052TwoThreesImpossible
open Nat Finset OMA.Erdos1052OddSeedObstructions OMA.Erdos1052AllOddSeeds
open private OMA.Erdos1052AllOddSeeds.factor_three_mod_four
  OMA.Erdos1052AllOddSeeds.minus_two_power from Erdos1052AllOddSeeds
open private OMA.Erdos1052OddSeedObstructions.no_square from Erdos1052OddSeedObstructions
open private OMA.Erdos1052OddSeedOriginal.balance from Erdos1052OddSeedOriginal
open private OMA.Erdos1052ThreeAdicLayers.threes_budget from Erdos1052ThreeAdicLayers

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
  obtain ⟨p,pp,pm,p4⟩ := OMA.Erdos1052AllOddSeeds.factor_three_mod_four M4
  have p3 : p≠3 := by rintro rfl; omega
  have pl : 5≤p := by have := pp.two_le; omega
  have seed : p∣2^(3*r)+1 := factored ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right pm 3) (x+1)
  let : Fact p.Prime := ⟨pp⟩
  have square : IsSquare (-(2:ZMod p)) := by
    have yes := OMA.Erdos1052AllOddSeeds.minus_two_power triple_odd seed
    obtain ⟨k,hk⟩ := triple_odd
    refine ⟨(-(2:ZMod p))^(k+1),?_⟩
    rw [←pow_add,show k+1+(k+1)=3*r+1 by omega,pow_succ,yes,one_mul]
  have residue := (ZMod.exists_sq_eq_neg_two_iff (by omega : p≠2)).mp square
  have p19 : p≠19 := by
    rintro rfl
    have vanishes := OMA.Erdos1052AllOddSeeds.minus_two_power triple_odd seed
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
  have ok := OMA.Erdos1052OddSeedOriginal.balance perfect single c3 odd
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
  exact OMA.Erdos1052OddSeedObstructions.no_square ok yp yl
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
  have upper := OMA.Erdos1052ThreeAdicLayers.threes_budget ok odd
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
  exact no_twenty_seven (OMA.Erdos1052OddSeedOriginal.balance perfect single c3 odd) odd
    ((prime_three.pow_dvd_iff_le_factorization odd.pos.ne').mpr high)

#print axioms original
#print axioms no_nine
end OMA.Erdos1052TwoThreesImpossible

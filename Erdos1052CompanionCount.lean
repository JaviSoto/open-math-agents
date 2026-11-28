import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1
import Erdos1052PrimePowerOrder

/-! Distinct prime-power layers demand distinct additional seed primes.
None can be the original fork prime or either of its children. -/
namespace OMA.Erdos1052CompanionCount
open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1 (seed_prime_avoids_shift)

theorem count {a c d q p r : ℕ} {S X : Finset ℕ}
    (cp:0<c) (dp:0<d) (da:d∣a) (odd:Odd (a/d)) (SP:∀ x∈S,x.Prime)
    (qS:q∈S) (low:q∣2^d+1) (p_div:p∣1+q) (r_div:r∣1+q)
    (balance : (2^a+1)*(∏ u ∈ S, ordCompl[2] (1+u)) ∣ c*∏ u ∈ S,u)
    (layers : ∀ v∈X, ∃ ell j:ℕ,ell.Prime ∧ Odd ell ∧ 0<j ∧ max c 2≤v ∧
      (3≤2^d ∨ 4≤v) ∧ v=ell^j ∧ v∣a/d) :
    X.card ≤ (((S.erase q).erase p).erase r).card := by
  classical
  have supply (v) (mem:v∈X) : ∃ z∈S, z≠q ∧ z≠p ∧ z≠r ∧
      orderOf (-(2^d:ZMod z))=v := by
    obtain ⟨ell,j,ep,eo,jd,lo,regular,rfl,dvd⟩:=layers v mem
    have bs : 2^a+1∣c*∏ u∈S,u := (dvd_mul_right ..).trans balance
    obtain ⟨z,zm,zs,zo,big⟩:=OMA.Erdos1052PrimePowerOrder.companion_general cp dp da odd SP bs
      ep eo jd regular ((le_max_left c 2).trans lo) dvd
    have no_child := seed_prime_avoids_shift cp (SP z zm) (lo.trans_lt big) zs qS SP balance
    have no_root : z≠q := by
      intro same
      subst z
      have zero := (ZMod.natCast_eq_zero_iff _ _).mpr low
      push_cast at zero
      have one : -(2^d:ZMod q)=1 := by linear_combination -zero
      rw [one,orderOf_one] at zo
      exact (not_lt_of_ge ((le_max_right c 2).trans lo)) (by omega)
    exact ⟨z,zm,no_root,(fun e=>no_child (e ▸ p_div)),(fun e=>no_child (e ▸ r_div)),zo⟩
  let z (v:ℕ) := if h:v∈X then Classical.choose (supply v h) else 0
  have props (v) (mem:v∈X) : z v∈S ∧ z v≠q ∧ z v≠p ∧ z v≠r ∧
      orderOf (-(2^d:ZMod (z v)))=v := by
    have fit : z v=Classical.choose (supply v mem) := by simp only [z,dif_pos mem]
    rw [fit]
    exact Classical.choose_spec (supply v mem)
  apply Finset.card_le_card_of_injOn z
  · intro v hv
    obtain ⟨zm,nq,np,nr,_⟩:=props v hv
    exact mem_erase.mpr ⟨nr,mem_erase.mpr ⟨np,mem_erase.mpr ⟨nq,zm⟩⟩⟩
  · intro u hu v hv eq
    have uu: orderOf (-(2^d:ZMod (z u)))=u := (props u hu).2.2.2.2
    rw [eq,(props v hv).2.2.2.2] at uu
    exact uu.symm

#print axioms count
end OMA.Erdos1052CompanionCount

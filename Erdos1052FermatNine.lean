import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! A concrete repeated prime forced in the v₂(e₆₅₅₃₇)=9 subcase. -/
namespace OMA.Erdos1052FermatNine
open Nat Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul sum_udiv_of_isUnitaryPerfect)

private theorem transport {n p d : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (src : p∈n.primeFactors) (odd : d.Coprime 2) (factor : d∣1+p^n.factorization p) :
    d∣n := by
  apply odd.dvd_of_dvd_mul_left
  rw [←prod_eq_two_mul perfect]
  exact factor.trans (Finset.dvd_prod_of_mem (fun p=>1+p^n.factorization p) src)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem seed_prime : Nat.Prime 70657 := by norm_num
private theorem fermat_factor : 70657 ∣ 65537^512+1 := by decide +kernel

theorem forced {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (fermat : 65537∈n.primeFactors) (valuation : n.factorization 65537 % 1024=512)
    (single_seven : ¬7^2∣n) :
    70657^2∣n ∧ Even (n.factorization 70657) := by
  have pos := (sum_udiv_of_isUnitaryPerfect perfect).1
  have zp := seed_prime
  let half := n.factorization 65537 / 1024
  have exp : n.factorization 65537 = 512*(2*half+1) := by
    have eq := Nat.mod_add_div (n.factorization 65537) 1024
    dsimp [half]
    omega
  have kOdd : Odd (2*half+1) := ⟨half, rfl⟩
  have chain : 65537^512+1 ∣ 1+65537^n.factorization 65537 := by
    rw [exp,pow_mul,add_comm 1]
    simpa only [one_pow] using kOdd.nat_add_dvd_pow_add_pow (65537^512) 1
  have seed := transport perfect fermat (by decide : Nat.Coprime 70657 2) (fermat_factor.trans chain)
  have even : Even (n.factorization 70657) := by
    by_contra! fail
    have odd : Odd (n.factorization 70657) := Nat.not_even_iff_odd.mp fail
    have down : 70658∣1+70657^n.factorization 70657 := by
      rw [add_comm 1]
      simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 70657 1
    have forbidden : 7^2∣70658 := by decide
    exact single_seven (transport perfect (zp.mem_primeFactors seed pos.ne')
      (by decide : Nat.Coprime (7^2) 2) (forbidden.trans down))
  have positive := zp.factorization_pos_of_dvd pos.ne' seed
  have repeated : 2 ≤ n.factorization 70657 := by
    obtain ⟨k,eq⟩ := even
    omega
  exact ⟨(zp.pow_dvd_iff_le_factorization pos.ne').mpr repeated, even⟩

#print axioms forced

/-- This companion is distinct from the seed r in the same 2-adic branch. -/
theorem not_seed {a : ℕ} (aligned : a % 32=16) : ¬70657 ∣ 2^a+1 := by
  intro dvd
  have zero := (ZMod.natCast_eq_zero_iff (2^a+1) 70657).mpr dvd
  push_cast at zero
  have value : (2:ZMod 70657)^a = -1 := by linear_combination zero
  let m := a/32
  have e : a=16*(2*m+1) := by have := Nat.mod_add_div a 32; dsimp [m]; omega
  have odd : Odd (2*m+1) := ⟨m,rfl⟩
  have antecedent : (2:ZMod 70657)^2944 = -1 := by decide +kernel
  have yes : (2:ZMod 70657)^(a*184)=1 := by
    rw [pow_mul,value]
    decide +kernel
  have step : a*184=2944*(2*m+1) := by rw [e]; ring
  rw [step,pow_mul,antecedent,odd.neg_pow,one_pow] at yes
  exact (by decide : (-1:ZMod 70657) ≠ 1) yes

#print axioms not_seed
end OMA.Erdos1052FermatNine

import Erdos396SkipWindows

/-! A prime power starts with zero carry digits, so a successful window
needs at least as many later digits as the exponent in that power. -/
namespace OMA.Erdos396CarryPower
open Nat Finset

theorem strip_power {m p e : ℕ} (positive : 0 < m) (hp : p.Prime) :
    (p^e*m).centralBinom.factorization p = m.centralBinom.factorization p := by
  let b := 2*m+1
  have bound : 2*m < p^b := lt_trans (by dsimp [b]; omega) (Nat.lt_pow_self hp.one_lt)
  have shifted_bound : 2*(p^e*m) < p^(e+b) := by
    rw [pow_add, show 2*(p^e*m)=p^e*(2*m) by ring]
    exact Nat.mul_lt_mul_of_pos_left bound (pow_pos hp.pos e)
  have log_base := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega : 2*m ≠ 0)).mpr bound
  have nonzero : 2*(p^e*m) ≠ 0 := Nat.mul_ne_zero (by decide)
    (Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) positive.ne')
  have log_shift := (Nat.log_lt_iff_lt_pow hp.one_lt nonzero).mpr shifted_bound
  have r0 : 2*(p^e*m) - p^e*m = p^e*m := by omega
  have r1 : 2*m-m=m := by omega
  rw [Nat.centralBinom, Nat.centralBinom,
    Nat.factorization_choose hp (by omega : p^e*m ≤ 2*(p^e*m)) log_shift,
    Nat.factorization_choose hp (by omega : m ≤ 2*m) log_base, r0, r1]
  have step (j : ℕ) : p^(e+j) ≤ (p^e*m) % p^(e+j) + (p^e*m) % p^(e+j) ↔
      p^j ≤ m % p^j + m % p^j := by
    rw [pow_add, Nat.mul_mod_mul_left, ← Nat.mul_add]
    exact ⟨fun h => Nat.le_of_mul_le_mul_left h (pow_pos hp.pos e), Nat.mul_le_mul_left _⟩
  symm
  apply Finset.card_bij (fun j _ => e+j)
  · intro j hj
    obtain ⟨range,carry⟩ := mem_filter.mp hj
    have limits := mem_Ico.mp range
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),(step j).mpr carry⟩
  · intro j _ k _ same
    omega
  · intro j hj
    obtain ⟨range,carry⟩ := mem_filter.mp hj
    have limits := mem_Ico.mp range
    have later : e < j := by
      by_contra! early
      have div : p^j ∣ p^e*m := (pow_dvd_pow p early).trans (dvd_mul_right _ _)
      rw [Nat.mod_eq_zero_of_dvd div,zero_add] at carry
      exact (pow_pos hp.pos j).not_ge carry
    have form : e+(j-e)=j := by omega
    have converted := (step (j-e)).mp (by rwa [form])
    exact ⟨j-e,mem_filter.mpr ⟨mem_Ico.mpr (by omega),converted⟩,form⟩

theorem carry_power {m p e : ℕ} (positive : 0 < m) (hp : p.Prime) (he : 0 < e) (dvd : p^e ∣ m)
    (enough : e ≤ m.centralBinom.factorization p) : p^(2*e) ≤ 2*m := by
  by_contra! short
  have log_bound : Nat.log p (2*m) < 2*e :=
    (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr short
  rw [Nat.centralBinom, Nat.factorization_choose hp (by omega : m ≤ 2*m) log_bound,
    show 2*m-m=m by omega] at enough
  have subset : ((Ico 1 (2*e)).filter (fun j => p^j ≤ m % p^j + m % p^j)) ⊆ Ico (e+1) (2*e) := by
    intro j hj
    obtain ⟨hj,carry⟩ := mem_filter.mp hj
    obtain ⟨_,hj⟩ := mem_Ico.mp hj
    refine mem_Ico.mpr ⟨?_,hj⟩
    by_contra! early
    have zero := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p (by omega : j≤e)).trans dvd)
    rw [zero,zero_add] at carry
    exact (pow_pos hp.pos j).not_ge carry
  have bound := Finset.card_le_card subset
  rw [Nat.card_Ico] at bound
  omega

theorem window_power {m p e d length : ℕ} (positive : 0 < m) (hp : p.Prime) (he : 0 < e)
    (large : 2*length < p) (offset : d < length) (dvd : p^e ∣ m)
    (window : (m+d).descFactorial length ∣ (m+d).centralBinom) : p^(2*e) ≤ 2*m := by
  apply carry_power positive hp he dvd
  have enough := (hp.pow_dvd_iff_le_factorization positive.ne').mp dvd
  by_contra! small
  exact OMA.Erdos396SkipWindows.reject positive hp large offset (small.trans_le enough) window

#print axioms carry_power
#print axioms window_power
#print axioms strip_power
end OMA.Erdos396CarryPower

import PrimeCompleteWindows

namespace OMA.PrimeCompleteWindows.Dyadic

private theorem half_multiple {d p a : ℕ} (h8 : 8 ∣ a) (hp : p % 24 = 5 ∨ p % 24 = 19)
    (df : d ∣ p-1) (da : d ∣ a) : d ∣ a/2 := by
  obtain ⟨t,rfl⟩ := da
  have even : 2 ∣ t := by
    by_contra h
    have cop : Nat.Coprime 8 t := by
      simpa using ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h).pow_left 3
    have bad := (cop.dvd_of_dvd_mul_right h8).trans df
    omega
  obtain ⟨s,rfl⟩ := even
  exact ⟨s,by rw [show d*(2*s) = (d*s)*2 by ring,Nat.mul_div_cancel _ (by decide)]⟩

/-- In a prime-complete window ending at 2^a, if 8 divides a, each prime
p ≤ the largest window prime in either of the two indicated residue classes
actually divides the substantially smaller number 2^(a/2)−1. -/
theorem forced_half {m a p : ℕ} (last : m+3 = 2^a) (h8 : 8 ∣ a) (hp : p.Prime)
    (classes : p % 24 = 5 ∨ p % 24 = 19) (inWindow : p ∣ m*(m+1)*(m+2)*(m+3)) :
    p ∣ 2^(a/2)-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ne2 : p ≠ 2 := by omega
  have nonsq2 : ¬IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff ne2]; omega
  have nonsq3 : ¬IsSquare (3 : ZMod p) := by
    apply (legendreSym.eq_neg_one_iff' (p:=p) (a:=3)).1
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right' 3 (hp.odd_of_ne_two ne2)]
    have hc : p % (4*3) = 5 ∨ p % (4*3) = 7 := by omega
    rcases hc with h|h <;> rw [h] <;> norm_num
  have zsquare : IsSquare ((2 : ZMod p)^a) := by
    obtain ⟨b,hb⟩ := h8
    refine ⟨(2:ZMod p)^(4*b),?_⟩
    rw [← pow_add, hb]
    congr 1
    omega
  have zne : (2 : ZMod p) ≠ 0 := by
    intro bad
    have eq : ((2:ℕ):ZMod p) = 0 := by simpa using bad
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff _ _).1 eq)
    omega
  have last' : (m:ZMod p)+3 = (2:ZMod p)^a := by
    simpa using congrArg (fun x : ℕ => (x:ZMod p)) last
  have one : (2:ZMod p)^a = 1 := by
    rcases (hp.dvd_mul.mp inWindow) with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · rcases hp.dvd_mul.mp h with h|h
        · have z := (ZMod.natCast_eq_zero_iff _ _).2 h
          have eq : (2:ZMod p)^a = 3 := by linear_combination -last' + z
          exact (nonsq3 (eq ▸ zsquare)).elim
        · have z := (ZMod.natCast_eq_zero_iff _ _).2 h
          push_cast at z
          have eq : (2:ZMod p)^a = 2 := by linear_combination -last' + z
          exact (nonsq2 (eq ▸ zsquare)).elim
      · have z := (ZMod.natCast_eq_zero_iff _ _).2 h
        push_cast at z
        linear_combination -last' + z
    · rw [last] at h
      have z := (ZMod.natCast_eq_zero_iff _ _).2 h
      push_cast at z
      exact (pow_ne_zero _ zne z).elim
  have ord := orderOf_dvd_of_pow_eq_one one
  have fermat := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one zne)
  have half := half_multiple h8 classes fermat ord
  have he : (2:ZMod p)^(a/2) = 1 := orderOf_dvd_iff_pow_eq_one.mp half
  rw [← ZMod.natCast_eq_zero_iff]
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),Nat.cast_pow]
  simpa using sub_eq_zero.mpr he

end OMA.PrimeCompleteWindows.Dyadic

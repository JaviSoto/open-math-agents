import PrimeCompleteDyadic

namespace OMA.PrimeCompleteWindows.OddPart

/-- The progression 89 mod 240 forces every covered prime to divide the
smaller number 2^(e/225)-1 when the last entry is 3*2^e. -/
theorem forced_divisor {m e p : ℕ} (last : m+3 = 3*2^e) (exp : 225 ∣ e)
    (hp : p.Prime) (cl : p%240=89) (cover : p∣m*(m+1)*(m+2)*(m+3)) :
    p ∣ 2^(e/225)-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ne2 : p ≠ 2 := by omega
  have small (s : ℕ) (hs : 0 < s) (h3 : s ≤ 3) : (s:ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd hs ((ZMod.natCast_eq_zero_iff ..).mp h)
    omega
  have two : quadraticChar (ZMod p) 2 = 1 := by
    apply (quadraticChar_one_iff_isSquare (by simpa using small 2 (by decide) (by decide))).2
    rw [ZMod.exists_sq_eq_two_iff ne2]
    omega
  have three : quadraticChar (ZMod p) 3 = -1 := by
    have h : legendreSym p 3 = -1 := by
      rw [jacobiSym.legendreSym.to_jacobiSym,jacobiSym.mod_right 3 (hp.odd_of_ne_two ne2)]
      norm_num only [Int.natAbs] at *
      rw [show p%(4*3)=5 by omega]
      norm_num
    simpa [legendreSym] using h
  have cast : (m:ZMod p)+3=3*(2:ZMod p)^e := by
    simpa using congrArg (fun x : ℕ => (x:ZMod p)) last
  have sign : quadraticChar (ZMod p) ((m:ZMod p)+3) = -1 := by
    rw [cast,map_mul,map_pow,two,three,one_pow,mul_one]
  have force : (m:ZMod p)+3=3 := by
    rcases hp.dvd_mul.mp cover with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · have z := (ZMod.natCast_eq_zero_iff ..).2 h
          simp [z]
        · have z := (ZMod.natCast_eq_zero_iff ..).2 h
          push_cast at z
          rw [show (m:ZMod p)+3=2 by linear_combination z,two] at sign
          omega
      · have z := (ZMod.natCast_eq_zero_iff ..).2 h
        push_cast at z
        rw [show (m:ZMod p)+3=1 by linear_combination z,map_one] at sign
        omega
    · have z := (ZMod.natCast_eq_zero_iff ..).2 h
      push_cast at z
      simp [z] at sign
  have poweq : (2:ZMod p)^e=1 := by
    apply mul_left_cancel₀ (by simpa using small 3 (by decide) (by decide) : (3:ZMod p)≠0)
    simpa using cast.symm.trans force
  have cop : Nat.Coprime 225 (p-1) := by
    rw [Nat.coprime_comm, show 225=3^2*5^2 by decide,Nat.coprime_mul_iff_right]
    constructor
    · exact ((Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm).pow_right 2
    · exact ((Nat.prime_five.coprime_iff_not_dvd.mpr (by omega)).symm).pow_right 2
  have ord := orderOf_dvd_of_pow_eq_one poweq
  have fermat := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one
    (by simpa using small 2 (by decide) (by decide) : (2:ZMod p) ≠ 0))
  have gcd := cop.symm.coprime_dvd_left fermat
  rw [←Nat.div_mul_cancel exp] at ord
  have part := gcd.dvd_of_dvd_mul_right ord
  have done : (2:ZMod p)^(e/225)=1 := orderOf_dvd_iff_pow_eq_one.mp part
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),Nat.cast_pow]
  simpa using sub_eq_zero.mpr done

end OMA.PrimeCompleteWindows.OddPart

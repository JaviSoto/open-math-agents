import CubicDivisorDescent284759

/-! For a squarefree integer satisfying Korselt's divisibility condition,
the cubic test holds exactly when every prime divisor passes individually. -/
namespace OMA.CubicCarmichael284759
open Nat Finset

private theorem agree {n p:ℕ} (hn:0<n) (hp:p.Prime) (k:p-1∣n-1) : n≡p [MOD p-1]:=by
  have mod:n-1≡p-1 [MOD p-1]:=(Nat.modEq_zero_iff_dvd.mpr k).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (p-1))).symm
  simpa only [Nat.sub_add_cancel (by omega : 1≤n),Nat.sub_add_cancel hp.one_le] using mod.add_right 1

theorem prime_test {n:ℕ} (on:Odd n) (squarefreeN:Squarefree n)
    (korselt:∀p:ℕ,p.Prime → p∣n → p-1∣n-1) :
    n^3∣∑i∈Icc 1 (n-1),i^(n-2) ↔
      ∀p:ℕ,p.Prime → p∣n → p^3∣∑i∈Icc 1 (p-1),i^(p-2) := by
  constructor
  · intro hit p hp pn
    apply OMA.CubicDivisorDescent284759.divisor on.pos hp.pos pn _ hit
    intro q hq qd;obtain rfl:=(Nat.prime_dvd_prime_iff_eq hq hp).mp qd
    exact agree on.pos hq (korselt _ hq pn)
  · intro allP
    apply (OMA.CubicBernoulliAll284759.original_all on.pos).mpr
    refine ⟨on,(Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_⟩
    intro p k hp pk
    by_cases low:k≤1
    · interval_cases k
      · simp
      · rw [pow_one] at pk ⊢
        have primeHit:=allP p hp pk
        obtain ⟨op,num⟩:=(OMA.CubicBernoulliAll284759.original_all hp.pos).mp primeHit
        have large:7≤p:=by
          by_contra! small
          have h:=OMA.CubicSmallPrimeFilter284759.options op hp (by omega) (dvd_refl p) primeHit
          rcases h with h|h|h <;> obtain ⟨hh,_⟩:=h <;> omega
        have np:=Nat.le_of_dvd on.pos pk
        have evenIndex {m:ℕ} (om:Odd m) (lb:7 ≤ m) : Even (m-3):=by
          obtain ⟨j,h⟩:=om;exact ⟨j-1,by omega⟩
        have u1:¬p∣p-3:=by intro d;have :=Nat.le_of_dvd (by omega : 0<p-3) d;omega
        have u2:¬p∣p-3+1:=by intro d;have :=Nat.le_of_dvd (by omega : 0<p-3+1) d;omega
        have u3:¬p∣n-3+1:=by
          intro d
          have d2:p∣2:=(Nat.dvd_add_left d).mp (by rwa [show 2+(n-3+1)=n by omega])
          have :=Nat.le_of_dvd (by decide : 0<2) d2;omega
        have cg:=Nat.ModEq.sub_right (by omega : 3≤n) (by omega : 3≤p) (agree on.pos hp (korselt p hp pk))
        have no:¬p-1∣n-3:=by
          intro d
          have h:=Nat.modEq_zero_iff_dvd.mp (cg.symm.trans (Nat.modEq_zero_iff_dvd.mpr d))
          have :=Nat.le_of_dvd (by omega : 0<p-3) h;omega
        have full:p-3≡n-3 [MOD (p^1).totient]:=by simpa only [pow_one,Nat.totient_prime hp] using cg.symm
        simpa only [pow_one] using OMA.PrimePowerMestrovic.transfer hp (by omega) (by decide : 0<1)
          (by omega) (by omega) (by omega) (by omega) (evenIndex op large) (evenIndex on (by omega))
          u1 u2 u3 no full (by simpa only [pow_one] using num)
    · exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp squarefreeN p hp)
        (by rw [←pow_two];exact (pow_dvd_pow p (by omega : 2≤k)).trans pk))

#print axioms prime_test
end OMA.CubicCarmichael284759

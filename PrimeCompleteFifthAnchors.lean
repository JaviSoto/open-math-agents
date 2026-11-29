import PrimeCompleteAlmost

namespace OMA.PrimeCompleteWindows.FifthAnchors

open Finset

private def test (q A B C u v w : ℕ) : Bool :=
  let h := (q-1)/5
  let value := ((A:ZMod q)^h)^u * ((B:ZMod q)^h)^v * ((C:ZMod q)^h)^w
  (List.range 7).any fun t => decide (value = ((t:ZMod q)-3)^h)

private theorem sound {m k i q A B C u v w : ℕ} (hk : k≤4) (hi : i<k)
    (hp : q.Prime) (cover : q∣∏ j ∈ range k, (m+j))
    (entry : m+i=A^u*B^v*C^w)
    (order : ∀ t∈[A,B,C], ((t:ZMod q)^((q-1)/5))^5=1) :
    test q A B C (u%5) (v%5) (w%5)=true := by
  obtain ⟨j,hj,hd⟩ := (hp.prime.dvd_finsetProd_iff (fun j => m+j)).mp cover
  have jk := mem_range.mp hj
  have diff : i+3-j+j = i+3 := by omega
  let t := i+3-j
  have rad : (A:ZMod q)^u*(B:ZMod q)^v*(C:ZMod q)^w=(t:ZMod q)-3 := by
    have e := congrArg (fun n:ℕ => (n:ZMod q)) entry
    have dd := congrArg (fun n:ℕ => (n:ZMod q)) diff
    have zero := (ZMod.natCast_eq_zero_iff _ _).2 hd
    change ((t+j:ℕ):ZMod q)=((i+3:ℕ):ZMod q) at dd
    push_cast at e dd zero
    linear_combination -e+zero-dd
  unfold test
  apply List.any_eq_true.mpr
  refine ⟨t,List.mem_range.mpr (by dsimp [t]; omega),decide_eq_true ?_⟩
  have commute (x : ZMod q) (n h : ℕ) : (x^n)^h=(x^h)^n := by rw [←pow_mul,←pow_mul,mul_comm]
  rw [←pow_eq_pow_mod u (order A (by simp)),←pow_eq_pow_mod v (order B (by simp)),
      ←pow_eq_pow_mod w (order C (by simp))]
  simpa only [mul_pow,commute (A:ZMod q) u,commute (B:ZMod q) v,commute (C:ZMod q) w]
    using congrArg (fun x : ZMod q => x^((q-1)/5)) rad

private def many : List ℕ := [31,41,61,71,101]
private def small : List ℕ := [11,31,41]

/-- Every member supported on 5,7,11 must be a fifth power when all primes
through 101 occur. The exponent vector is unrestricted, and the position is arbitrary. -/
theorem five_seven_eleven {m k i u v w : ℕ} (hk : k≤4) (hi : i<k)
    (cover : ∀ q≤101, q.Prime → q∣∏ j ∈ range k, (m+j))
    (entry : m+i=5^u*7^v*11^w) : 5∣u ∧ 5∣v ∧ 5∣w := by
  have tested : many.all (fun q => test q 5 7 11 (u%5) (v%5) (w%5))=true := by
    apply List.all_eq_true.mpr
    intro q hq
    have data : ∀ q∈many, q≤101 ∧ q.Prime ∧ ∀ t∈([5,7,11] : List ℕ), ((t:ZMod q)^((q-1)/5))^5=1 := by
      decide +kernel
    obtain ⟨le,hp,ord⟩ := data q hq
    exact sound hk hi hp (cover q le hp) entry ord
  have table : ∀ a b c : Fin 5, many.all (fun q => test q 5 7 11 a b c)=true →
      a.val=0 ∧ b.val=0 ∧ c.val=0 := by decide +kernel
  simpa [Nat.dvd_iff_mod_eq_zero] using table ⟨_,Nat.mod_lt u (by decide)⟩
    ⟨_,Nat.mod_lt v (by decide)⟩ ⟨_,Nat.mod_lt w (by decide)⟩ tested

/-- For a 2,3-smooth member, the three permissible exponent classes give
one times a fifth power, two times a fifth power or three times a fifth power. -/
theorem two_three {m k i u v : ℕ} (hk : k≤4) (hi : i<k)
    (cover : ∀ q≤41, q.Prime → q∣∏ j ∈ range k, (m+j))
    (entry : m+i=2^u*3^v) :
    (u%5=0 ∧ v%5=0) ∨ (u%5=1 ∧ v%5=0) ∨ (u%5=0 ∧ v%5=1) := by
  have tested : small.all (fun q => test q 2 3 1 (u%5) (v%5) 0)=true := by
    apply List.all_eq_true.mpr
    intro q hq
    have data : ∀ q∈small, q≤41 ∧ q.Prime ∧ ∀ t∈([2,3,1] : List ℕ), ((t:ZMod q)^((q-1)/5))^5=1 := by
      decide +kernel
    obtain ⟨le,hp,ord⟩ := data q hq
    exact sound (w:=0) hk hi hp (cover q le hp) (by simpa using entry) ord
  have table : ∀ a b : Fin 5, small.all (fun q => test q 2 3 1 a b 0)=true →
    (a.val=0 ∧ b.val=0) ∨ (a.val=1 ∧ b.val=0) ∨ (a.val=0 ∧ b.val=1) := by decide +kernel
  exact table ⟨_,Nat.mod_lt u (by decide)⟩ ⟨_,Nat.mod_lt v (by decide)⟩ tested

end OMA.PrimeCompleteWindows.FifthAnchors

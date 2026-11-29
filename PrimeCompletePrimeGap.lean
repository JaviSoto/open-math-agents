import PrimeCompleteWindows

namespace OMA.PrimeCompleteWindows

open Finset

private theorem double_primorial (a : ℕ) (ha : 16 ≤ a) :
    primorial a * 16 ≤ primorial (2*a) := by
  obtain ⟨p,hp,ap,p2⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  let S := (Ico (a+1) (a+a+1)).filter Nat.Prime
  have hin : p ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hp⟩
  have pos : 0 < ∏ i ∈ S, i := prod_pos fun i hi => (mem_filter.mp hi).2.pos
  have bound : p ≤ ∏ i ∈ S, i := Nat.le_of_dvd pos (dvd_prod_of_mem id hin)
  rw [two_mul,primorial_add]
  exact Nat.mul_le_mul_left _ (show 16 ≤ ∏ i ∈ S, i by omega)

/-- On every dyadic interval past 32 the primorial dominates a four-factor window. -/
theorem primorial_gt {m : ℕ} (hm : 32 ≤ m) : (m+3)^4 < primorial m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m<64
    · calc
        (m+3)^4 ≤ 66^4 := Nat.pow_le_pow_left (by omega) _
        _ < primorial 32 := by decide
        _ ≤ primorial m := primorial_mono hm
    · let a := m/2
      have ha : 32≤a := by dsimp [a]; omega
      have prev := ih a (by dsimp [a]; omega) ha
      have le : m+3 ≤ 2*(a+3) := by dsimp [a]; omega
      calc
        (m+3)^4 ≤ (2*(a+3))^4 := Nat.pow_le_pow_left le _
        _ = (a+3)^4*16 := by ring
        _ < primorial a * 16 := by omega
        _ ≤ primorial (2*a) := double_primorial a (by omega)
        _ ≤ primorial m := primorial_mono (by dsimp [a]; omega)

theorem large_prime_excluded {m N p : ℕ} (hm : 32 ≤ m) (hn : 0 < N) (size : N ≤ (m+3)^4)
    (pc : PC N) (hp : p.Prime) (dv : p ∣ N) : p < m := by
  by_contra! h
  have sub : m.primesLE ⊆ N.primeFactors := by
    intro q hq
    obtain ⟨bound,prime⟩ := Nat.mem_primesLE.mp hq
    refine (Nat.mem_primeFactors_of_ne_zero hn.ne').mpr ⟨prime,?_⟩
    rcases eq_or_lt_of_le (bound.trans h) with rfl|lt
    · exact dv
    · exact pc p q hp prime lt dv
  have d : primorial m ∣ N := dvd_trans
    (Finset.prod_dvd_prod_of_subset m.primesLE N.primeFactors id sub) N.prod_primeFactors_dvd
  exact (primorial_gt hm).not_ge ((Nat.le_of_dvd hn d).trans size)

/-- A finite version of PC used only below the proved width-independent cutoff. -/
private def test (N : ℕ) : Prop :=
  ∀ p q : Fin 35, p.val.Prime → q.val.Prime → q.val < p.val → p.val ∣ N → q.val ∣ N

private instance (N : ℕ) : Decidable (test N) := inferInstanceAs (Decidable (∀ _ _, _))

private theorem test_of_pc {N : ℕ} (pc : PC N) : test N :=
  fun p q => pc p q

private theorem finite_three : ∀ a : Fin 32,
    test (a.val*(a.val+1)*(a.val+2)) →
    (a.val.Prime ∨ (a.val+1).Prime ∨ (a.val+2).Prime) → a.val ≤ 5 := by decide +kernel

private theorem finite_four : ∀ a : Fin 32,
    test (a.val*(a.val+1)*(a.val+2)*(a.val+3)) →
    (a.val.Prime ∨ (a.val+1).Prime ∨ (a.val+2).Prime ∨ (a.val+3).Prime) → a.val ≤ 7 := by decide +kernel

/-- Any A398139 solution after 5 lies entirely inside a gap between primes. -/
theorem three_gap (m : ℕ) (hm : 0 < m) (pc : PC (m*(m+1)*(m+2)))
    (hit : m.Prime ∨ (m+1).Prime ∨ (m+2).Prime) : m ≤ 5 := by
  by_cases small : m<32
  · exact finite_three ⟨m,small⟩ (test_of_pc pc) hit
  · have bound : m*(m+1)*(m+2) ≤ (m+3)^4 := by nlinarith [sq_nonneg m]
    have cut := fun p hp => @large_prime_excluded m _ p (by omega) (by positivity) bound pc hp
    rcases hit with h|h|h
    · have := cut m h ⟨(m+1)*(m+2),by ring⟩; omega
    · have := cut (m+1) h ⟨m*(m+2),by ring⟩; omega
    · have := cut (m+2) h (by simp); omega

/-- Any A398140 solution after 7 lies entirely inside a gap between primes. -/
theorem four_gap (m : ℕ) (hm : 0 < m) (pc : PC (m*(m+1)*(m+2)*(m+3)))
    (hit : m.Prime ∨ (m+1).Prime ∨ (m+2).Prime ∨ (m+3).Prime) : m ≤ 7 := by
  by_cases small : m<32
  · exact finite_four ⟨m,small⟩ (test_of_pc pc) hit
  · have bound : m*(m+1)*(m+2)*(m+3) ≤ (m+3)^4 := by nlinarith [sq_nonneg m]
    have cut := fun p hp => @large_prime_excluded m _ p (by omega) (by positivity) bound pc hp
    rcases hit with h|h|h|h
    · have := cut m h ⟨(m+1)*(m+2)*(m+3),by ring⟩; omega
    · have := cut (m+1) h ⟨m*(m+2)*(m+3),by ring⟩; omega
    · have := cut (m+2) h ⟨m*(m+1)*(m+3),by ring⟩; omega
    · have := cut (m+3) h (by simp); omega

private def closedTest (N : ℕ) : Prop :=
  ∀ p ∈ N.primeFactors, ∀ q ∈ p.primesLE, q ∣ N

private instance (N : ℕ) : Decidable (closedTest N) := inferInstanceAs (Decidable (∀ _ ∈ _, ∀ _ ∈ _, _))

private theorem pc_of_closedTest {N : ℕ} (hN : N≠0) (ok : closedTest N) : PC N := by
  intro p q hp hq hlt hdiv
  exact ok p ((Nat.mem_primeFactors_of_ne_zero hN).mpr ⟨hp,hdiv⟩) q
    (Nat.mem_primesLE.mpr ⟨hlt.le,hq⟩)

theorem three_prime_exact {m : ℕ} (hm : 0 < m)
    (hit : m.Prime ∨ (m+1).Prime ∨ (m+2).Prime) :
    PC (m*(m+1)*(m+2)) ↔ m ∈ ({1,2,3,4,5} : Finset ℕ) := by
  constructor
  · intro pc
    have := three_gap m hm pc hit
    simp only [mem_insert,mem_singleton]
    omega
  · intro mem
    apply pc_of_closedTest (by positivity)
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem four_prime_exact {m : ℕ} (hm : 0 < m)
    (hit : m.Prime ∨ (m+1).Prime ∨ (m+2).Prime ∨ (m+3).Prime) :
    PC (m*(m+1)*(m+2)*(m+3)) ↔ m ∈ ({1,2,3,4,5,7} : Finset ℕ) := by
  constructor
  · intro pc
    have le := four_gap m hm pc hit
    have ne : m ≠ 6 := by
      rintro rfl
      have hd := pc 7 5 (by decide) (by decide) (by decide) (by decide)
      norm_num at hd
    simp only [mem_insert,mem_singleton]
    omega
  · intro mem
    apply pc_of_closedTest (by positivity)
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end OMA.PrimeCompleteWindows

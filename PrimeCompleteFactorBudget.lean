import PrimeCompleteAlmost

namespace OMA.PrimeCompleteWindows

/-- A recursively computable index from which the primorial dominates K*(n+3)^e. -/
def height : ℕ → ℕ → ℕ
  | 0, K => K+2
  | e+1, K => 2 * max 4 (height e (K*2^(e+2)))

theorem height_one_le (e K : ℕ) : 1 ≤ height e K := by
  cases e with
  | zero => simp [height]
  | succ e => simp only [height]; omega

theorem dominates (e K n : ℕ) (threshold : height e K ≤ n) : K*(n+3)^e < primorial n := by
  induction e generalizing K n with
  | zero =>
    simp [height] at threshold ⊢
    exact lt_of_lt_of_le (by omega) le_primorial_self
  | succ e ih =>
    let a := n/2
    have ha : max 4 (height e (K*2^(e+2))) ≤ a := by
      dsimp [a]
      simp only [height] at threshold
      omega
    have ha4 := (le_max_left _ _).trans ha
    have prev := ih (K*2^(e+2)) a ((le_max_right _ _).trans ha)
    have step : n+3 ≤ 2*(a+3) := by dsimp [a]; omega
    calc
      K*(n+3)^(e+1) ≤ K*(2*(a+3))^(e+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left step _)
      _ = K*2^(e+1)*(a+3)^e*(a+3) := by rw [mul_pow,pow_succ (a+3)]; ring
      _ ≤ K*2^(e+1)*(a+3)^e*(2*a) := Nat.mul_le_mul_left _ (by omega)
      _ = (K*2^(e+2)*(a+3)^e)*a := by rw [show e+2=(e+1)+1 by omega,pow_succ 2 (e+1)]; ring
      _ < primorial a * a := Nat.mul_lt_mul_of_pos_right prev (by omega)
      _ ≤ primorial (2*a) := double_primorial_large a (by omega)
      _ ≤ primorial n := primorial_mono (by dsimp [a]; omega)

private theorem prod_le {P : ℕ} (L : List ℕ) (h : ∀ p ∈ L, p≤P) : L.prod≤P^L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

/-- Every fixed factor-count class is finite and can be searched to this explicit bound:
if a factor u ≥ m of the prime-complete N ≤ (m+3)^4 has at most e prime factors
counting multiplicity, then m ≤ height(4e,1)^e. -/
theorem factor_budget {m u N e : ℕ} (hu : 0 < u) (hn : 0 < N) (he : 0<e)
    (pc : PC N) (size : N≤(m+3)^4) (mu : m≤u) (div : u∣N)
    (budget : u.primeFactorsList.length ≤ e) : m ≤ (height (e*4) 1)^e := by
  by_cases one : u=1
  · have pos := pow_pos (by have := height_one_le (e*4) 1; omega : 0 < height (e*4) 1) e
    omega
  · have u2 : 2≤u := by omega
    obtain ⟨q,hq,qu⟩ := Nat.exists_prime_and_dvd one
    have hnon : u.primeFactors.Nonempty :=
      ⟨q,(Nat.mem_primeFactors_of_ne_zero hu.ne').mpr ⟨hq,qu⟩⟩
    let P := u.primeFactors.max' hnon
    have hP := (Nat.mem_primeFactors_of_ne_zero hu.ne').mp (Finset.max'_mem _ hnon)
    have hp : P.Prime := hP.1
    have hdiv : P ∣ N := dvd_trans hP.2 div
    have le : u ≤ P^e := by
      calc
        u = u.primeFactorsList.prod := (Nat.prod_primeFactorsList hu.ne').symm
        _ ≤ P^u.primeFactorsList.length := prod_le _ fun p h => Finset.le_max' _ p
          ((Nat.mem_primeFactors_of_ne_zero hu.ne').mpr
            ⟨Nat.prime_of_mem_primeFactorsList h,Nat.dvd_of_mem_primeFactorsList h⟩)
        _ ≤ P^e := Nat.pow_le_pow_right hp.pos budget
    have small : P < height (e*4) 1 := by
      by_contra! big
      have prev := dominates (e*4) 1 P big
      rw [one_mul,pow_mul] at prev
      have a : (3:ℕ) ≤ 3^e := by
        simpa using (Nat.pow_le_pow_right (by decide : 0<3) he : (3:ℕ)^1≤3^e)
      have z := pow_add_pow_le (Nat.zero_le P) (Nat.zero_le 3) he.ne'
      have result := Nat.le_of_dvd hn (primorial_dvd_of_prime hn pc hp hdiv)
      exact prev.not_ge <| result.trans <| size.trans <| Nat.pow_le_pow_left (by omega) _
    exact mu.trans <| le.trans <| Nat.pow_le_pow_left small.le _

theorem three_budget {m i e : ℕ} (hm : 0 < m) (he : 0<e) (hi : i<3)
    (pc : PC (m*(m+1)*(m+2))) (budget : (m+i).primeFactorsList.length ≤ e) :
    m ≤ (height (e*4) 1)^e := by
  apply factor_budget (u := m+i) (by omega) (by positivity) he pc (by nlinarith [sq_nonneg m])
    (by omega) _ budget
  interval_cases i
  · exact ⟨(m+1)*(m+2),by ring⟩
  · exact ⟨m*(m+2),by ring⟩
  · exact ⟨m*(m+1),by ring⟩

theorem four_budget {m i e : ℕ} (hm : 0 < m) (he : 0<e) (hi : i<4)
    (pc : PC (m*(m+1)*(m+2)*(m+3))) (budget : (m+i).primeFactorsList.length ≤ e) :
    m ≤ (height (e*4) 1)^e := by
  apply factor_budget (u := m+i) (by omega) (by positivity) he pc (by nlinarith [sq_nonneg m])
    (by omega) _ budget
  interval_cases i
  · exact ⟨(m+1)*(m+2)*(m+3),by ring⟩
  · exact ⟨m*(m+2)*(m+3),by ring⟩
  · exact ⟨m*(m+1)*(m+3),by ring⟩
  · exact ⟨m*(m+1)*(m+2),by ring⟩

theorem almost_of_three_factors {n : ℕ} (hn : 0 < n) (h : n.primeFactorsList.length ≤ 3) :
    AlmostThree n := by
  have prod := Nat.prod_primeFactorsList hn.ne'
  have prime : ∀ p ∈ n.primeFactorsList, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactorsList hp
  generalize n.primeFactorsList=L at prod h prime
  rcases L with _|⟨a,L⟩
  · exact ⟨1,1,1,Or.inl rfl,Or.inl rfl,Or.inl rfl,by simpa using prod.symm⟩
  rcases L with _|⟨b,L⟩
  · exact ⟨a,1,1,Or.inr (prime a (by simp)),Or.inl rfl,Or.inl rfl,by simpa using prod.symm⟩
  rcases L with _|⟨c,L⟩
  · exact ⟨a,b,1,Or.inr (prime a (by simp)),Or.inr (prime b (by simp)),Or.inl rfl,by simpa using prod.symm⟩
  rcases L with _|⟨d,L⟩
  · exact ⟨a,b,c,Or.inr (prime a (by simp)),Or.inr (prime b (by simp)),Or.inr (prime c (by simp)),
      by simpa [Nat.mul_assoc] using prod.symm⟩
  simp at h
  omega

theorem three_gap_four_factors {m i : ℕ} (hm : 440 < m) (hi : i<3) (pc : PC (m*(m+1)*(m+2))) :
    4 ≤ (m+i).primeFactorsList.length := by
  by_contra! bad
  have low := almost_of_three_factors (show 0 < m+i by omega) (by omega : (m+i).primeFactorsList.length ≤ 3)
  exact hm.not_ge (three_almost (by omega) hi pc low)

theorem four_gap_four_factors {m i : ℕ} (hm : 63 < m) (hi : i<4) (pc : PC (m*(m+1)*(m+2)*(m+3))) :
    4 ≤ (m+i).primeFactorsList.length := by
  by_contra! bad
  have low := almost_of_three_factors (show 0 < m+i by omega) (by omega : (m+i).primeFactorsList.length ≤ 3)
  exact hm.not_ge (four_almost (by omega) hi pc low)

end OMA.PrimeCompleteWindows

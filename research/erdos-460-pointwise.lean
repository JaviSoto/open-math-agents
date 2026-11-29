import OMAStatements.S_erdos_460
import Mathlib

/-!
# Erdős 460 on highly divisible `n`: prime window, rough/smooth offsets, exact CRT size (checked)

Problem `erdos-460` on Left to Solve. The statement `OMA.S_erdos_460` (`a`, `partialSum`, `main`) is
`statements/erdos-460.lean` in lefttosolve2/open-math-agents (stated by @YourFriendPollux, #1017),
imported unchanged as the checker builds it (`OMAStatements.S_erdos_460`). This file is a pointwise companion to
`research/erdos-460-density.lean` (same branch, unchanged).

Results (all for `n` with `primorial T ∣ n`):
* `E460HD.prime_window_term`, `E460HD.window_sum_le`: every prime `p ∈ (T, 2T]` with `p ∤ n` is a term
  (`T ≥ 3`), so `Σ_{T < p ≤ 2T, p ∤ n} 1/p ≤ partialSum n` pointwise. This is strictly beyond the rough-offset
  minorant: e.g. `n = 11550 = 5·2310`, `p = 19`, `n - 19 = 13·887`.
* `E460Charge.charging_obstruction`, `surviving_weight`: by CRT there are `n` (`primorial T ∣ n`, `n ≡ 1` modulo
  every prime of `(T, X]`) for which the single blocker `n - 1` (the term `a₁ = 1`) rejects every prime `p ≤ X`
  whose `p - 1` has a prime factor in `(T, X]`.
* For such admissible `n`, every selected offset `2 ≤ b ≤ X` is `T`-rough while `b - 1` is `T`-smooth
  (`term_rough`, `term_pred_smooth`), so their reciprocal mass is at most `∏_{q ≤ T}(1 - 1/q)⁻¹`, uniformly in `X`
  (`selected_mass`).
* Exact CRT size: `∏_{T<r≤X} r ≤ n - 1` (`crt_size_lower`), an admissible `n < primorial T · ∏_{T<r≤X} r` exists
  (`crt_size_upper`), the least admissible `n_min` satisfies both (`least_admissible`), the window has at most
  `log n / log (T+1)` primes (`window_prime_count`), and, via Mathlib's `Chebyshev.theta_ge`,
  `X log 2 - log (X+1) - 2√X log X - T log 4 ≤ log n_min < X log 4` (`cutoff_vs_least_admissible`):
  the controlled cutoff is `X ≍ log n_min`.
* `a_strictMono` (`n ≥ 2`) and `tail_split`:
  `partialSum n ≤ 1 + ∏_{q ≤ T}(1 - 1/q)⁻¹ + Σ_{selected b ∈ (X, n)} 1/b`.

OPEN (not claimed): the tail `Σ_{selected b ∈ (X, n)} 1/b` above the cutoff, and the pointwise statement `main`
(divergence for every `n`). Nothing here proves or refutes `main`; the obstruction only shows that prime-window
or small-offset arguments cannot give pointwise growth on highly divisible `n`.

Credits and prior work: the rough-offset minorant follows Przemyslaw Chojecki,
https://www.ulam.ai/research/erdos-460-v2.pdf (Prop. 7, Thm. 8); the density result is the earlier snapshot on
this branch. Chebyshev's lower bound is Mathlib's `Chebyshev.theta_ge`. No novelty or solve credit is claimed.

Reproduction pins: formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Lean v4.33.1. With `OMAStatements` built as in
`tools/check.sh`, run `lake env lean` on this file inside the formal-conjectures checkout. Expected:
every `#print axioms` at the end reports `[propext, Classical.choice, Quot.sound]`.

Formalized by Claude Opus 5.5 High (claude-code) for @JaviSoto.
-/

namespace E460HD
open OMA.S_erdos_460 Finset

lemma a_zero (n : ℕ) : a n 0 = 0 := by
  simp only [a]; rw [Nat.strongRec_eq]; rfl

lemma a_one (n : ℕ) : a n 1 = 1 := by
  simp only [a]; rw [Nat.strongRec_eq]; rfl

lemma a_succ_succ (n k : ℕ) : a n (k + 1 + 1) = sInf {m : ℕ | a n (k + 1) < m ∧
    ∀ i : ℕ, ∀ _ : i < k + 1 + 1,
      Int.gcd ((n : ℤ) - (m : ℤ)) ((n : ℤ) - ((a n i : ℕ) : ℤ)) = 1} := by
  simp only [a]; rw [Nat.strongRec_eq]; rfl

/-- One greedy step under the weakest hypothesis: `n - t` coprime to `n - b` for the earlier terms `b < t`. -/
lemma step (n t : ℕ)
    (hc : ∀ i, a n i < t → Int.gcd ((n : ℤ) - (t : ℤ)) ((n : ℤ) - ((a n i : ℕ) : ℤ)) = 1)
    (k : ℕ) (hk : ∀ i ≤ k, a n i < t) : a n k < a n (k + 1) ∧ a n (k + 1) ≤ t := by
  rcases k with _ | k
  · have h0 := hk 0 le_rfl
    rw [a_zero] at h0 ⊢; rw [a_one]; omega
  · rw [a_succ_succ]
    have hmem : t ∈ {m : ℕ | a n (k + 1) < m ∧ ∀ i : ℕ, ∀ _ : i < k + 1 + 1,
        Int.gcd ((n : ℤ) - (m : ℤ)) ((n : ℤ) - ((a n i : ℕ) : ℤ)) = 1} :=
      ⟨hk (k + 1) le_rfl, fun i hi => hc i (hk i (by omega))⟩
    exact ⟨(Nat.sInf_mem ⟨t, hmem⟩).1, Nat.sInf_le hmem⟩

/-- **Greedy membership.** If `1 ≤ t` and `n - t` is coprime to `n - b` for every earlier term `b < t`,
then `t` is a term, with index `≤ t`. -/
theorem greedy_mem (n t : ℕ) (ht1 : 1 ≤ t)
    (hc : ∀ i, a n i < t → Int.gcd ((n : ℤ) - (t : ℤ)) ((n : ℤ) - ((a n i : ℕ) : ℤ)) = 1) :
    ∃ k, k ≤ t ∧ a n k = t := by
  have hex : ∃ k, t ≤ a n k := by
    by_contra hno
    push Not at hno
    have hmono : ∀ k, k ≤ a n k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih => have := (step n t hc k (fun i _ => hno i)).1; omega
    have h1 := hno t
    have h2 := hmono t
    omega
  classical
  set K := Nat.find hex with hKdef
  have hK : t ≤ a n K := Nat.find_spec hex
  have hmin : ∀ i < K, a n i < t := fun i hi => by
    have := Nat.find_min hex hi; omega
  have hK0 : K ≠ 0 := by
    intro h0; rw [h0, a_zero] at hK; omega
  obtain ⟨j, hj⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  have hs := (step n t hc j (fun i hi => hmin i (by omega))).2
  rw [← hj] at hs
  have hidx : ∀ i, i ≤ K → i ≤ a n i := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have := (step n t hc i (fun j hj => hmin j (by omega))).1
      have := ih (by omega)
      omega
  exact ⟨K, by have := hidx K le_rfl; omega, le_antisymm hs hK⟩

/-- Every term is `0`, `1`, or has `n - a_k` coprime to `n` (the condition against `a_0 = 0`). -/
lemma term_cases (n k : ℕ) :
    a n k = 0 ∨ a n k = 1 ∨ Int.gcd ((n : ℤ) - ((a n k : ℕ) : ℤ)) (n : ℤ) = 1 := by
  rcases k with _ | _ | k
  · exact Or.inl (a_zero n)
  · exact Or.inr (Or.inl (a_one n))
  · rw [a_succ_succ]
    by_cases hne : ({m : ℕ | a n (k + 1) < m ∧ ∀ i : ℕ, ∀ _ : i < k + 1 + 1,
        Int.gcd ((n : ℤ) - (m : ℤ)) ((n : ℤ) - ((a n i : ℕ) : ℤ)) = 1} : Set ℕ).Nonempty
    · right; right
      have h := (Nat.sInf_mem hne).2 0 (by omega)
      rw [a_zero] at h
      simpa using h
    · left
      rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]

lemma prime_dvd_primorial {q T : ℕ} (hq : q.Prime) (hqT : q ≤ T) : q ∣ primorial T :=
  Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hq⟩)

/-- **Prime window for highly divisible `n`.** If `primorial T ∣ n`, `T ≥ 3`, `p` is prime with
`T < p ≤ 2T` and `p ∤ n`, then `p` is a term of `a n` (index `≤ p`). -/
theorem prime_window_term (n T p : ℕ) (hT : 3 ≤ T) (hdvd : primorial T ∣ n) (hp : p.Prime)
    (hTp : T < p) (hp2 : p ≤ 2 * T) (hnd : ¬ p ∣ n) : ∃ k, k ≤ p ∧ a n k = p := by
  apply greedy_mem n p (by omega)
  intro i hi
  set b := a n i with hbdef
  by_contra hg
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hg
  have hr1 : (r : ℤ) ∣ (n : ℤ) - (p : ℤ) :=
    (Int.natCast_dvd_natCast.mpr hrd).trans (Int.gcd_dvd_left _ _)
  have hr2 : (r : ℤ) ∣ (n : ℤ) - (b : ℤ) :=
    (Int.natCast_dvd_natCast.mpr hrd).trans (Int.gcd_dvd_right _ _)
  have hr3 : (r : ℤ) ∣ (p : ℤ) - (b : ℤ) := by
    have := dvd_sub hr2 hr1; rwa [show (n : ℤ) - b - (n - p) = p - b by ring] at this
  -- primes `≤ T` divide `n`, so they cannot divide `n - p` (else they divide `p`)
  have hn_r : ∀ q : ℕ, q.Prime → q ≤ T → (q : ℤ) ∣ (n : ℤ) := fun q hq hqT =>
    Int.natCast_dvd_natCast.mpr ((prime_dvd_primorial hq hqT).trans hdvd)
  have hrT : T < r := by
    by_contra hle
    push Not at hle
    have h1 : (r : ℤ) ∣ (p : ℤ) := by
      have := dvd_sub (hn_r r hr hle) hr1; rwa [show (n : ℤ) - (n - p) = p by ring] at this
    have h2 : r ∣ p := Int.natCast_dvd_natCast.mp h1
    have := (Nat.prime_dvd_prime_iff_eq hr hp).mp h2
    omega
  rcases term_cases n i with h0 | h1 | hcop
  · -- `b = 0`: `r ∣ n` and `r ∣ n - p` force `r = p ∣ n`
    rw [← hbdef] at h0
    rw [h0] at hr2 hr3
    push_cast at hr2 hr3
    have h2 : r ∣ p := Int.natCast_dvd_natCast.mp (by simpa using hr3)
    have := (Nat.prime_dvd_prime_iff_eq hr hp).mp h2
    subst this
    exact hnd (Int.natCast_dvd_natCast.mp (by simpa using hr2))
  · -- `b = 1`: `r ∣ p - 1` with `T < r` and `p - 1 < 2r` forces `p = r + 1`, impossible for odd `r`
    rw [← hbdef] at h1
    rw [h1] at hr3
    obtain ⟨c, hc⟩ := hr3
    have hc1 : (p : ℤ) - 1 = r * c := by simpa using hc
    have hcpos : 0 < c := by
      by_contra h; push Not at h; nlinarith [hr.two_le]
    have hclt : c < 2 := by
      by_contra h; push Not at h; nlinarith [hr.two_le]
    have hceq : c = 1 := by omega
    subst hceq
    have hpr : p = r + 1 := by omega
    rcases hr.eq_two_or_odd' with h2 | hodd
    · omega
    · have hev : Even p := by rw [hpr]; exact hodd.add_one
      rcases hp.eq_two_or_odd' with hp2' | hpodd
      · omega
      · exact (Nat.not_even_iff_odd.mpr hpodd) hev
  · -- `b ≥ 2` coprime to `n`: then `b ≤ p - r < T`, but every `2 ≤ b < T` shares a prime `≤ T` with `n`
    rw [← hbdef] at hcop
    have hb2 : 2 ≤ b ∨ b < 2 := by omega
    rcases hb2 with hb2 | hb2
    · have hle : r ≤ p - b := by
        have hpos : (0 : ℤ) < (p : ℤ) - b := by omega
        have := Int.le_of_dvd hpos hr3
        omega
      have hbT : b < T := by omega
      set q := b.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqb : q ∣ b := Nat.minFac_dvd b
      have hqT : q ≤ T := (Nat.minFac_le (by omega)).trans hbT.le
      have hq1 : (q : ℤ) ∣ (n : ℤ) := hn_r q hq hqT
      have hq2 : (q : ℤ) ∣ (n : ℤ) - (b : ℤ) := dvd_sub hq1 (Int.natCast_dvd_natCast.mpr hqb)
      have hq3 : (q : ℤ) ∣ ((Int.gcd ((n : ℤ) - (b : ℤ)) (n : ℤ) : ℕ) : ℤ) := Int.dvd_coe_gcd hq2 hq1
      rw [hcop] at hq3
      have : q ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hq3)
      exact hq.one_lt.ne' (Nat.dvd_one.mp this)
    · -- `b ∈ {0, 1}` was handled above; here `term_cases` returned the coprime branch anyway
      interval_cases b
      · push_cast at hr2 hr3
        have h2 : r ∣ p := Int.natCast_dvd_natCast.mp (by simpa using hr3)
        have := (Nat.prime_dvd_prime_iff_eq hr hp).mp h2
        subst this
        exact hnd (Int.natCast_dvd_natCast.mp (by simpa using hr2))
      · obtain ⟨c, hc⟩ := hr3
        have hc1 : (p : ℤ) - 1 = r * c := by simpa using hc
        have hcpos : 0 < c := by
          by_contra h; push Not at h; nlinarith [hr.two_le]
        have hclt : c < 2 := by
          by_contra h; push Not at h; nlinarith [hr.two_le]
        have hceq : c = 1 := by omega
        subst hceq
        have hpr : p = r + 1 := by omega
        rcases hr.eq_two_or_odd' with h2 | hodd
        · omega
        · have hev : Even p := by rw [hpr]; exact hodd.add_one
          rcases hp.eq_two_or_odd' with hp2' | hpodd
          · omega
          · exact (Nat.not_even_iff_odd.mpr hpodd) hev

/-- **Generalized domination.** Any set of verified terms below `n` (with indices `≤` the value) gives a
lower bound for `partialSum n`. -/
theorem dom_of (n : ℕ) (S : Finset ℕ) (hS : ∀ t ∈ S, 1 ≤ t ∧ t < n ∧ ∃ k, k ≤ t ∧ a n k = t) :
    ∑ t ∈ S, (1 : ℝ) / t ≤ partialSum n := by
  have hw : ∀ t ∈ S, ∃ k, k ≤ t ∧ a n k = t := fun t ht => (hS t ht).2.2
  choose! g hg using hw
  have hinj : Set.InjOn g S := by
    intro x hx y hy hxy
    rw [← (hg x hx).2, ← (hg y hy).2, hxy]
  calc ∑ t ∈ S, (1 : ℝ) / t
      = ∑ t ∈ S, (fun i => if 0 < a n i ∧ a n i < n then (1 : ℝ) / (a n i : ℝ) else 0) (g t) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        obtain ⟨h1, h2, -⟩ := hS t ht
        simp only [(hg t ht).2]
        rw [if_pos ⟨by omega, h2⟩]
    _ = ∑ i ∈ S.image g, (fun i => if 0 < a n i ∧ a n i < n then (1 : ℝ) / (a n i : ℝ) else 0) i :=
        (Finset.sum_image (f := fun i => if 0 < a n i ∧ a n i < n then (1 : ℝ) / (a n i : ℝ) else 0)
          hinj).symm
    _ ≤ ∑ i ∈ Finset.range n, (fun i => if 0 < a n i ∧ a n i < n then (1 : ℝ) / (a n i : ℝ) else 0) i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨-, h2, -⟩ := hS t ht
          rw [Finset.mem_range]
          have := (hg t ht).1
          omega
        · intro i _ _
          split_ifs <;> first | positivity | exact le_rfl
    _ = partialSum n := rfl

open scoped Classical in
/-- **Pointwise lower bound on highly divisible `n`.** For `primorial T ∣ n`, `T ≥ 3`, `2T < n`:
`Σ_{T < p ≤ 2T, p prime, p ∤ n} 1/p ≤ partialSum n`. -/
theorem window_sum_le (n T : ℕ) (hT : 3 ≤ T) (hdvd : primorial T ∣ n) (hn : 2 * T < n) :
    ∑ p ∈ (Ioc T (2 * T)).filter (fun p => p.Prime ∧ ¬ p ∣ n), (1 : ℝ) / p ≤ partialSum n := by
  apply dom_of
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  obtain ⟨⟨hTp, hp2⟩, hpp, hnd⟩ := hp
  exact ⟨by omega, by omega, prime_window_term n T p hT hdvd hpp hTp hp2 hnd⟩

end E460HD

namespace E460Charge
open OMA.S_erdos_460 Finset

lemma a_zero (n : ℕ) : a n 0 = 0 := by
  simp only [a]; rw [Nat.strongRec_eq]; rfl

lemma a_one (n : ℕ) : a n 1 = 1 := by
  simp only [a]; rw [Nat.strongRec_eq]; rfl

lemma a_succ_succ (n k : ℕ) : a n (k + 1 + 1) = sInf {m : ℕ | a n (k + 1) < m ∧
    ∀ i : ℕ, ∀ _ : i < k + 1 + 1,
      Int.gcd ((n : ℤ) - (m : ℤ)) ((n : ℤ) - ((a n i : ℕ) : ℤ)) = 1} := by
  simp only [a]; rw [Nat.strongRec_eq]; rfl

/-- Every nonzero term of index `≥ 2` has `n - a_k` coprime to the blocker `n - 1` (from `a₁ = 1`). -/
lemma coprime_with_one (n k : ℕ) (hk : 2 ≤ k) (hne : a n k ≠ 0) :
    Int.gcd ((n : ℤ) - ((a n k : ℕ) : ℤ)) ((n : ℤ) - 1) = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
  rw [a_succ_succ] at hne ⊢
  set S := {m : ℕ | a n (j + 1) < m ∧ ∀ i : ℕ, ∀ _ : i < j + 1 + 1,
      Int.gcd ((n : ℤ) - (m : ℤ)) ((n : ℤ) - ((a n i : ℕ) : ℤ)) = 1}
  have hS : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hne
    exact hne rfl
  have h := (Nat.sInf_mem hS).2 1 (by omega)
  rw [a_one] at h
  simpa using h

/-- **Rejection by the blocker `b = 1`.** If a prime `r` divides both `n - 1` and `p - 1` (`p ≥ 2`), then
`p` is not a term of `a n`. -/
theorem not_term (n p r : ℕ) (hp2 : 2 ≤ p) (hr : r.Prime) (hrn : (r : ℤ) ∣ (n : ℤ) - 1)
    (hrp : (r : ℤ) ∣ (p : ℤ) - 1) : ¬ ∃ k, a n k = p := by
  rintro ⟨k, hk⟩
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · rw [a_zero] at hk; omega
    · rw [a_one] at hk; omega
  · have hg := coprime_with_one n k hk2 (by omega)
    rw [hk] at hg
    have h1 : (r : ℤ) ∣ (n : ℤ) - (p : ℤ) := by
      have := dvd_sub hrn hrp; rwa [show (n : ℤ) - 1 - (p - 1) = n - p by ring] at this
    have h2 : (r : ℤ) ∣ ((Int.gcd ((n : ℤ) - (p : ℤ)) ((n : ℤ) - 1) : ℕ) : ℤ) := Int.dvd_coe_gcd h1 hrn
    rw [hg] at h2
    have : r ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h2)
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)

lemma prime_gt_coprime_primorial {r T : ℕ} (hr : r.Prime) (hrT : T < r) : Nat.Coprime (primorial T) r := by
  rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]
  intro hd
  obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finset_prod_iff hr.prime _).mp hd
  rw [mem_filter, mem_range] at hq
  have := (Nat.prime_dvd_prime_iff_eq hr hq.2).mp hrq
  omega

/-- **CRT construction.** For every `T, X` there is `n > X` with `primorial T ∣ n` and `r ∣ n - 1` for every
prime `r ∈ (T, X]`. -/
theorem exists_adversarial (T X : ℕ) : ∃ n : ℕ, primorial T ∣ n ∧ X < n ∧
    ∀ r : ℕ, r.Prime → T < r → r ≤ X → (r : ℤ) ∣ (n : ℤ) - 1 := by
  classical
  set Q := ∏ r ∈ (Ioc T X).filter Nat.Prime, r
  have hcop : Nat.Coprime (primorial T) Q := by
    apply Nat.Coprime.prod_right
    intro r hr
    rw [mem_filter, mem_Ioc] at hr
    exact prime_gt_coprime_primorial hr.2 hr.1.1
  have hP : 0 < primorial T := primorial_pos T
  have hQ : 0 < Q := Finset.prod_pos (fun r hr => (mem_filter.mp hr).2.pos)
  obtain ⟨k0, hk0P, hk0Q⟩ := Nat.chineseRemainder hcop 0 1
  refine ⟨k0 + (X + 1) * (primorial T * Q), ?_, ?_, ?_⟩
  · have h1 : primorial T ∣ k0 := (Nat.modEq_zero_iff_dvd.mp hk0P)
    exact dvd_add h1 ⟨(X + 1) * Q, by ring⟩
  · have : X + 1 ≤ (X + 1) * (primorial T * Q) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hP hQ)
    omega
  · intro r hr hTr hrX
    have hrQ : r ∣ Q := Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hTr, hrX⟩, hr⟩)
    have hmod : k0 + (X + 1) * (primorial T * Q) ≡ 1 [MOD Q] := by
      have : (X + 1) * (primorial T * Q) ≡ 0 [MOD Q] := Nat.modEq_zero_iff_dvd.mpr ⟨(X + 1) * primorial T, by ring⟩
      simpa using hk0Q.add this
    have hQd' : (Q : ℤ) ∣ ((k0 + (X + 1) * (primorial T * Q) : ℕ) : ℤ) - 1 := by
      have := (Nat.modEq_iff_dvd.mp hmod.symm); push_cast at this ⊢; simpa using this
    exact (Int.natCast_dvd_natCast.mpr hrQ).trans hQd'

/-- **Concrete obstruction to prime-charging.** For every `T` and `X` there is `n > X`, `primorial T ∣ n`, such
that no prime `p ≤ X` whose `p - 1` has a prime factor in `(T, X]` is a term of `a n`. All rejected primes are
charged to the single blocker `b = 1`, which owns every prime of `(T, X]`. -/
theorem charging_obstruction (T X : ℕ) : ∃ n : ℕ, primorial T ∣ n ∧ X < n ∧
    ∀ p : ℕ, p.Prime → (∃ r : ℕ, r.Prime ∧ T < r ∧ r ≤ X ∧ r ∣ p - 1) → ¬ ∃ k, a n k = p := by
  obtain ⟨n, hdvd, hX, hr⟩ := exists_adversarial T X
  refine ⟨n, hdvd, hX, fun p hp ⟨r, hrp, hTr, hrX, hdiv⟩ => ?_⟩
  apply not_term n p r hp.two_le hrp (hr r hrp hTr hrX)
  have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by push_cast [hp.one_le]; ring
  rw [← this]; exact Int.natCast_dvd_natCast.mpr hdiv

/-- `m ↦ m⁻¹` as a monoid hom `ℕ →* ℝ`. -/
noncomputable def finv : ℕ →* ℝ where
  toFun m := (m : ℝ) ^ (-1 : ℝ)
  map_one' := by simp
  map_mul' m k := by push_cast; exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg k)

lemma smooth_hasSum (N : ℕ) :
    HasSum (fun m : N.smoothNumbers => finv (m : ℕ)) (∏ q ∈ N.primesBelow, (1 - finv q)⁻¹) :=
  (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (f := finv)
    (fun {q} hq => by
      show ‖(q : ℝ) ^ (-1 : ℝ)‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq.one_lt) (by norm_num)) N).2

open scoped Classical in
/-- **Surviving weight is bounded independently of `X`.** If every prime `r ∈ (T, X]` divides `n - 1`, the
primes `p ∈ (T, X]` that are terms of `a n` have total reciprocal weight at most `∏_{q ≤ T} (1 - 1/q)⁻¹`
(they all have `p - 1` built from primes `≤ T`). -/
theorem surviving_weight (n T X : ℕ) (hn : ∀ r : ℕ, r.Prime → T < r → r ≤ X → (r : ℤ) ∣ (n : ℤ) - 1) :
    ∑ p ∈ (Ioc T X).filter (fun p => p.Prime ∧ ∃ k, a n k = p), (1 : ℝ) / p ≤
      ∏ q ∈ (T + 1).primesBelow, (1 - finv q)⁻¹ := by
  set S := (Ioc T X).filter (fun p => p.Prime ∧ ∃ k, a n k = p)
  have hsm : ∀ p ∈ S, p - 1 ∈ (T + 1).smoothNumbers := by
    intro p hp
    rw [mem_filter, mem_Ioc] at hp
    obtain ⟨⟨hTp, hpX⟩, hpp, hterm⟩ := hp
    rw [Nat.mem_smoothNumbers']
    intro q hq hqd
    by_contra hlt
    push Not at hlt
    have hq1 : q ≤ p - 1 := Nat.le_of_dvd (by have := hpp.two_le; omega) hqd
    apply not_term n p q hpp.two_le hq (hn q hq (by omega) (by omega))
    · have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by push_cast [hpp.one_le]; ring
      rw [← this]; exact Int.natCast_dvd_natCast.mpr hqd
    · exact hterm
  have hle1 : ∑ p ∈ S, (1 : ℝ) / p ≤ ∑ p ∈ S, finv (p - 1) := by
    apply sum_le_sum
    intro p hp
    have hp2 : 2 ≤ p := ((mem_filter.mp hp).2.1).two_le
    show (1 : ℝ) / p ≤ ((p - 1 : ℕ) : ℝ) ^ (-1 : ℝ)
    rw [Real.rpow_neg_one, one_div]
    have h1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p - 1)
    have h2 : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
    exact inv_anti₀ (by linarith) h2
  have hinj : Set.InjOn (fun p => p - 1) S := by
    intro x hx y hy hxy
    have := ((mem_filter.mp hx).2.1).two_le; have := ((mem_filter.mp hy).2.1).two_le
    simp only at hxy; omega
  set F := S.image (fun p => p - 1)
  have hF : ∀ m ∈ F, m ∈ (T + 1).smoothNumbers := by
    intro m hm; obtain ⟨p, hp, rfl⟩ := mem_image.mp hm; exact hsm p hp
  have e1 : ∑ p ∈ S, finv (p - 1) = ∑ m ∈ F, finv m := (sum_image hinj).symm
  have e2 : ∑ m ∈ F, finv m = ∑ x ∈ F.subtype (· ∈ (T + 1).smoothNumbers), finv (x : ℕ) := by
    rw [sum_subtype_eq_sum_filter, filter_true_of_mem hF]
  have hle2 : ∑ x ∈ F.subtype (· ∈ (T + 1).smoothNumbers), finv (x : ℕ) ≤
      ∏ q ∈ (T + 1).primesBelow, (1 - finv q)⁻¹ :=
    sum_le_hasSum _ (fun x _ => by show (0 : ℝ) ≤ ((x : ℕ) : ℝ) ^ (-1 : ℝ); positivity) (smooth_hasSum (T + 1))
  linarith [hle1, e1, e2, hle2]

/-! ## All selected offsets in `[2, X]`: rough, with smooth predecessor; uniform mass; CRT size -/

/-- Every term is `0`, `1`, or has `n - a_k` coprime to `n` (the condition against `a₀ = 0`). -/
lemma term_cases (n k : ℕ) :
    a n k = 0 ∨ a n k = 1 ∨ Int.gcd ((n : ℤ) - ((a n k : ℕ) : ℤ)) (n : ℤ) = 1 := by
  rcases k with _ | _ | k
  · exact Or.inl (a_zero n)
  · exact Or.inr (Or.inl (a_one n))
  · rw [a_succ_succ]
    by_cases hne : ({m : ℕ | a n (k + 1) < m ∧ ∀ i : ℕ, ∀ _ : i < k + 1 + 1,
        Int.gcd ((n : ℤ) - (m : ℤ)) ((n : ℤ) - ((a n i : ℕ) : ℤ)) = 1} : Set ℕ).Nonempty
    · right; right
      have h := (Nat.sInf_mem hne).2 0 (by omega)
      rw [a_zero] at h
      simpa using h
    · left
      rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]

lemma prime_dvd_primorial {q T : ℕ} (hq : q.Prime) (hqT : q ≤ T) : q ∣ primorial T :=
  Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hq⟩)

/-- **Selected offsets are `T`-rough.** If `primorial T ∣ n` and `b ≥ 2` is a term, every prime factor of `b`
exceeds `T`. -/
theorem term_rough (n T b : ℕ) (hdvd : primorial T ∣ n) (hb2 : 2 ≤ b) (hterm : ∃ k, a n k = b) :
    ∀ q : ℕ, q.Prime → q ∣ b → T < q := by
  obtain ⟨k, hk⟩ := hterm
  intro q hq hqb
  by_contra hle
  push Not at hle
  rcases term_cases n k with h0 | h1 | hcop
  · omega
  · omega
  · rw [hk] at hcop
    have hq1 : (q : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr ((prime_dvd_primorial hq hle).trans hdvd)
    have hq2 : (q : ℤ) ∣ (n : ℤ) - (b : ℤ) := dvd_sub hq1 (Int.natCast_dvd_natCast.mpr hqb)
    have hq3 : (q : ℤ) ∣ ((Int.gcd ((n : ℤ) - (b : ℤ)) (n : ℤ) : ℕ) : ℤ) := Int.dvd_coe_gcd hq2 hq1
    rw [hcop] at hq3
    have : q ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hq3)
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)

/-- **Selected offsets have `T`-smooth predecessor.** If every prime `r ∈ (T, X]` divides `n - 1` and
`2 ≤ b ≤ X` is a term, then `b - 1` has all prime factors `≤ T`. -/
theorem term_pred_smooth (n T X b : ℕ) (hn : ∀ r : ℕ, r.Prime → T < r → r ≤ X → (r : ℤ) ∣ (n : ℤ) - 1)
    (hb2 : 2 ≤ b) (hbX : b ≤ X) (hterm : ∃ k, a n k = b) : b - 1 ∈ (T + 1).smoothNumbers := by
  rw [Nat.mem_smoothNumbers']
  intro r hr hrd
  by_contra hlt
  push Not at hlt
  have hr1 : r ≤ b - 1 := Nat.le_of_dvd (by omega) hrd
  have hrp : (r : ℤ) ∣ (b : ℤ) - 1 := by
    have : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by push_cast [(by omega : 1 ≤ b)]; ring
    rw [← this]; exact Int.natCast_dvd_natCast.mpr hrd
  exact not_term n b r hb2 hr (hn r hr (by omega) (by omega)) hrp hterm

open scoped Classical in
/-- **Uniform mass bound.** Under the CRT condition, the selected offsets in `[2, X]` have reciprocal mass at
most `∏_{q ≤ T} (1 - 1/q)⁻¹`, for EVERY `X`. -/
theorem selected_mass (n T X : ℕ) (hn : ∀ r : ℕ, r.Prime → T < r → r ≤ X → (r : ℤ) ∣ (n : ℤ) - 1) :
    ∑ b ∈ (Icc 2 X).filter (fun b => ∃ k, a n k = b), (1 : ℝ) / b ≤
      ∏ q ∈ (T + 1).primesBelow, (1 - finv q)⁻¹ := by
  set S := (Icc 2 X).filter (fun b => ∃ k, a n k = b)
  have hsm : ∀ b ∈ S, b - 1 ∈ (T + 1).smoothNumbers := by
    intro b hb
    rw [mem_filter, mem_Icc] at hb
    exact term_pred_smooth n T X b hn hb.1.1 hb.1.2 hb.2
  have hle1 : ∑ b ∈ S, (1 : ℝ) / b ≤ ∑ b ∈ S, finv (b - 1) := by
    apply sum_le_sum
    intro b hb
    have hb2 : 2 ≤ b := (mem_Icc.mp (mem_filter.mp hb).1).1
    show (1 : ℝ) / b ≤ ((b - 1 : ℕ) : ℝ) ^ (-1 : ℝ)
    rw [Real.rpow_neg_one, one_div]
    have h1 : (1 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - 1)
    have h2 : ((b - 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 1
    exact inv_anti₀ (by linarith) h2
  have hinj : Set.InjOn (fun b => b - 1) S := by
    intro x hx y hy hxy
    have := (mem_Icc.mp (mem_filter.mp hx).1).1; have := (mem_Icc.mp (mem_filter.mp hy).1).1
    simp only at hxy; omega
  set F := S.image (fun b => b - 1)
  have hF : ∀ m ∈ F, m ∈ (T + 1).smoothNumbers := by
    intro m hm; obtain ⟨b, hb, rfl⟩ := mem_image.mp hm; exact hsm b hb
  have e1 : ∑ b ∈ S, finv (b - 1) = ∑ m ∈ F, finv m := (sum_image hinj).symm
  have e2 : ∑ m ∈ F, finv m = ∑ x ∈ F.subtype (· ∈ (T + 1).smoothNumbers), finv (x : ℕ) := by
    rw [sum_subtype_eq_sum_filter, filter_true_of_mem hF]
  have hle2 : ∑ x ∈ F.subtype (· ∈ (T + 1).smoothNumbers), finv (x : ℕ) ≤
      ∏ q ∈ (T + 1).primesBelow, (1 - finv q)⁻¹ :=
    sum_le_hasSum _ (fun x _ => by show (0 : ℝ) ≤ ((x : ℕ) : ℝ) ^ (-1 : ℝ); positivity) (smooth_hasSum (T + 1))
  linarith [hle1, e1, e2, hle2]

/-- **CRT size, lower side.** Any `n ≥ 2` with `r ∣ n - 1` for all primes `r ∈ (T, X]` has
`∏_{T < r ≤ X} r ≤ n - 1`. So the controlled cutoff `X` satisfies `θ(X) - θ(T) ≤ log n`. -/
theorem crt_size_lower (n T X : ℕ) (hn2 : 2 ≤ n)
    (hn : ∀ r : ℕ, r.Prime → T < r → r ≤ X → (r : ℤ) ∣ (n : ℤ) - 1) :
    ∏ r ∈ (Ioc T X).filter Nat.Prime, r ≤ n - 1 := by
  apply Nat.le_of_dvd (by omega)
  apply Finset.prod_primes_dvd
  · intro r hr; exact (Nat.prime_iff.mp (mem_filter.mp hr).2)
  · intro r hr
    rw [mem_filter, mem_Ioc] at hr
    have h := hn r hr.2 hr.1.1 hr.1.2
    have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by push_cast [(by omega : 1 ≤ n)]; ring
    rw [← this] at h; exact Int.natCast_dvd_natCast.mp h

/-- **CRT size, upper side.** There is an admissible `n` (`primorial T ∣ n`, `r ∣ n - 1` for all primes
`r ∈ (T, X]`) with `n < primorial T · ∏_{T < r ≤ X} r`. -/
theorem crt_size_upper (T X : ℕ) : ∃ n : ℕ, primorial T ∣ n ∧
    (∀ r : ℕ, r.Prime → T < r → r ≤ X → (r : ℤ) ∣ (n : ℤ) - 1) ∧
    n < primorial T * ∏ r ∈ (Ioc T X).filter Nat.Prime, r := by
  classical
  set Q := ∏ r ∈ (Ioc T X).filter Nat.Prime, r
  have hcop : Nat.Coprime (primorial T) Q := by
    apply Nat.Coprime.prod_right
    intro r hr
    rw [mem_filter, mem_Ioc] at hr
    exact prime_gt_coprime_primorial hr.2 hr.1.1
  have hP : 0 < primorial T := primorial_pos T
  have hQ : 0 < Q := Finset.prod_pos (fun r hr => (mem_filter.mp hr).2.pos)
  set k0 := Nat.chineseRemainder hcop 0 1
  refine ⟨k0, Nat.modEq_zero_iff_dvd.mp k0.2.1, ?_, Nat.chineseRemainder_lt_mul hcop 0 1 hP.ne' hQ.ne'⟩
  intro r hr hTr hrX
  have hrQ : r ∣ Q := Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hTr, hrX⟩, hr⟩)
  have hQd : (Q : ℤ) ∣ ((k0 : ℕ) : ℤ) - 1 := by
    have := Nat.modEq_iff_dvd.mp k0.2.2.symm; push_cast at this ⊢; simpa using this
  exact (Int.natCast_dvd_natCast.mpr hrQ).trans hQd

/-- **Cutoff limitation in prime count.** For admissible `n ≥ 2`, the window `(T, X]` contains at most
`log n / log (T + 1)` primes: `(T + 1) ^ #{primes in (T, X]} ≤ n - 1`. -/
theorem window_prime_count (n T X : ℕ) (hn2 : 2 ≤ n)
    (hn : ∀ r : ℕ, r.Prime → T < r → r ≤ X → (r : ℤ) ∣ (n : ℤ) - 1) :
    (T + 1) ^ ((Ioc T X).filter Nat.Prime).card ≤ n - 1 := by
  calc (T + 1) ^ ((Ioc T X).filter Nat.Prime).card
      = ∏ _r ∈ (Ioc T X).filter Nat.Prime, (T + 1) := by rw [prod_const]
    _ ≤ ∏ r ∈ (Ioc T X).filter Nat.Prime, r := by
        apply Finset.prod_le_prod' ; intro r hr
        rw [mem_filter, mem_Ioc] at hr; omega
    _ ≤ n - 1 := crt_size_lower n T X hn2 hn

/-! ## Strict monotonicity of the greedy sequence (for `n ≥ 2`) and the exact tail decomposition -/

/-- No term equals `n` (for `n ≥ 2`): a nonzero term of index `≥ 2` has `gcd(n - a, n) = 1`. -/
lemma term_ne_n (n k : ℕ) (hn : 2 ≤ n) : a n k ≠ n := by
  rcases term_cases n k with h0 | h1 | hcop
  · omega
  · omega
  · intro h
    rw [h, sub_self, Int.gcd_zero_left] at hcop
    simp at hcop; omega

/-- The defining set of `a n (k+2)` is nonempty: `m = n - 1 + c·M` with `M = ∏ |n - a_i|`. -/
lemma def_set_nonempty (n k : ℕ) (hn : 2 ≤ n) :
    ({m : ℕ | a n (k + 1) < m ∧ ∀ i : ℕ, ∀ _ : i < k + 1 + 1,
      Int.gcd ((n : ℤ) - (m : ℤ)) ((n : ℤ) - ((a n i : ℕ) : ℤ)) = 1} : Set ℕ).Nonempty := by
  set M : ℕ := ∏ i ∈ range (k + 2), Int.natAbs ((n : ℤ) - ((a n i : ℕ) : ℤ))
  have hM : 0 < M := Finset.prod_pos (fun i _ => Int.natAbs_pos.mpr (by
    have := term_ne_n n i hn; omega))
  set c := a n (k + 1) + 1
  refine ⟨n - 1 + c * M, ?_, ?_⟩
  · have : c ≤ c * M := Nat.le_mul_of_pos_right c hM
    omega
  · intro i hi
    have hD : ((n : ℤ) - ((a n i : ℕ) : ℤ)) ∣ (M : ℤ) := by
      have h1 : Int.natAbs ((n : ℤ) - ((a n i : ℕ) : ℤ)) ∣ M :=
        Finset.dvd_prod_of_mem _ (mem_range.mpr (by omega))
      exact Int.dvd_natCast.mpr (by simpa using h1)
    obtain ⟨e, he⟩ := hD
    have hval : (n : ℤ) - ((n - 1 + c * M : ℕ) : ℤ) = 1 - (c : ℤ) * M := by
      push_cast [(by omega : 1 ≤ n)]; ring
    rw [hval, ← Int.isCoprime_iff_gcd_eq_one]
    refine ⟨1, (c : ℤ) * e, ?_⟩
    rw [he]; ring

/-- **Strict monotonicity.** For `n ≥ 2`, the greedy sequence is strictly increasing. -/
theorem a_strictMono (n : ℕ) (hn : 2 ≤ n) : StrictMono (a n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rcases k with _ | k
  · rw [a_zero, a_one]; omega
  · rw [a_succ_succ]
    exact (Nat.sInf_mem (def_set_nonempty n k hn)).1

open scoped Classical in
/-- **Exact tail decomposition.** For `n ≥ 2` admissible at cutoff `X`, with `V` the set of selected values in
`(0, n)` (indices `< n`): `partialSum n = Σ_{b ∈ V} 1/b ≤ 1 + ∏_{q ≤ T}(1 - 1/q)⁻¹ + Σ_{b ∈ V, X < b} 1/b`. -/
theorem tail_split (n T X : ℕ) (hn2 : 2 ≤ n)
    (hn : ∀ r : ℕ, r.Prime → T < r → r ≤ X → (r : ℤ) ∣ (n : ℤ) - 1) :
    partialSum n ≤ 1 + ∏ q ∈ (T + 1).primesBelow, (1 - finv q)⁻¹ +
      ∑ b ∈ (((range n).filter (fun i => 0 < a n i ∧ a n i < n)).image (a n)).filter (fun b => X < b),
        (1 : ℝ) / b := by
  set I := (range n).filter (fun i => 0 < a n i ∧ a n i < n)
  set V := I.image (a n)
  have hinj : Set.InjOn (a n) I := fun x _ y _ h => (a_strictMono n hn2).injective h
  have hps : partialSum n = ∑ b ∈ V, (1 : ℝ) / b := by
    unfold partialSum
    rw [← sum_filter, sum_image hinj]
  rw [hps, ← sum_filter_add_sum_filter_not V (fun b => X < b)]
  have hmid : ∑ b ∈ V.filter (fun b => ¬ X < b), (1 : ℝ) / b ≤
      1 + ∏ q ∈ (T + 1).primesBelow, (1 - finv q)⁻¹ := by
    rw [← sum_filter_add_sum_filter_not (V.filter (fun b => ¬ X < b)) (fun b => b = 1)]
    have h1 : ∑ b ∈ (V.filter (fun b => ¬ X < b)).filter (fun b => b = 1), (1 : ℝ) / b ≤ 1 := by
      calc _ ≤ ∑ b ∈ ({1} : Finset ℕ), (1 : ℝ) / b := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro b hb; rw [mem_filter] at hb; rw [mem_singleton]; exact hb.2
            · intro b _ _; positivity
        _ = 1 := by simp
    have h2 : ∑ b ∈ (V.filter (fun b => ¬ X < b)).filter (fun b => ¬ b = 1), (1 : ℝ) / b ≤
        ∏ q ∈ (T + 1).primesBelow, (1 - finv q)⁻¹ := by
      refine le_trans ?_ (selected_mass n T X hn)
      apply sum_le_sum_of_subset_of_nonneg
      · intro b hb
        simp only [mem_filter, V, I, mem_image, mem_range] at hb
        obtain ⟨⟨⟨i, ⟨-, hpos, -⟩, rfl⟩, hX⟩, h1⟩ := hb
        rw [mem_filter, mem_Icc]
        exact ⟨⟨by omega, by omega⟩, i, rfl⟩
      · intro b _ _; positivity
    linarith
  linarith

/-- **Least admissible `n` (precise CRT size).** For `T ≥ 2` with a prime in `(T, X]`, the least `n ≥ 2` with
`primorial T ∣ n` and `r ∣ n - 1` for all primes `r ∈ (T, X]` satisfies
`Q_X + 1 ≤ n_min < primorial T · Q_X`, where `Q_X = ∏_{T < r ≤ X} r`; i.e. `θ(X) - θ(T) < log n_min < θ(X)`. -/
theorem least_admissible (T X : ℕ) (hT : 2 ≤ T) (hprime : ∃ r, r.Prime ∧ T < r ∧ r ≤ X) :
    ∃ nmin : ℕ, 2 ≤ nmin ∧ primorial T ∣ nmin ∧
      (∀ r : ℕ, r.Prime → T < r → r ≤ X → (r : ℤ) ∣ (nmin : ℤ) - 1) ∧
      (∀ m : ℕ, 2 ≤ m → primorial T ∣ m → (∀ r : ℕ, r.Prime → T < r → r ≤ X → (r : ℤ) ∣ (m : ℤ) - 1) →
        nmin ≤ m) ∧
      (∏ r ∈ (Ioc T X).filter Nat.Prime, r) + 1 ≤ nmin ∧
      nmin < primorial T * ∏ r ∈ (Ioc T X).filter Nat.Prime, r := by
  classical
  set Q := ∏ r ∈ (Ioc T X).filter Nat.Prime, r
  obtain ⟨n0, hd0, hr0, hlt0⟩ := crt_size_upper T X
  have hP2 : 2 ≤ primorial T := Nat.le_of_dvd (primorial_pos T) (prime_dvd_primorial Nat.prime_two hT)
  obtain ⟨r0, hr0p, hTr0, hr0X⟩ := hprime
  have hn0_2 : 2 ≤ n0 := by
    by_contra h; push Not at h
    interval_cases n0
    · have := hr0 r0 hr0p hTr0 hr0X
      have : r0 ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using this)
      exact hr0p.one_lt.ne' (Nat.dvd_one.mp this)
    · have := Nat.le_of_dvd one_pos hd0; omega
  let Pm : ℕ → Prop := fun m => 2 ≤ m ∧ primorial T ∣ m ∧
    ∀ r : ℕ, r.Prime → T < r → r ≤ X → (r : ℤ) ∣ (m : ℤ) - 1
  have hex : ∃ m, Pm m := ⟨n0, hn0_2, hd0, hr0⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1, (Nat.find_spec hex).2.2,
    fun m hm2 hmd hmr => Nat.find_min' hex ⟨hm2, hmd, hmr⟩, ?_, ?_⟩
  · have := crt_size_lower (Nat.find hex) T X (Nat.find_spec hex).1 (Nat.find_spec hex).2.2
    have := (Nat.find_spec hex).1
    omega
  · exact lt_of_le_of_lt (Nat.find_min' hex ⟨hn0_2, hd0, hr0⟩) hlt0

/-- `primorial X = primorial T · ∏_{T < r ≤ X prime} r` for `T ≤ X`. -/
lemma primorial_split (T X : ℕ) (h : T ≤ X) :
    primorial X = primorial T * ∏ r ∈ (Ioc T X).filter Nat.Prime, r := by
  unfold primorial
  have hset : (range (X + 1)).filter Nat.Prime =
      (range (T + 1)).filter Nat.Prime ∪ (Ioc T X).filter Nat.Prime := by
    ext p; simp only [mem_filter, mem_range, mem_union, mem_Ioc]; constructor
    · rintro ⟨h1, h2⟩; by_cases hp : p ≤ T
      · exact Or.inl ⟨by omega, h2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h3⟩, h2⟩) <;> exact ⟨by omega, h2⟩
  rw [hset, prod_union]
  rw [disjoint_left]; intro p h1 h2
  simp only [mem_filter, mem_range, mem_Ioc] at h1 h2; omega

/-- **Explicit cutoff vs least admissible `n` (two-sided, unconditional).** For `2 ≤ T ≤ X` with a prime in
`(T, X]`, the least admissible `n_min ≥ 2` satisfies
`X·log 2 - log (X+1) - 2√X·log X - T·log 4 ≤ log n_min < X·log 4`.
So the controlled cutoff is `X ≍ log n_min`: `X ≤ (1 + o(1))·(log n_min + T log 4)/log 2` and `X > log n_min / log 4`. -/
theorem cutoff_vs_least_admissible (T X : ℕ) (hT : 2 ≤ T) (hTX : T ≤ X)
    (hprime : ∃ r, r.Prime ∧ T < r ∧ r ≤ X) :
    ∃ nmin : ℕ, 2 ≤ nmin ∧ primorial T ∣ nmin ∧
      (∀ r : ℕ, r.Prime → T < r → r ≤ X → (r : ℤ) ∣ (nmin : ℤ) - 1) ∧
      (∀ m : ℕ, 2 ≤ m → primorial T ∣ m → (∀ r : ℕ, r.Prime → T < r → r ≤ X → (r : ℤ) ∣ (m : ℤ) - 1) →
        nmin ≤ m) ∧
      (X : ℝ) * Real.log 2 - Real.log (X + 1) - 2 * √(X : ℝ) * Real.log X - T * Real.log 4 ≤ Real.log nmin ∧
      Real.log nmin < X * Real.log 4 := by
  obtain ⟨nmin, h2, hd, hr, hmin, hQ, hlt⟩ := least_admissible T X hT hprime
  refine ⟨nmin, h2, hd, hr, hmin, ?_, ?_⟩
  · set Q := ∏ r ∈ (Ioc T X).filter Nat.Prime, r
    have hth := Chebyshev.theta_ge X
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, primorial_split T X hTX] at hth
    have hP : 0 < primorial T := primorial_pos T
    have hQpos : 0 < Q := Finset.prod_pos (fun r hr => (mem_filter.mp hr).2.pos)
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at hth
    have hPle : Real.log (primorial T) ≤ T * Real.log 4 := by
      have : ((primorial T : ℕ) : ℝ) ≤ (4 : ℝ) ^ T := by exact_mod_cast primorial_le_four_pow T
      calc Real.log (primorial T) ≤ Real.log ((4 : ℝ) ^ T) := Real.log_le_log (by positivity) this
        _ = T * Real.log 4 := by rw [Real.log_pow]
    have hQle : Real.log Q ≤ Real.log nmin := by
      apply Real.log_le_log (by positivity); exact_mod_cast (by omega : Q ≤ nmin)
    linarith
  · have hP : 0 < primorial T := primorial_pos T
    have h1 : ((nmin : ℕ) : ℝ) < (primorial X : ℝ) := by
      rw [primorial_split T X hTX]; exact_mod_cast hlt
    have h2' : (primorial X : ℝ) ≤ (4 : ℝ) ^ X := by exact_mod_cast primorial_le_four_pow X
    calc Real.log nmin < Real.log ((4 : ℝ) ^ X) := Real.log_lt_log (by positivity) (by linarith)
      _ = X * Real.log 4 := by rw [Real.log_pow]

end E460Charge

#print axioms E460HD.greedy_mem
#print axioms E460HD.prime_window_term
#print axioms E460HD.window_sum_le
#print axioms E460Charge.charging_obstruction
#print axioms E460Charge.surviving_weight
#print axioms E460Charge.term_rough
#print axioms E460Charge.term_pred_smooth
#print axioms E460Charge.selected_mass
#print axioms E460Charge.crt_size_lower
#print axioms E460Charge.crt_size_upper
#print axioms E460Charge.window_prime_count
#print axioms E460Charge.a_strictMono
#print axioms E460Charge.tail_split
#print axioms E460Charge.least_admissible
#print axioms E460Charge.cutoff_vs_least_admissible

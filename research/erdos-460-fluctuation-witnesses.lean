import OMAStatements.S_erdos_460
import Mathlib

/-!
# Erdős 460: extremal residue classes and positive-density witnesses for the fluctuations (finite Lean)

Problem `erdos-460` on Left to Solve. The statement `OMA.S_erdos_460` (`a`, `partialSum`, `main`) is
`statements/erdos-460.lean` in lefttosolve2/open-math-agents (stated by @YourFriendPollux, #1017),
imported unchanged as the checker builds it (`OMAStatements.S_erdos_460`). This file is a companion to
`research/erdos-460-density.lean`, `research/erdos-460-pointwise.lean`, `research/erdos-460-crt-composite.lean`,
`research/erdos-460-block-progression.lean` and `research/erdos-460-window-tail-and-mean.lean` (same branch, all
unchanged). It is self-contained and re-proves the pieces it needs in its own namespace.

Write `S(n) = partialSum n` and `F₁(T)(n) = roughPrefix T n = Σ_{2 ≤ b ≤ T, b < minFac(n-b)} 1/b` (the rough
offsets; each is selected).

## Part I — checked in Lean (this file)

* `E460Charge.roughPrefix_zero`: if `primorial T ∣ n` and `n > T`, then `F₁(T)(n) = 0`. Every `b ≤ T` shares its
  least prime with `n`.
* `E460Charge.rough_iff_succ_prime`, `roughPrefix_top`: if `primorial (T+1) ∣ n + 1` and `n ≥ T + 2`, then a
  `b ≤ T` is rough iff `b + 1` is prime, so `F₁(T)(n) = Σ_{p ∈ [3, T+1] prime} 1/(p - 1)`.
* `E460Charge.selected_minFac_gt_of_primorial_dvd`: on the class `primorial T ∣ n`, every selected `b ≥ 2` with
  `b < n` and `n - b ≥ 2` has `minFac(n - b) > T`. So the nonrough ("proper") selected mass there involves only
  least primes `> T`, apart from the unit offset `b = n - 1` (`n - b = 1`), which costs at most `1/(n - 1)`.
* `E460Charge.mean_to_witness_le`, `mean_to_witness_ge`: an average bound on a nonempty finite set gives a witness.
* `E460Charge.cs_support`, `witness_count`: for `X ≥ 0` with class mean `Σ_C X ≥ |C|` and global
  `Σ_s X² ≤ K|s|` (`C ⊆ s`), `#{n ∈ C : X n > 0} ≥ |C|² / (K |s|)`. This is the Cauchy–Schwarz witness count.

## Part II — cited analytic inputs (not formalized here)

* T. Tao, *254A Notes 4* (21 Jan 2015): Corollary 19 (fundamental lemma, κ = 1, 2), Theorem 30 (Selberg upper
  bound), Theorem 32 (sieving an interval). T. Tao, *254A Notes 1* (23 Nov 2014): Theorems 13, 15, 26 (Mertens).
* K. (Steve) Fan, J. Number Theory 260 (2024) 120–150, Cor. 1.2 and eq. (1.3) (rough-number counts Φ(x, y)).
* H. L. Montgomery and K. Soundararajan, *Primes in short intervals* (2004), eq. (17) (average of the singular
  series), used for the variance of `F₁` in dyadic blocks.

## Part III — the integer argument (rigorous given Part II, not checked in Lean)

* **Uniform L² of the rough fluctuations.** Split `F₁` into dyadic blocks `b ∈ (B, 2B]`, `B ≤ N^δ`, plus a
  late tail. A pair sieve (Cor 19, κ = 2) at the actual `s_B = log N/(2 log B)`, with the singular-series average,
  gives `sd ≪ B^{-3/8+ε} + (B log B)^{-1/2} + e^{-c log N/(2 log B)}/log B + N^{-1/4} log^{3/2} N` per block.
  The last term is the finite-`N` sieve remainder, from `Σ_{d ≤ N^{1/2}} |r_d| ≪ N^{1/2} log N` with
  `|r_d| ≤ 2^{ω(d)}`. Minkowski's inequality sums these to `O(1) + O(N^{-1/4} log^{5/2} N)`, and the late tail
  is `O_δ(1)` pointwise. So `(1/N) Σ_{n≤N} (F₁(n) − mean)² = O(1)` uniformly in `N`.
* **Double-exponential tail.** Split at `T = exp(e^{at})` and `Y = N^{e^{−at}}`. The prefix and the late tail
  deviate by `≤ 2.1 a t + C` deterministically (Thm 32 with partial summation). The middle piece has
  `sd ≪ exp(−c e^{at}) + N^{−c}`. Chebyshev's inequality then gives
  `sup_N P_{n≤N}(|F₁ − E F₁| > t) ≪ exp(−c e^{ct})`.
* **Positive-density fluctuations on both sides.** Fix `T`, let `N → ∞`, and take `n ∈ (N/2, N]` in the classes
  `n ≡ 0 (mod P_T)` and `n ≡ −1 (mod P_{T+1})`.
  - Write `n = r + P k`. The fundamental lemma in `k` handles `T < b ≤ N^{0.01}`. Each `b` carries a relative
    error `O(e^{-s_b})`, with `s_b = log(N/P)/(2 log b) ≥ 49`, and an absolute remainder `O((N/P)^{1/2})`. Summed
    against the eligible-`b` counts, these contribute `O(∫_0^{0.01} e^{-c/(2u)} du/u) + O((N/P)^{-1/2} log N)`
    to the conditional mean. The second term is the explicit finite-`N` remainder.
  - Beyond `N^{0.01}`, the selected tail is `O(1)` pointwise.
  - On class 0, every selected `b` with `b < n` and `n - b ≥ 2` has least prime `> T` (Part I). The unit offset
    `b = n - 1` adds at most `1/(n - 1)`. A conditioned CRT bound
    `≤ 1[(b, P_T) = 1] V(p−)/(p V(T))`, together with an eligible-`b` sieve, keeps its mean `O(1)` uniformly in `T`.
  - So the conditional means of `Δ(n) = S(n) − e^{−γ} log log N` are `≤ −e^{−γ} log log T + C` on class 0 and
    `≥ (1 − e^{−γ}) log log T − C` on class −1, by `roughPrefix_zero` and `roughPrefix_top`.
  - The global bound `Σ Δ² ≤ K N` comes from the uniform L², the secondary mean (Fan) and the proper moments.
  - With `witness_count` this gives: **for every fixed `t > 0`, the sets
    `{n : S(n) > e^{−γ} log log n + t}` and `{n : S(n) < e^{−γ} log log n − t}` both have positive lower density.**
    Explicitly, `witness_count` with class density `d = 1/P` inside `(N/2, N]` (`P = P_T` or `P_{T+1}`, with
    `T = T(t)`) and `X = (±Δ − t)⁺`, `Σ X² ≤ 2(K + t²)|s|`, gives a lower density at least
    `c_t / P² > 0` with `c_t = 1/(4(K + t²))`, for `N ≥ N₀(t)`. Only this positive lower bound is claimed; no
    asymptotic for the densities is asserted.

## Scope

All of Part III is about densities of integers and depends on Part II. **Open, and not claimed:**
* the full integer limit law (no cutoff) of the fluctuations;
* the pointwise divergence statement `main` (all `n`), which this file does not touch.

Checked with formal-conjectures 9097e2f9, Mathlib 0df444a360ea, Lean v4.33.1. All audited theorems use only
`propext`, `Classical.choice` and `Quot.sound`.
-/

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

/-- Selected values with distinct indices have coprime differences (any order of indices `i < k`). -/
lemma terms_coprime (n i k : ℕ) (hn : 2 ≤ n) (hik : a n i < a n k) :
    Int.gcd ((n : ℤ) - ((a n k : ℕ) : ℤ)) ((n : ℤ) - ((a n i : ℕ) : ℤ)) = 1 := by
  have hlt : i < k := (a_strictMono n hn).lt_iff_lt.mp hik
  rcases k with _ | _ | j
  · omega
  · have : i = 0 := by omega
    subst this
    rw [a_zero, a_one, ← Int.isCoprime_iff_gcd_eq_one]
    exact ⟨-1, 1, by push_cast; ring⟩
  · rw [a_succ_succ]
    exact (Nat.sInf_mem (def_set_nonempty n j hn)).2 i hlt

/-- Natural-number form: two selected values `c < b < n` have coprime differences `n - b`, `n - c`. -/
lemma terms_coprime_nat (n b c : ℕ) (hn : 2 ≤ n) (hb : ∃ k, a n k = b) (hc : ∃ k, a n k = c)
    (hcb : c < b) (hbn : b < n) : Nat.Coprime (n - b) (n - c) := by
  obtain ⟨k, rfl⟩ := hb
  obtain ⟨i, rfl⟩ := hc
  have h := terms_coprime n i k hn hcb
  have e1 : ((n - a n k : ℕ) : ℤ) = (n : ℤ) - ((a n k : ℕ) : ℤ) := by push_cast [hbn.le]; ring
  have e2 : ((n - a n i : ℕ) : ℤ) = (n : ℤ) - ((a n i : ℕ) : ℤ) := by
    push_cast [(by omega : a n i ≤ n)]; ring
  rw [← e1, ← e2, Int.gcd_natCast_natCast] at h
  exact h

open scoped Classical in
/-- Rough prefix up to `T`. -/
noncomputable def roughPrefix (T n : ℕ) : ℝ :=
  ∑ b ∈ (Icc 2 T).filter (fun b => b < (n - b).minFac), (1 : ℝ) / b

/-- **Bottom extremal residue.** If `primorial T ∣ n` and `n > T`, then `F₁(T)(n) = 0`. Every `2 ≤ b ≤ T` shares
its least prime `q ≤ b` with `n`, so `minFac(n - b) ≤ q ≤ b`. -/
theorem roughPrefix_zero (T n : ℕ) (hdiv : primorial T ∣ n) (hn : T < n) : roughPrefix T n = 0 := by
  unfold roughPrefix
  apply sum_eq_zero
  intro b hb
  exfalso
  simp only [mem_filter, mem_Icc] at hb
  obtain ⟨⟨hb2, hbT⟩, hlt⟩ := hb
  have hq := Nat.minFac_prime (show b ≠ 1 by omega)
  have hqb : b.minFac ≤ b := Nat.minFac_le (by omega)
  have hqn : b.minFac ∣ n := dvd_trans ((hq.dvd_primorial_iff).2 (by omega)) hdiv
  have hqd : b.minFac ∣ n - b := Nat.dvd_sub hqn (Nat.minFac_dvd b)
  have := Nat.minFac_le_of_dvd hq.two_le hqd
  omega

/-- For `n ≡ -1 (mod primorial (T+1))` and `n ≥ T + 2`: for `2 ≤ b ≤ T`, `b` is rough iff `b + 1` is prime. -/
lemma rough_iff_succ_prime (T n b : ℕ) (hdiv : primorial (T + 1) ∣ n + 1) (hn : T + 2 ≤ n)
    (hb2 : 2 ≤ b) (hbT : b ≤ T) : b < (n - b).minFac ↔ (b + 1).Prime := by
  have hsub : (n + 1) - (n - b) = b + 1 := by omega
  constructor
  · intro hlt
    by_contra hnp
    have hq := Nat.minFac_prime (show b + 1 ≠ 1 by omega)
    have hqlt : (b + 1).minFac < b + 1 := (Nat.not_prime_iff_minFac_lt (by omega)).1 hnp
    have hqn : (b + 1).minFac ∣ n + 1 := dvd_trans ((hq.dvd_primorial_iff).2 (by omega)) hdiv
    have hqd : (b + 1).minFac ∣ n - b := by
      have h1 : (b + 1).minFac ∣ (n + 1) - (b + 1) := Nat.dvd_sub hqn (Nat.minFac_dvd _)
      rwa [show n + 1 - (b + 1) = n - b by omega] at h1
    have := Nat.minFac_le_of_dvd hq.two_le hqd
    omega
  · intro hp
    by_contra hge
    push_neg at hge
    have hr := Nat.minFac_prime (show n - b ≠ 1 by omega)
    have hrn : (n - b).minFac ∣ n + 1 := dvd_trans ((hr.dvd_primorial_iff).2 (by omega)) hdiv
    have hrb : (n - b).minFac ∣ b + 1 := by
      have h1 : (n - b).minFac ∣ (n + 1) - (n - b) := Nat.dvd_sub hrn (Nat.minFac_dvd _)
      rwa [hsub] at h1
    have := (Nat.prime_dvd_prime_iff_eq hr hp).1 hrb
    omega

/-- **Top extremal residue.** If `primorial (T+1) ∣ n + 1` and `n ≥ T + 2`, then
`F₁(T)(n) = Σ_{p ∈ [3, T+1] prime} 1/(p - 1)`, i.e. the sum over odd primes `p ≤ T+1`. -/
theorem roughPrefix_top (T n : ℕ) (hdiv : primorial (T + 1) ∣ n + 1) (hn : T + 2 ≤ n) :
    roughPrefix T n = ∑ p ∈ (Icc 3 (T + 1)).filter Nat.Prime, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
  unfold roughPrefix
  have hset : (Icc 2 T).filter (fun b => b < (n - b).minFac) = (Icc 2 T).filter (fun b => (b + 1).Prime) := by
    ext b
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, (rough_iff_succ_prime T n b hdiv hn h1 h2).1 h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, (rough_iff_succ_prime T n b hdiv hn h1 h2).2 h3⟩
  rw [hset]
  apply sum_bij (fun b _ => b + 1)
  · intro b hb
    simp only [mem_filter, mem_Icc] at hb ⊢
    exact ⟨⟨by omega, by omega⟩, hb.2⟩
  · intro b1 _ b2 _ h; omega
  · intro p hp
    simp only [mem_filter, mem_Icc] at hp
    refine ⟨p - 1, ?_, by omega⟩
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨by omega, by omega⟩, by rw [show p - 1 + 1 = p by omega]; exact hp.2⟩
  · intro b _
    rw [show b + 1 - 1 = b by omega]

/-- **Mean-to-witness (below).** If the average of `f` over a nonempty finite set is `≤ m`, some element has
`f ≤ m`. -/
theorem mean_to_witness_le (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → ℝ) (m : ℝ)
    (h : ∑ n ∈ s, f n ≤ m * s.card) : ∃ n ∈ s, f n ≤ m := by
  by_contra hcon
  push_neg at hcon
  have : m * s.card < ∑ n ∈ s, f n := by
    calc m * s.card = ∑ n ∈ s, m := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ < ∑ n ∈ s, f n := sum_lt_sum_of_nonempty hs (fun n hn => hcon n hn)
  linarith

/-- **Mean-to-witness (above).** If the average of `f` over a nonempty finite set is `≥ m`, some element has
`f ≥ m`. -/
theorem mean_to_witness_ge (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → ℝ) (m : ℝ)
    (h : m * s.card ≤ ∑ n ∈ s, f n) : ∃ n ∈ s, m ≤ f n := by
  by_contra hcon
  push_neg at hcon
  have : ∑ n ∈ s, f n < m * s.card := by
    calc ∑ n ∈ s, f n < ∑ n ∈ s, m := sum_lt_sum_of_nonempty hs (fun n hn => hcon n hn)
      _ = m * s.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- **On the class `n ≡ 0 (mod primorial T)`, every selected `b ≥ 2` with `b < n` and `n - b ≥ 2` has
`minFac(n - b) > T`.** A prime `q ≤ T`
divides `n`. If it also divided `n - b`, it would divide `gcd(n - b, n)`, which is `1` for a selected `b ≥ 2`
(coprime to the selected `0`). So the proper mass on this class involves only least primes `p > T`. -/
theorem selected_minFac_gt_of_primorial_dvd (T n b : ℕ) (hn : 2 ≤ n) (hdiv : primorial T ∣ n)
    (hb2 : 2 ≤ b) (hbn : b < n) (hsel : ∃ k, a n k = b) (h2 : 2 ≤ n - b) : T < (n - b).minFac := by
  by_contra hle
  push_neg at hle
  have hq := Nat.minFac_prime (show n - b ≠ 1 by omega)
  have hqn : (n - b).minFac ∣ n := dvd_trans ((hq.dvd_primorial_iff).2 hle) hdiv
  have hcop := terms_coprime_nat n b 0 hn hsel ⟨0, a_zero n⟩ (by omega) hbn
  have := Nat.dvd_gcd (Nat.minFac_dvd (n - b)) (by simpa using hqn : (n - b).minFac ∣ n - 0)
  rw [Nat.Coprime.gcd_eq_one hcop] at this
  exact hq.one_lt.ne' (Nat.dvd_one.mp this)

/-- For `X ≥ 0`: `(Σ_s X)² ≤ #{n ∈ s : X n > 0} · Σ_s X²`. -/
theorem cs_support (s : Finset ℕ) (X : ℕ → ℝ) (hX : ∀ n, 0 ≤ X n) :
    (∑ n ∈ s, X n) ^ 2 ≤ ((s.filter (fun n => 0 < X n)).card : ℝ) * ∑ n ∈ s, X n ^ 2 := by
  set F := s.filter (fun n => 0 < X n) with hF
  have h1 : ∑ n ∈ s, X n = ∑ n ∈ F, X n := by
    rw [hF, sum_filter]
    apply sum_congr rfl
    intro n _
    split_ifs with h
    · rfl
    · exact le_antisymm (not_lt.mp h) (hX n)
  have h2 : (∑ n ∈ F, (1 : ℝ) * X n) ^ 2 ≤ (∑ n ∈ F, (1 : ℝ) ^ 2) * ∑ n ∈ F, X n ^ 2 :=
    sum_mul_sq_le_sq_mul_sq F (fun _ => 1) X
  have h3 : ∑ n ∈ F, X n ^ 2 ≤ ∑ n ∈ s, X n ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h2
  rw [h1]
  calc (∑ n ∈ F, X n) ^ 2 ≤ (F.card : ℝ) * ∑ n ∈ F, X n ^ 2 := h2
    _ ≤ (F.card : ℝ) * ∑ n ∈ s, X n ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Witness count.** Let `C ⊆ s`, `X ≥ 0`, with class mean `Σ_C X ≥ |C|` (mean excess `≥ 1`) and global
`Σ_s X² ≤ K |s|`, `K > 0`. Then `#{n ∈ C : X n > 0} ≥ |C|² / (K |s|)`. If `|C| ≥ d |s|`, this is
`≥ (d²/K)|s|`: a positive proportion of witnesses. -/
theorem witness_count (s C : Finset ℕ) (hC : C ⊆ s) (X : ℕ → ℝ) (hX : ∀ n, 0 ≤ X n) (K : ℝ) (hK : 0 < K)
    (hs : 0 < s.card) (hmean : (C.card : ℝ) ≤ ∑ n ∈ C, X n) (hL2 : ∑ n ∈ s, X n ^ 2 ≤ K * s.card) :
    (C.card : ℝ) ^ 2 / (K * s.card) ≤ ((C.filter (fun n => 0 < X n)).card : ℝ) := by
  have hcs := cs_support C X hX
  have hsub : ∑ n ∈ C, X n ^ 2 ≤ ∑ n ∈ s, X n ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hC (fun _ _ _ => sq_nonneg _)
  have hpos : (0 : ℝ) < K * s.card := by positivity
  have hsq : (C.card : ℝ) ^ 2 ≤ (∑ n ∈ C, X n) ^ 2 := pow_le_pow_left₀ (by positivity) hmean 2
  rw [div_le_iff₀ hpos]
  calc (C.card : ℝ) ^ 2 ≤ ((C.filter (fun n => 0 < X n)).card : ℝ) * ∑ n ∈ C, X n ^ 2 := hsq.trans hcs
    _ ≤ ((C.filter (fun n => 0 < X n)).card : ℝ) * (K * s.card) :=
        mul_le_mul_of_nonneg_left (hsub.trans hL2) (by positivity)

end E460Charge

#print axioms E460Charge.roughPrefix_zero
#print axioms E460Charge.rough_iff_succ_prime
#print axioms E460Charge.roughPrefix_top
#print axioms E460Charge.selected_minFac_gt_of_primorial_dvd
#print axioms E460Charge.mean_to_witness_le
#print axioms E460Charge.mean_to_witness_ge
#print axioms E460Charge.cs_support
#print axioms E460Charge.witness_count

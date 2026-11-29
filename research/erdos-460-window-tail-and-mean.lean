import OMAStatements.S_erdos_460
import Mathlib

/-!
# Erdős 460: windowed tail and rough sandwich (checked), with the sourced mean `e^{-γ} log log N`

Problem `erdos-460` on Left to Solve. The statement `OMA.S_erdos_460` (`a`, `partialSum`, `main`) is
`statements/erdos-460.lean` in lefttosolve2/open-math-agents (stated by @YourFriendPollux, #1017),
imported unchanged as the checker builds it (`OMAStatements.S_erdos_460`). This file is a companion to
`research/erdos-460-density.lean`, `research/erdos-460-pointwise.lean`, `research/erdos-460-crt-composite.lean`
and `research/erdos-460-block-progression.lean` (same branch, all unchanged). It is self-contained and
re-proves the pieces it needs in its own namespace.

## Part I — checked in Lean (this file)

Write `S(n) = partialSum n`, `M_X = Σ_{selected b ∈ [2, X]} 1/b`, and
`F_θ(n, X) = roughMass n X θ = Σ_{2 ≤ b ≤ X, b^θ < minFac (n - b)} 1/b`.

* `E460Charge.exact_split`, `tail_comparison`: `S(n) = 1 + M_X + Σ_{selected b ∈ (X, n)} 1/b`, and
  `1 + M_X ≤ S(n)`.
* `E460Charge.small_owner_card`: selected offsets whose complement has a prime factor `≤ s` are at most
  `π(s)` in number (`b ↦ minFac (n - b)` is injective, because selected complements are pairwise coprime).
* `E460Charge.window_split`: in each window `[H, 2H)`, the selected offsets are at most
  `π(√H) + roughCount n H`. Here `roughCount n H` counts `b ∈ [H, 2H)`, `b < n`, such that no prime `≤ √H`
  divides `n - b` (one residue class removed per prime).
* `E460Charge.windowed_tail`: let `n ≥ 2`, `1 ≤ X < n`, `n ≤ (X + 1) 2^I` and `H_i = (X + 1) 2^i`. Then
  `S(n) ≤ 1 + M_X + Σ_{i < I} (π(√H_i) + roughCount n H_i) / H_i`.
* `E460Charge.selected_of_rough`: `b < minFac (n - b)` forces `b` to be selected; eligibility is automatic.
  This is the rough criterion of Przemysław Chojecki (ulam.ai erdos-460-v2, Prop. 7), via the blocker gap.
* `E460Charge.mass_le_rough`: for `0 < θ < 1`, a selected `b` with `p = minFac (n - b) ≤ b^θ` charges the prime `p`
  once, with weight `1/b ≤ p^{-1/θ}`. So `M_X ≤ 1 + F_θ(n, X) + Σ'_m (m^{1/θ})⁻¹ = 1 + F_θ + ζ(1/θ)`.
* `E460Charge.rough_sandwich`: for `0 < θ < 1`, `n ≥ 2`, `1 ≤ X < n`, `n ≤ (X + 1) 2^I`,
  `1 + F_1(n, X) ≤ S(n) ≤ 2 + F_θ(n, X) + ζ(1/θ) + Σ_{i<I} (π(√H_i) + roughCount n H_i) / H_i`.

## Part II — sourced analytic inputs (cited, not formalized here)

* [T32] T. Tao, *254A, Notes 4: Some sieve theory* (21 Jan 2015), Theorem 32 (Sieving an interval), with `k = 1`.
  It gives `roughCount n H ≤ 3 H / log H` for `H ≥ H₀`, uniformly in `n`. Summing over the windows,
  the window sum above `X` is at most `C₀ + (3/log 2) log(log 2n / log(X + 1))`.
* [FL] Same notes, Corollary 19 (Fundamental lemma, applied directly), with `κ = 1`, `g(p) = 1/p`, level `N^{1/2}`.
* [M3] T. Tao, *254A, Notes 1: Elementary multiplicative number theory* (23 Nov 2014), Theorem 26 (Third Mertens'
  theorem): `Π_{p ≤ x} (1 - 1/p) = (e^{-γ} + O(1/log x)) / log x`. Theorems 13 and 15 (Mertens 1 and 2) give
  the dimension hypothesis of [FL].

## Part III — the mean (rigorous given Part II, not checked in Lean)

Fix `a, θ ∈ (0, 1)`, let `N → ∞`, `D = exp((log N)^a)` and apply `rough_sandwich` with `X = D` to each
`D < n ≤ N`.
* **Per-offset counts.** For `2 ≤ b ≤ D` and `z ∈ {b, b^θ}`, [FL] gives
  `#{n ∈ (D, N] : minFac (n - b) > z} = (1 + o(1)) N V(z) + O(N^{1/2})`, uniformly in `b`, since
  `s ≥ (log N)^{1-a}/2 → ∞`. Here `V(z) = Π_{p ≤ z}(1 - 1/p)`.
* **Means.** By [M3], the mean of `F_1(n, D)` is `(e^{-γ} + o(1)) a log log N`, and the mean of `F_θ(n, D)` is
  `(e^{-γ}/θ + o(1)) a log log N + O_θ(1)`. By [T32], the window sum above `D` is at most
  `(3/log 2)(1 - a) log log N + O(1)`.
* **Limits.** So `a e^{-γ} ≤ liminf (1/N) Σ_{n ≤ N} S(n) / log log N ≤ limsup ≤ a e^{-γ}/θ + (3/log 2)(1 - a)`.
  Letting `θ ↑ 1` and then `a ↑ 1`:
  `(1/N) Σ_{n ≤ N} partialSum n ∼ e^{-γ} log log N`.

## Scope

This is a statement about the average of `partialSum n` over `n ≤ N`, conditional on the cited Part II.
Nothing is claimed for all `n`, for any individual `n`, or about the density of `n` with large `partialSum`.
The pointwise statement `main` remains open.

Checked with formal-conjectures 9097e2f9, Mathlib 0df444a360ea, Lean v4.33.1. All audited theorems use only
`propext`, `Classical.choice` and `Quot.sound`; `blocker_gap` uses the subset `[propext, Quot.sound]`.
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

open scoped Classical in
/-- **Exact value-set tail split.** For `n ≥ 2` and `1 ≤ X < n`:
`partialSum n = 1 + Σ_{selected b ∈ [2, X]} 1/b + Σ_{selected b ∈ (X, n)} 1/b` (sums over selected VALUES). -/
theorem exact_split (n X : ℕ) (hn2 : 2 ≤ n) (hX1 : 1 ≤ X) (hXn : X < n) :
    partialSum n = 1 + ∑ b ∈ (Icc 2 X).filter (fun b => ∃ k, a n k = b), (1 : ℝ) / b +
      ∑ b ∈ (Ioo X n).filter (fun b => ∃ k, a n k = b), (1 : ℝ) / b := by
  have hmono := a_strictMono n hn2
  set I := (range n).filter (fun i => 0 < a n i ∧ a n i < n)
  have hinj : Set.InjOn (a n) I := fun x _ y _ h => hmono.injective h
  have hps : partialSum n = ∑ b ∈ I.image (a n), (1 : ℝ) / b := by
    unfold partialSum; rw [← sum_filter, sum_image hinj]
  -- the value set is exactly the selected values in `(0, n)`
  have hV : I.image (a n) = (Ioo 0 n).filter (fun b => ∃ k, a n k = b) := by
    ext b; simp only [I, mem_image, mem_filter, mem_range, mem_Ioo]; constructor
    · rintro ⟨i, ⟨-, h1, h2⟩, rfl⟩; exact ⟨⟨h1, h2⟩, i, rfl⟩
    · rintro ⟨⟨h1, h2⟩, k, rfl⟩
      exact ⟨k, ⟨lt_of_le_of_lt (hmono.id_le k) h2, h1, h2⟩, rfl⟩
  have hpart : (Ioo 0 n).filter (fun b => ∃ k, a n k = b) =
      ({1} ∪ (Icc 2 X).filter (fun b => ∃ k, a n k = b)) ∪ (Ioo X n).filter (fun b => ∃ k, a n k = b) := by
    ext b; simp only [mem_filter, mem_Ioo, mem_union, mem_singleton, mem_Icc]; constructor
    · rintro ⟨⟨h1, h2⟩, hk⟩
      by_cases hb1 : b = 1
      · exact Or.inl (Or.inl hb1)
      · by_cases hbX : b ≤ X
        · exact Or.inl (Or.inr ⟨⟨by omega, hbX⟩, hk⟩)
        · exact Or.inr ⟨⟨by omega, h2⟩, hk⟩
    · rintro ((rfl | ⟨⟨h1, h2⟩, hk⟩) | ⟨⟨h1, h2⟩, hk⟩)
      · exact ⟨⟨by omega, by omega⟩, 1, a_one n⟩
      · exact ⟨⟨by omega, by omega⟩, hk⟩
      · exact ⟨⟨by omega, h2⟩, hk⟩
  rw [hps, hV, hpart, sum_union, sum_union]
  · simp
  · rw [disjoint_left]; intro b hb hb'
    simp only [mem_singleton, mem_filter, mem_Icc] at hb hb'; omega
  · rw [disjoint_left]; intro b hb hb'
    simp only [mem_union, mem_singleton, mem_filter, mem_Icc, mem_Ioo] at hb hb'; omega

/-- One greedy step under the weakest hypothesis: `n - t` coprime to `n - b` for the earlier terms `b < t`. -/
lemma gstep (n t : ℕ)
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
theorem greedy_mem' (n t : ℕ) (ht1 : 1 ≤ t)
    (hc : ∀ i, a n i < t → Int.gcd ((n : ℤ) - (t : ℤ)) ((n : ℤ) - ((a n i : ℕ) : ℤ)) = 1) :
    ∃ k, k ≤ t ∧ a n k = t := by
  have hex : ∃ k, t ≤ a n k := by
    by_contra hno
    push Not at hno
    have hmono : ∀ k, k ≤ a n k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih => have := (gstep n t hc k (fun i _ => hno i)).1; omega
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
  have hs := (gstep n t hc j (fun i hi => hmin i (by omega))).2
  rw [← hj] at hs
  have hidx : ∀ i, i ≤ K → i ≤ a n i := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have := (gstep n t hc i (fun j hj => hmin j (by omega))).1
      have := ih (by omega)
      omega
  exact ⟨K, by have := hidx K le_rfl; omega, le_antisymm hs hK⟩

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

/-- A non-selected `b ≥ 1` has an earlier selected blocker sharing a factor with `n - b`. -/
lemma blocker_of_not_term (n b : ℕ) (hb1 : 1 ≤ b) (hnt : ¬ ∃ k, a n k = b) :
    ∃ i, a n i < b ∧ Int.gcd ((n : ℤ) - (b : ℤ)) ((n : ℤ) - ((a n i : ℕ) : ℤ)) ≠ 1 := by
  by_contra h
  push Not at h
  obtain ⟨k, -, hk⟩ := greedy_mem' n b hb1 h
  exact hnt ⟨k, hk⟩

/-- **Charging step.** A non-selected `2 ≤ b < n` with `n - b` coprime to `n` and `n - 1` has an earlier selected
owner `2 ≤ c < b` and a prime `p` dividing both `n - b` and `n - c`. -/
lemma charge_exists (n b : ℕ) (hb2 : 2 ≤ b) (hbn : b < n) (h0 : Nat.Coprime (n - b) n)
    (h1 : Nat.Coprime (n - b) (n - 1)) (ht : ¬ ∃ k, a n k = b) :
    ∃ c p, (∃ k, a n k = c) ∧ 2 ≤ c ∧ c < b ∧ p.Prime ∧ p ∣ n - b ∧ p ∣ n - c := by
  obtain ⟨i, hi, hg⟩ := blocker_of_not_term n b (by omega) ht
  have e1 : (n : ℤ) - (b : ℤ) = ((n - b : ℕ) : ℤ) := by push_cast [hbn.le]; ring
  have e2 : (n : ℤ) - ((a n i : ℕ) : ℤ) = ((n - a n i : ℕ) : ℤ) := by
    push_cast [(by omega : a n i ≤ n)]; ring
  rw [e1, e2, Int.gcd_natCast_natCast] at hg
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
  have hp1 : p ∣ n - b := hpd.trans (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ n - a n i := hpd.trans (Nat.gcd_dvd_right _ _)
  have kill : ∀ m : ℕ, Nat.Coprime (n - b) m → p ∣ m → False := fun m hc hm => by
    have := Nat.dvd_gcd hp1 hm
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hc0 : a n i ≠ 0 := fun h => kill n h0 (by rw [h, Nat.sub_zero] at hp2; exact hp2)
  have hc1 : a n i ≠ 1 := fun h => kill (n - 1) h1 (by rw [h] at hp2; exact hp2)
  exact ⟨a n i, p, ⟨i, rfl⟩, by omega, hi, hp, hp1, hp2⟩

/-- **Blocker gap.** If a prime `r` divides both `n - b` and `n - c` with `c < b < n`, then `r ∣ b - c`, so
`r ≤ b - c`. -/
lemma blocker_gap (n b c r : ℕ) (hcb : c < b) (hbn : b < n) (h1 : r ∣ n - b) (h2 : r ∣ n - c) :
    r ∣ b - c ∧ r ≤ b - c := by
  have h : r ∣ (n - c) - (n - b) := Nat.dvd_sub h2 h1
  rw [show n - c - (n - b) = b - c by omega] at h
  exact ⟨h, Nat.le_of_dvd (by omega) h⟩

/-- **Non-selected eligible offsets have small least prime factor.** If `2 ≤ b < n`, `n - b` is coprime to `n`
and `n - 1`, and `b` is not selected, then `minFac (n - b) ≤ b - 2` (the blocker `c ≥ 2` shares a prime
`r ≤ b - c`). -/
lemma minFac_le_of_not_selected (n b : ℕ) (hb2 : 2 ≤ b) (hbn : b < n) (h0 : Nat.Coprime (n - b) n)
    (h1 : Nat.Coprime (n - b) (n - 1)) (ht : ¬ ∃ k, a n k = b) : (n - b).minFac ≤ b - 2 := by
  obtain ⟨c, p, -, hc2, hcb, hp, hp1, hp2⟩ := charge_exists n b hb2 hbn h0 h1 ht
  have hg := (blocker_gap n b c p hcb hbn hp1 hp2).2
  have := Nat.minFac_le_of_dvd hp.two_le hp1
  omega

/-- **Self-charge corollary.** An eligible `2 ≤ b < n` with `minFac (n - b) > b - 2` is selected. In particular any
test family made automatically pairwise coprime by a scale condition `minFac (n - b) > s(b) ≥ b` consists of selected
values only (it is self-charged and adds nothing beyond `Σ 1/b ≤ partialSum n`). -/
theorem selected_of_large_minFac (n b : ℕ) (hb2 : 2 ≤ b) (hbn : b < n) (h0 : Nat.Coprime (n - b) n)
    (h1 : Nat.Coprime (n - b) (n - 1)) (hmf : b - 2 < (n - b).minFac) : ∃ k, a n k = b := by
  by_contra ht
  have := minFac_le_of_not_selected n b hb2 hbn h0 h1 ht
  omega

open scoped Classical in
/-- **Composite complements are few.** Selected `b < n` with `n - b ≥ 2` composite have pairwise coprime
differences, so `b ↦ minFac (n - b)` injects them into the primes `≤ √n`. -/
theorem composite_complements_card (n : ℕ) (hn : 2 ≤ n) (S : Finset ℕ)
    (hS : ∀ b ∈ S, b < n ∧ (∃ k, a n k = b) ∧ 2 ≤ n - b ∧ ¬ (n - b).Prime) :
    S.card ≤ ((range (Nat.sqrt n + 1)).filter Nat.Prime).card := by
  apply card_le_card_of_injOn (fun b => (n - b).minFac)
  · intro b hb
    obtain ⟨hbn, -, h2, hnp⟩ := hS b hb
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n - b) hnp
    have : (n - b).minFac ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]; nlinarith [hsq, Nat.sub_le n b]
    simp only [coe_filter, mem_range, Set.mem_setOf_eq]
    exact ⟨by omega, Nat.minFac_prime (by omega)⟩
  · intro x hx y hy hxy
    obtain ⟨hxn, hxs, hx2, -⟩ := hS x hx
    obtain ⟨hyn, hys, hy2, -⟩ := hS y hy
    simp only at hxy
    by_contra hne
    have key : ∀ u v : ℕ, u < v → v < n → (∃ k, a n k = u) → (∃ k, a n k = v) → 2 ≤ n - v →
        (n - u).minFac = (n - v).minFac → False := by
      intro u v huv hvn hus hvs hv2 heq
      have hcop := terms_coprime_nat n v u hn hvs hus huv hvn
      have hp := Nat.minFac_prime (show n - v ≠ 1 by omega)
      have := Nat.dvd_gcd (Nat.minFac_dvd (n - v)) (heq ▸ Nat.minFac_dvd (n - u))
      rw [Nat.Coprime.gcd_eq_one hcop] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    rcases lt_or_gt_of_ne hne with h | h
    · exact key x y h hyn hxs hys hy2 hxy
    · exact key y x h hxn hys hxs hx2 hxy.symm

open scoped Classical in
/-- **Exact finite tail comparison.** For `n ≥ 2` and `1 ≤ X < n`:
`1 + Σ_{selected b ∈ [2, X]} 1/b ≤ partialSum n ≤ 1 + Σ_{selected b ∈ [2, X]} 1/b + (π(√n) + 1)/(X + 1)
  + Σ_{X < b < n, n - b prime} 1/b`.
So divergence of `partialSum n` is equivalent to divergence of the selected mass below `X` as soon as the
prime-complement tail `Σ_{X<b<n, n-b prime} 1/b` and `π(√n)/X` stay bounded. -/
theorem tail_comparison (n X : ℕ) (hn : 2 ≤ n) (hX1 : 1 ≤ X) (hXn : X < n) :
    1 + ∑ b ∈ (Icc 2 X).filter (fun b => ∃ k, a n k = b), (1 : ℝ) / b ≤ partialSum n ∧
    partialSum n ≤ 1 + ∑ b ∈ (Icc 2 X).filter (fun b => ∃ k, a n k = b), (1 : ℝ) / b +
      (((range (Nat.sqrt n + 1)).filter Nat.Prime).card + 1 : ℝ) / (X + 1) +
      ∑ b ∈ (Ioo X n).filter (fun b => (n - b).Prime), (1 : ℝ) / b := by
  have hsplit := exact_split n X hn hX1 hXn
  set T := (Ioo X n).filter (fun b => ∃ k, a n k = b) with hT
  have hT0 : 0 ≤ ∑ b ∈ T, (1 : ℝ) / b := sum_nonneg (fun _ _ => by positivity)
  refine ⟨by linarith, ?_⟩
  -- split `T` into prime / composite / unit complements
  set P := T.filter (fun b => (n - b).Prime) with hP
  set Cm := (T.filter (fun b => ¬ (n - b).Prime)).filter (fun b => 2 ≤ n - b) with hCm
  set O := (T.filter (fun b => ¬ (n - b).Prime)).filter (fun b => ¬ 2 ≤ n - b) with hO
  have e1 := sum_filter_add_sum_filter_not T (fun b => (n - b).Prime) (fun b => (1 : ℝ) / b)
  have e2 := sum_filter_add_sum_filter_not (T.filter (fun b => ¬ (n - b).Prime)) (fun b => 2 ≤ n - b)
    (fun b => (1 : ℝ) / b)
  have hXpos : (0 : ℝ) < X + 1 := by positivity
  have hle_each : ∀ b ∈ T, (1 : ℝ) / b ≤ 1 / (X + 1) := by
    intro b hb
    have hb := (mem_Ioo.mp (mem_filter.mp hb).1).1
    apply one_div_le_one_div_of_le hXpos
    exact_mod_cast hb
  -- prime part
  have hPle : ∑ b ∈ P, (1 : ℝ) / b ≤ ∑ b ∈ (Ioo X n).filter (fun b => (n - b).Prime), (1 : ℝ) / b := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro b hb
      simp only [hP, hT, mem_filter] at hb ⊢
      exact ⟨hb.1.1, hb.2⟩
    · intro _ _ _; positivity
  -- composite part
  have hCmcard : Cm.card ≤ ((range (Nat.sqrt n + 1)).filter Nat.Prime).card := by
    apply composite_complements_card n hn Cm
    intro b hb
    simp only [hCm, hT, mem_filter, mem_Ioo] at hb
    exact ⟨hb.1.1.1.2, hb.1.1.2, hb.2, hb.1.2⟩
  have hCmle : ∑ b ∈ Cm, (1 : ℝ) / b ≤ (((range (Nat.sqrt n + 1)).filter Nat.Prime).card : ℝ) / (X + 1) := by
    calc ∑ b ∈ Cm, (1 : ℝ) / b ≤ ∑ b ∈ Cm, (1 : ℝ) / (X + 1) := by
          refine sum_le_sum (fun b hb => hle_each b ?_)
          simp only [hCm, mem_filter] at hb; exact hb.1.1
      _ = (Cm.card : ℝ) / (X + 1) := by rw [sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hCmcard) hXpos.le
  -- unit part: at most `b = n - 1`
  have hOle : ∑ b ∈ O, (1 : ℝ) / b ≤ 1 / (X + 1) := by
    have hOsub : O ⊆ {n - 1} := by
      intro b hb
      simp only [hO, hT, mem_filter, mem_Ioo] at hb
      rw [mem_singleton]; omega
    have hOcard : O.card ≤ 1 := le_trans (card_le_card hOsub) (by simp)
    calc ∑ b ∈ O, (1 : ℝ) / b ≤ ∑ b ∈ O, (1 : ℝ) / (X + 1) := by
          refine sum_le_sum (fun b hb => hle_each b ?_)
          simp only [hO, mem_filter] at hb; exact hb.1.1
      _ = (O.card : ℝ) * (1 / (X + 1)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 1 * (1 / (X + 1)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hOcard
      _ = 1 / (X + 1) := one_mul _
  have hfrac : (((range (Nat.sqrt n + 1)).filter Nat.Prime).card : ℝ) / (X + 1) + 1 / (X + 1) =
      ((((range (Nat.sqrt n + 1)).filter Nat.Prime).card : ℝ) + 1) / (X + 1) := by ring
  have hTle : ∑ b ∈ T, (1 : ℝ) / b ≤ ((((range (Nat.sqrt n + 1)).filter Nat.Prime).card : ℝ) + 1) / (X + 1) +
      ∑ b ∈ (Ioo X n).filter (fun b => (n - b).Prime), (1 : ℝ) / b := by
    linarith
  linarith

open scoped Classical in
/-- `roughCount n H`: offsets `b ∈ [H, 2H)` with `b < n` and no prime `p ≤ √H` dividing `n - b`. -/
noncomputable def roughCount (n H : ℕ) : ℕ :=
  ((Ico H (2 * H)).filter (fun b => b < n ∧ ∀ p : ℕ, p.Prime → p ≤ Nat.sqrt H → ¬ p ∣ n - b)).card

/-- **Small-prime owners.** Selected offsets `b < n` whose complement has a prime factor `≤ s` are at
most `π(s)` in number: `b ↦ minFac (n - b)` is injective into the primes `≤ s`. -/
theorem small_owner_card (n s : ℕ) (hn : 2 ≤ n) (S : Finset ℕ)
    (hS : ∀ b ∈ S, b < n ∧ (∃ k, a n k = b) ∧ ∃ p, p.Prime ∧ p ≤ s ∧ p ∣ n - b) :
    S.card ≤ ((range (s + 1)).filter Nat.Prime).card := by
  have h2 : ∀ b ∈ S, 2 ≤ n - b := by
    intro b hb
    obtain ⟨hbn, -, p, hp, -, hpd⟩ := hS b hb
    have := Nat.le_of_dvd (by omega) hpd
    have := hp.two_le
    omega
  apply card_le_card_of_injOn (fun b => (n - b).minFac)
  · intro b hb
    obtain ⟨hbn, -, p, hp, hps, hpd⟩ := hS b hb
    have := Nat.minFac_le_of_dvd hp.two_le hpd
    have hb2 := h2 b hb
    simp only [coe_filter, mem_range, Set.mem_setOf_eq]
    exact ⟨by omega, Nat.minFac_prime (by omega)⟩
  · intro x hx y hy hxy
    obtain ⟨hxn, hxs, -⟩ := hS x hx
    obtain ⟨hyn, hys, -⟩ := hS y hy
    have hx2 := h2 x hx
    have hy2 := h2 y hy
    simp only at hxy
    by_contra hne
    have key : ∀ u v : ℕ, u < v → v < n → (∃ k, a n k = u) → (∃ k, a n k = v) → 2 ≤ n - v →
        (n - u).minFac = (n - v).minFac → False := by
      intro u v huv hvn hus hvs hv2 heq
      have hcop := terms_coprime_nat n v u hn hvs hus huv hvn
      have hp := Nat.minFac_prime (show n - v ≠ 1 by omega)
      have := Nat.dvd_gcd (Nat.minFac_dvd (n - v)) (heq ▸ Nat.minFac_dvd (n - u))
      rw [Nat.Coprime.gcd_eq_one hcop] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    rcases lt_or_gt_of_ne hne with h | h
    · exact key x y h hyn hxs hys hy2 hxy
    · exact key y x h hxn hys hxs hx2 hxy.symm

open scoped Classical in
/-- **Window split.** The selected offsets in `[H, 2H)` below `n` number at most
`π(√H) + roughCount n H`. -/
theorem window_split (n H : ℕ) (hn : 2 ≤ n) :
    ((Ico H (2 * H)).filter (fun b => b < n ∧ ∃ k, a n k = b)).card ≤
      ((range (Nat.sqrt H + 1)).filter Nat.Prime).card + roughCount n H := by
  set W := (Ico H (2 * H)).filter (fun b => b < n ∧ ∃ k, a n k = b) with hW
  have e := card_filter_add_card_filter_not
    (s := W) (p := fun b => ∃ p, p.Prime ∧ p ≤ Nat.sqrt H ∧ p ∣ n - b)
  have h1 : (W.filter (fun b => ∃ p, p.Prime ∧ p ≤ Nat.sqrt H ∧ p ∣ n - b)).card ≤
      ((range (Nat.sqrt H + 1)).filter Nat.Prime).card := by
    apply small_owner_card n _ hn
    intro b hb
    simp only [hW, mem_filter] at hb
    exact ⟨hb.1.2.1, hb.1.2.2, hb.2⟩
  have h2 : (W.filter (fun b => ¬ ∃ p, p.Prime ∧ p ≤ Nat.sqrt H ∧ p ∣ n - b)).card ≤ roughCount n H := by
    unfold roughCount
    apply card_le_card
    intro b hb
    simp only [hW, mem_filter] at hb ⊢
    exact ⟨hb.1.1, hb.1.2.1, fun p hp hps hd => hb.2 ⟨p, hp, hps, hd⟩⟩
  omega

open scoped Classical in
/-- **Windowed tail comparison.** Let `n ≥ 2`, `1 ≤ X < n` and `n ≤ (X + 1) 2^I`, and write
`H_i = (X + 1) 2^i`. Then
`partialSum n ≤ 1 + Σ_{selected b ∈ [2, X]} 1/b + Σ_{i < I} (π(√H_i) + roughCount n H_i) / H_i`.
The matching lower bound `1 + Σ_{selected b ≤ X} 1/b ≤ partialSum n` is in `tail_comparison`. -/
theorem windowed_tail (n X I : ℕ) (hn : 2 ≤ n) (hX1 : 1 ≤ X) (hXn : X < n)
    (hI : n ≤ (X + 1) * 2 ^ I) :
    partialSum n ≤ 1 + ∑ b ∈ (Icc 2 X).filter (fun b => ∃ k, a n k = b), (1 : ℝ) / b +
      ∑ i ∈ range I, ((((range (Nat.sqrt ((X + 1) * 2 ^ i) + 1)).filter Nat.Prime).card +
        roughCount n ((X + 1) * 2 ^ i) : ℕ) : ℝ) / (((X + 1) * 2 ^ i : ℕ) : ℝ) := by
  rw [exact_split n X hn hX1 hXn]
  suffices hT : ∑ b ∈ (Ioo X n).filter (fun b => ∃ k, a n k = b), (1 : ℝ) / b ≤
      ∑ i ∈ range I, ((((range (Nat.sqrt ((X + 1) * 2 ^ i) + 1)).filter Nat.Prime).card +
        roughCount n ((X + 1) * 2 ^ i) : ℕ) : ℝ) / (((X + 1) * 2 ^ i : ℕ) : ℝ) by linarith
  set T := (Ioo X n).filter (fun b => ∃ k, a n k = b) with hTdef
  have hA : 0 < X + 1 := by omega
  have hdne : ∀ b ∈ T, b / (X + 1) ≠ 0 := by
    intro b hb
    simp only [hTdef, mem_filter, mem_Ioo] at hb
    have : 1 ≤ b / (X + 1) := (Nat.one_le_div_iff hA).2 (by omega)
    omega
  have hmaps : ∀ b ∈ T, (fun b => Nat.log 2 (b / (X + 1))) b ∈ range I := by
    intro b hb
    have hd := hdne b hb
    simp only [hTdef, mem_filter, mem_Ioo] at hb
    rw [mem_range]
    apply Nat.log_lt_of_lt_pow hd
    rw [Nat.div_lt_iff_lt_mul hA]
    calc b < n := hb.1.2
      _ ≤ (X + 1) * 2 ^ I := hI
      _ = 2 ^ I * (X + 1) := mul_comm _ _
  rw [← sum_fiberwise_of_maps_to hmaps (fun b => (1 : ℝ) / b)]
  apply sum_le_sum
  intro i _
  set H := (X + 1) * 2 ^ i with hH
  have hHpos : 0 < H := by positivity
  set F := T.filter (fun b => Nat.log 2 (b / (X + 1)) = i) with hF
  have hsub : F ⊆ (Ico H (2 * H)).filter (fun b => b < n ∧ ∃ k, a n k = b) := by
    intro b hb
    have hd := hdne b (mem_filter.mp hb).1
    simp only [hF, hTdef, mem_filter, mem_Ioo] at hb
    obtain ⟨⟨⟨_, hbn⟩, hsel⟩, hgi⟩ := hb
    have h1 : 2 ^ i ≤ b / (X + 1) := by rw [← hgi]; exact Nat.pow_log_le_self 2 hd
    have h2 : b / (X + 1) < 2 ^ (i + 1) := by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (b / (X + 1))
      rw [hgi] at this; exact this
    have h3 : (X + 1) * (b / (X + 1)) ≤ b := Nat.mul_div_le b (X + 1)
    have h4 : b < 2 ^ (i + 1) * (X + 1) := (Nat.div_lt_iff_lt_mul hA).1 h2
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨?_, ?_⟩, hbn, hsel⟩
    · calc H = (X + 1) * 2 ^ i := hH
        _ ≤ (X + 1) * (b / (X + 1)) := Nat.mul_le_mul_left _ h1
        _ ≤ b := h3
    · calc b < 2 ^ (i + 1) * (X + 1) := h4
        _ = 2 * H := by rw [hH, pow_succ]; ring
  have hcard := (card_le_card hsub).trans (window_split n H hn)
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hHpos
  calc ∑ b ∈ F, (1 : ℝ) / b ≤ ∑ b ∈ F, (1 : ℝ) / (H : ℝ) := by
        apply sum_le_sum
        intro b hb
        have hHb : H ≤ b := by
          have := hsub hb
          simp only [mem_filter, mem_Ico] at this
          exact this.1.1
        apply one_div_le_one_div_of_le hHR
        exact_mod_cast hHb
    _ = (F.card : ℝ) / (H : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hHR.le
        exact_mod_cast hcard

/-- Sum of `1/b` over offsets `b > c` is at most the count over `c + 1`. -/
lemma sum_inv_le_card_div (S : Finset ℕ) (c : ℕ) (h : ∀ b ∈ S, c < b) :
    ∑ b ∈ S, (1 : ℝ) / b ≤ (S.card : ℝ) / (c + 1) := by
  have hc : (0 : ℝ) < c + 1 := by positivity
  calc ∑ b ∈ S, (1 : ℝ) / b ≤ ∑ b ∈ S, (1 : ℝ) / (c + 1) := by
        apply sum_le_sum
        intro b hb
        apply one_div_le_one_div_of_le hc
        have := h b hb
        exact_mod_cast this
    _ = (S.card : ℝ) / (c + 1) := by rw [sum_const, nsmul_eq_mul, mul_one_div]

open scoped Classical in
/-- `roughMass n X θ = Σ_{2 ≤ b ≤ X, b^θ < minFac (n - b)} 1/b`. -/
noncomputable def roughMass (n X : ℕ) (θ : ℝ) : ℝ :=
  ∑ b ∈ (Icc 2 X).filter (fun b : ℕ => (b : ℝ) ^ θ < ((n - b).minFac : ℝ)), (1 : ℝ) / b

/-- **Rough offsets are selected.** If `2 ≤ b < n` and `b < minFac (n - b)`, then `b` is selected; eligibility is
automatic, since a common prime of `n - b` with `n` or `n - 1` divides `b` or `b - 1`. -/
theorem selected_of_rough (n b : ℕ) (hb2 : 2 ≤ b) (hbn : b < n) (hlt : b < (n - b).minFac) :
    ∃ k, a n k = b := by
  have h0 : Nat.Coprime (n - b) n := Nat.coprime_of_dvd (fun p hp h1 h2 => by
    have h3 : p ∣ (n - b) + b := by rwa [Nat.sub_add_cancel hbn.le]
    have hpb : p ∣ b := (Nat.dvd_add_right h1).mp h3
    have := Nat.le_of_dvd (by omega) hpb
    have := Nat.minFac_le_of_dvd hp.two_le h1
    omega)
  have h1 : Nat.Coprime (n - b) (n - 1) := Nat.coprime_of_dvd (fun p hp h1 h2 => by
    have h3 : p ∣ (n - b) + (b - 1) := by rwa [show n - b + (b - 1) = n - 1 by omega]
    have hpb : p ∣ b - 1 := (Nat.dvd_add_right h1).mp h3
    have := Nat.le_of_dvd (by omega) hpb
    have := Nat.minFac_le_of_dvd hp.two_le h1
    omega)
  exact selected_of_large_minFac n b hb2 hbn h0 h1 (by omega)

open scoped Classical in
/-- **Lower sandwich.** For `n ≥ 2` and `1 ≤ X < n`: `1 + F₁(X) ≤ partialSum n`. -/
theorem rough_lower (n X : ℕ) (hn : 2 ≤ n) (hX1 : 1 ≤ X) (hXn : X < n) :
    1 + roughMass n X 1 ≤ partialSum n := by
  have hlow := (tail_comparison n X hn hX1 hXn).1
  have hsub : roughMass n X 1 ≤ ∑ b ∈ (Icc 2 X).filter (fun b => ∃ k, a n k = b), (1 : ℝ) / b := by
    unfold roughMass
    apply sum_le_sum_of_subset_of_nonneg
    · intro b hb
      simp only [mem_filter, mem_Icc, Real.rpow_one] at hb ⊢
      obtain ⟨⟨hb2, hbX⟩, hlt⟩ := hb
      have hlt' : b < (n - b).minFac := by exact_mod_cast hlt
      exact ⟨⟨hb2, hbX⟩, selected_of_rough n b hb2 (by omega) hlt'⟩
    · intro _ _ _; positivity
  linarith

open scoped Classical in
/-- **Charging the non-rough selected offsets.** For `0 < θ < 1`, `X < n`:
`Σ_{selected b ∈ [2, X]} 1/b ≤ 1 + F_θ(X) + Σ_m (m^{1/θ})⁻¹`. -/
theorem mass_le_rough (n X : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hn : 2 ≤ n) (hXn : X < n) :
    ∑ b ∈ (Icc 2 X).filter (fun b => ∃ k, a n k = b), (1 : ℝ) / b ≤
      1 + roughMass n X θ + ∑' m : ℕ, ((m : ℝ) ^ θ⁻¹)⁻¹ := by
  classical
  set M := (Icc 2 X).filter (fun b => ∃ k, a n k = b) with hM
  have e1 := sum_filter_add_sum_filter_not M (fun b : ℕ => (b : ℝ) ^ θ < ((n - b).minFac : ℝ))
    (fun b => (1 : ℝ) / b)
  set C := M.filter (fun b : ℕ => ¬ (b : ℝ) ^ θ < ((n - b).minFac : ℝ)) with hC
  have e2 := sum_filter_add_sum_filter_not C (fun b => 2 ≤ n - b) (fun b => (1 : ℝ) / b)
  -- rough part
  have h1 : ∑ b ∈ M.filter (fun b : ℕ => (b : ℝ) ^ θ < ((n - b).minFac : ℝ)), (1 : ℝ) / b ≤
      roughMass n X θ := by
    unfold roughMass
    apply sum_le_sum_of_subset_of_nonneg
    · intro b hb
      simp only [hM, mem_filter] at hb ⊢
      exact ⟨hb.1.1, hb.2⟩
    · intro _ _ _; positivity
  -- charged part
  set f : ℕ → ℝ := fun m => ((m : ℝ) ^ θ⁻¹)⁻¹ with hf
  have hsum : Summable f := Real.summable_nat_rpow_inv.mpr ((one_lt_inv₀ hθ0).mpr hθ1)
  set C2 := C.filter (fun b => 2 ≤ n - b) with hC2
  have hmemC2 : ∀ b ∈ C2, (2 ≤ b ∧ b ≤ X) ∧ (∃ k, a n k = b) ∧
      ¬ (b : ℝ) ^ θ < ((n - b).minFac : ℝ) ∧ 2 ≤ n - b := by
    intro b hb
    simp only [hC2, hC, hM, mem_filter, mem_Icc] at hb
    exact ⟨hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩
  have hinj : Set.InjOn (fun b => (n - b).minFac) (C2 : Set ℕ) := by
    intro x hx y hy hxy
    obtain ⟨⟨_, hxX⟩, hxs, -, hx2⟩ := hmemC2 x hx
    obtain ⟨⟨_, hyX⟩, hys, -, hy2⟩ := hmemC2 y hy
    simp only at hxy
    by_contra hne
    have key : ∀ u v : ℕ, u < v → v < n → (∃ k, a n k = u) → (∃ k, a n k = v) → 2 ≤ n - v →
        (n - u).minFac = (n - v).minFac → False := by
      intro u v huv hvn hus hvs hv2 heq
      have hcop := terms_coprime_nat n v u hn hvs hus huv hvn
      have hp := Nat.minFac_prime (show n - v ≠ 1 by omega)
      have := Nat.dvd_gcd (Nat.minFac_dvd (n - v)) (heq ▸ Nat.minFac_dvd (n - u))
      rw [Nat.Coprime.gcd_eq_one hcop] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    rcases lt_or_gt_of_ne hne with h | h
    · exact key x y h (by omega) hxs hys hy2 hxy
    · exact key y x h (by omega) hys hxs hx2 hxy.symm
  have h2 : ∑ b ∈ C2, (1 : ℝ) / b ≤ ∑' m, f m := by
    calc ∑ b ∈ C2, (1 : ℝ) / b ≤ ∑ b ∈ C2, f ((n - b).minFac) := by
          apply sum_le_sum
          intro b hb
          obtain ⟨⟨hb2, -⟩, -, hnot, h2b⟩ := hmemC2 b hb
          push_neg at hnot
          have hp2 : (2 : ℝ) ≤ ((n - b).minFac : ℝ) := by
            exact_mod_cast (Nat.minFac_prime (show n - b ≠ 1 by omega)).two_le
          have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
          have hle : ((n - b).minFac : ℝ) ^ θ⁻¹ ≤ (b : ℝ) := by
            calc ((n - b).minFac : ℝ) ^ θ⁻¹ ≤ ((b : ℝ) ^ θ) ^ θ⁻¹ :=
                  Real.rpow_le_rpow (by linarith) hnot (by positivity)
              _ = (b : ℝ) := Real.rpow_rpow_inv hb0 hθ0.ne'
          have hpos : (0 : ℝ) < ((n - b).minFac : ℝ) ^ θ⁻¹ := Real.rpow_pos_of_pos (by linarith) _
          simp only [hf]
          rw [one_div]
          exact inv_anti₀ hpos hle
      _ = ∑ p ∈ C2.image (fun b => (n - b).minFac), f p := by
          rw [sum_image]
          intro x hx y hy hxy
          exact hinj hx hy hxy
      _ ≤ ∑' m, f m := hsum.sum_le_tsum _ (fun m _ => by simp only [hf]; positivity)
  -- unit part
  have h3 : ∑ b ∈ C.filter (fun b => ¬ 2 ≤ n - b), (1 : ℝ) / b ≤ 1 := by
    have hsub : C.filter (fun b => ¬ 2 ≤ n - b) ⊆ {n - 1} := by
      intro b hb
      simp only [hC, hM, mem_filter, mem_Icc] at hb
      rw [mem_singleton]; omega
    have hcard := (card_le_card hsub).trans (by simp : ({n - 1} : Finset ℕ).card ≤ 1)
    have := sum_inv_le_card_div (C.filter (fun b => ¬ 2 ≤ n - b)) 1 (by
      intro b hb
      simp only [hC, hM, mem_filter, mem_Icc] at hb
      omega)
    have hc : ((C.filter (fun b => ¬ 2 ≤ n - b)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    have : ((C.filter (fun b => ¬ 2 ≤ n - b)).card : ℝ) / ((1 : ℕ) + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by norm_num)]; linarith
    push_cast at this
    linarith
  linarith

open scoped Classical in
/-- **Rough sandwich with verified windowed tail.** For `0 < θ < 1`, `n ≥ 2`, `1 ≤ X < n`, `n ≤ (X + 1) 2^I`:
`1 + F₁(X) ≤ partialSum n ≤ 2 + F_θ(X) + ζ(1/θ) + Σ_{i<I} (π(√H_i) + roughCount n H_i)/H_i`, `H_i = (X+1) 2^i`
(`ζ(1/θ)` written as `Σ' m, (m^{1/θ})⁻¹`). -/
theorem rough_sandwich (n X I : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hn : 2 ≤ n) (hX1 : 1 ≤ X)
    (hXn : X < n) (hI : n ≤ (X + 1) * 2 ^ I) :
    1 + roughMass n X 1 ≤ partialSum n ∧
    partialSum n ≤ 2 + roughMass n X θ + ∑' m : ℕ, ((m : ℝ) ^ θ⁻¹)⁻¹ +
      ∑ i ∈ range I, ((((range (Nat.sqrt ((X + 1) * 2 ^ i) + 1)).filter Nat.Prime).card +
        roughCount n ((X + 1) * 2 ^ i) : ℕ) : ℝ) / (((X + 1) * 2 ^ i : ℕ) : ℝ) := by
  refine ⟨rough_lower n X hn hX1 hXn, ?_⟩
  have hw := windowed_tail n X I hn hX1 hXn hI
  have hm := mass_le_rough n X θ hθ0 hθ1 hn hXn
  linarith

end E460Charge

#print axioms E460Charge.exact_split
#print axioms E460Charge.tail_comparison
#print axioms E460Charge.blocker_gap
#print axioms E460Charge.selected_of_large_minFac
#print axioms E460Charge.small_owner_card
#print axioms E460Charge.window_split
#print axioms E460Charge.windowed_tail
#print axioms E460Charge.selected_of_rough
#print axioms E460Charge.rough_lower
#print axioms E460Charge.mass_le_rough
#print axioms E460Charge.rough_sandwich

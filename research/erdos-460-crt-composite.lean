import OMAStatements.S_erdos_460
import Mathlib

/-!
# Erdős 460 in fixed residue classes: bounded prime baseline, unbounded composite tail (checked)

Problem `erdos-460` on Left to Solve. The statement `OMA.S_erdos_460` (`a`, `partialSum`, `main`) is
`statements/erdos-460.lean` in lefttosolve2/open-math-agents (stated by @YourFriendPollux, #1017),
imported unchanged as the checker builds it (`OMAStatements.S_erdos_460`). This file is a companion to
`research/erdos-460-density.lean` and `research/erdos-460-pointwise.lean` (same branch, both unchanged); it is
self-contained and re-proves the pieces it needs in its own namespaces.

Main results.
* `E460Modulus.modulus_progression`: for every modulus `M > 0`, residue `r`, bound `B` and `N₀` there are
  `n₀ ≥ N₀` with `n₀ ≡ r (mod M)` and a step `P > 0` with `M ∣ P` such that `B ≤ partialSum (n₀ + k·P)` for every
  `k` (elementary route of the density snapshot: rough offsets, truncated primorial sums, Mertens-type bound).
* Exact accounting (`E460Charge`): `prime_owner` (each prime `r ≤ n` divides exactly one selected difference
  `n - c`), `exact_split`, `tail_accounting`
  (`TAIL(n, X) = [X < n-1]/(n-1) + BASE + Σ_{selected composites c} gain(c)`) and `gain_bounds`.
* Prime baseline `B₀(n) = Σ_{r prime, r < n} 1/(n - r)` (dominates the eligible baseline, `base_le_B0`).
  `E460Baseline.baseline_mean`: for FIXED `a` and step `P > 0` (fixed before the limit),
  eventually in `K`, `Σ_{k<K} B₀(a + kP) ≤ 3K` (sum swap, shifted harmonic progressions `≤ 1 + (1 + log K)/P`,
  Mathlib's Chebyshev bound `π(x) ≤ (log 4 + 1/2)·x/log x` eventually). The constant `3` is absolute; the
  threshold in `K` depends on `a` and `P`.
* `E460Baseline.composite_mass_unbounded`: for every fixed modulus `M > 0`, residue `r`, bound `B`, start `N₀` and
  cutoff `X`, there is `n ≥ N₀` with `n ≡ r (mod M)`, `B₀(n) ≤ 3`, and
  `B ≤ Σ_{selected c > X, n - c composite} 1/c`.
* `E460Baseline.admissible_composite_unbounded` (CRT form): if some `n* ≥ 1` has every prime `q ≤ X` dividing `n*`
  or `n* - 1`, the same holds for arbitrarily large `n` in the class of `n*` modulo `primorial X` (hence with the
  same ownership of all primes `≤ X`).

SCOPE (not claimed): the `n` produced is an arbitrarily large representative found by averaging inside a fixed
progression; nothing is claimed for the least representative of a class, for every member of a class, or for all
`n`. The pointwise statement `main` (divergence of `partialSum n` for every `n → ∞`) remains OPEN.

Credits and prior work: the rough-offset minorant and the lim sup statement follow Przemyslaw Chojecki,
https://www.ulam.ai/research/erdos-460-v2.pdf (Prop. 7, Thm. 8); the residue-class route reuses the elementary
density snapshot on this branch. Sven Hardy Benson, https://erdos460paper.lovable.app/ , earlier claimed a
stronger quantitative density-one result; that claim is not checked or used here. Chebyshev's upper bound
(`Chebyshev.eventually_primeCounting_le`) and the harmonic bound (`harmonic_le_one_add_log`) are Mathlib's.
No novelty or solve credit is claimed.

Reproduction pins: formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Lean v4.33.1. With `OMAStatements` built as in
`tools/check.sh`, run `lake env lean` on this file inside the formal-conjectures checkout. Expected: every
`#print axioms` at the end reports `[propext, Classical.choice, Quot.sound]`.
-/

namespace E460Rough
open OMA.S_erdos_460

lemma a_zero (n : ℕ) : a n 0 = 0 := by
  simp only [a]; rw [Nat.strongRec_eq]; rfl

lemma a_one (n : ℕ) : a n 1 = 1 := by
  simp only [a]; rw [Nat.strongRec_eq]; rfl

lemma a_succ_succ (n k : ℕ) : a n (k + 1 + 1) = sInf {m : ℕ | a n (k + 1) < m ∧
    ∀ i : ℕ, ∀ _ : i < k + 1 + 1,
      Int.gcd ((n : ℤ) - (m : ℤ)) ((n : ℤ) - ((a n i : ℕ) : ℤ)) = 1} := by
  simp only [a]; rw [Nat.strongRec_eq]; rfl

/-- If every prime factor of `n - t` exceeds `t` and `b < t < n`, then `n - t` and `n - b` are
coprime: a common prime would divide `t - b ≤ t`. -/
lemma cop (n t b : ℕ) (hbt : b < t) (htn : t < n)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ n - t → t < p) :
    Int.gcd ((n : ℤ) - (t : ℤ)) ((n : ℤ) - (b : ℤ)) = 1 := by
  by_contra hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
  have hdl : ((Int.gcd ((n : ℤ) - t) ((n : ℤ) - b) : ℕ) : ℤ) ∣ (n : ℤ) - t := Int.gcd_dvd_left ..
  have hdr : ((Int.gcd ((n : ℤ) - t) ((n : ℤ) - b) : ℕ) : ℤ) ∣ (n : ℤ) - b := Int.gcd_dvd_right ..
  have hp1 : (p : ℤ) ∣ (n : ℤ) - t := (Int.natCast_dvd_natCast.mpr hpd).trans hdl
  have hp2 : (p : ℤ) ∣ (n : ℤ) - b := (Int.natCast_dvd_natCast.mpr hpd).trans hdr
  have e1 : (n : ℤ) - t = ((n - t : ℕ) : ℤ) := by push_cast [htn.le]; ring
  have e2 : ((n : ℤ) - b) - ((n : ℤ) - t) = ((t - b : ℕ) : ℤ) := by push_cast [hbt.le]; ring
  have hq1 : p ∣ n - t := by rw [e1] at hp1; exact Int.natCast_dvd_natCast.mp hp1
  have hq2 : p ∣ t - b := by
    have := dvd_sub hp2 hp1; rw [e2] at this; exact Int.natCast_dvd_natCast.mp this
  have hle : p ≤ t - b := Nat.le_of_dvd (by omega) hq2
  have := hrough p hp hq1
  omega

/-- One greedy step: while all earlier terms are below `t`, the next term lies in `(a k, t]`. -/
lemma step (n t : ℕ) (htn : t < n) (hrough : ∀ p : ℕ, p.Prime → p ∣ n - t → t < p)
    (k : ℕ) (hk : ∀ i ≤ k, a n i < t) : a n k < a n (k + 1) ∧ a n (k + 1) ≤ t := by
  rcases k with _ | k
  · have h0 := hk 0 le_rfl
    rw [a_zero] at h0 ⊢; rw [a_one]; omega
  · rw [a_succ_succ]
    have hmem : t ∈ {m : ℕ | a n (k + 1) < m ∧ ∀ i : ℕ, ∀ _ : i < k + 1 + 1,
        Int.gcd ((n : ℤ) - (m : ℤ)) ((n : ℤ) - ((a n i : ℕ) : ℤ)) = 1} :=
      ⟨hk (k + 1) le_rfl, fun i hi => cop n t (a n i) (hk i (by omega)) htn hrough⟩
    exact ⟨(Nat.sInf_mem ⟨t, hmem⟩).1, Nat.sInf_le hmem⟩

/-- **Rough offsets are terms.** For `1 ≤ t < n`, if every prime factor of `n - t` exceeds `t`,
then `t` is a term of the greedy sequence `a n`. -/
theorem rough_mem (n t : ℕ) (ht1 : 1 ≤ t) (htn : t < n)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ n - t → t < p) : ∃ k, a n k = t := by
  have hex : ∃ k, t ≤ a n k := by
    by_contra hno
    push_neg at hno
    have hmono : ∀ k, k ≤ a n k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih => have := (step n t htn hrough k (fun i _ => hno i)).1; omega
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
  have hs := (step n t htn hrough j (fun i hi => hmin i (by omega))).2
  rw [← hj] at hs
  exact ⟨K, le_antisymm hs hK⟩

/-- `rough_mem` with the witness index bounded: `k ≤ t`, hence `k < n`. -/
theorem rough_mem' (n t : ℕ) (ht1 : 1 ≤ t) (htn : t < n)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ n - t → t < p) : ∃ k, k ≤ t ∧ a n k = t := by
  have hex : ∃ k, t ≤ a n k := by
    obtain ⟨k, hk⟩ := rough_mem n t ht1 htn hrough
    exact ⟨k, hk.ge⟩
  classical
  set K := Nat.find hex with hKdef
  have hK : t ≤ a n K := Nat.find_spec hex
  have hmin : ∀ i < K, a n i < t := fun i hi => by
    have := Nat.find_min hex hi; omega
  have hK0 : K ≠ 0 := by
    intro h0; rw [h0, a_zero] at hK; omega
  obtain ⟨j, hj⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  have hs := (step n t htn hrough j (fun i hi => hmin i (by omega))).2
  rw [← hj] at hs
  have hidx : ∀ i, i ≤ K → i ≤ a n i := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have := (step n t htn hrough i (fun j hj => hmin j (by omega))).1
      have := ih (by omega)
      omega
  exact ⟨K, by have := hidx K le_rfl; omega, le_antisymm hs hK⟩

open scoped Classical in
/-- The offsets `1 ≤ t < n` whose complement `n - t` has no prime divisor `≤ t`. -/
noncomputable def R (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter (fun t => ∀ p : ℕ, p.Prime → p ∣ n - t → t < p)

lemma mem_R {n t : ℕ} (ht : t ∈ R n) :
    1 ≤ t ∧ t < n ∧ ∀ p : ℕ, p.Prime → p ∣ n - t → t < p := by
  classical
  simp only [R, Finset.mem_filter, Finset.mem_Ico] at ht
  exact ⟨ht.1.1, ht.1.2, ht.2⟩

/-- **Domination.** For every `n`, the exact upstream `partialSum n` is at least the reciprocal sum
over the rough offsets. -/
theorem dom (n : ℕ) : ∑ t ∈ R n, (1 : ℝ) / t ≤ partialSum n := by
  have hw : ∀ t ∈ R n, ∃ k, k ≤ t ∧ a n k = t := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := mem_R ht
    exact rough_mem' n t h1 h2 h3
  choose! g hg using hw
  have hinj : Set.InjOn g (R n) := by
    intro x hx y hy hxy
    rw [← (hg x hx).2, ← (hg y hy).2, hxy]
  calc ∑ t ∈ R n, (1 : ℝ) / t
      = ∑ t ∈ R n, (fun i => if 0 < a n i ∧ a n i < n then (1 : ℝ) / (a n i : ℝ) else 0) (g t) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        obtain ⟨h1, h2, -⟩ := mem_R ht
        simp only [(hg t ht).2]
        rw [if_pos ⟨by omega, h2⟩]
    _ = ∑ i ∈ (R n).image g,
          (fun i => if 0 < a n i ∧ a n i < n then (1 : ℝ) / (a n i : ℝ) else 0) i :=
        (Finset.sum_image (f := fun i => if 0 < a n i ∧ a n i < n then (1 : ℝ) / (a n i : ℝ) else 0)
          hinj).symm
    _ ≤ ∑ i ∈ Finset.range n,
          (fun i => if 0 < a n i ∧ a n i < n then (1 : ℝ) / (a n i : ℝ) else 0) i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨-, h2, -⟩ := mem_R ht
          rw [Finset.mem_range]
          have := (hg t ht).1
          omega
        · intro i _ _
          split_ifs <;> first | positivity | exact le_rfl
    _ = partialSum n := rfl

/-- **Sufficient condition for Erdős 460.** If the rough-offset reciprocal sums diverge, so do the
upstream partial sums, which is `OMA.S_erdos_460.main`. -/
theorem suff (h : Filter.Tendsto (fun n : ℕ => ∑ t ∈ R n, (1 : ℝ) / t) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ => partialSum n) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono dom h

end E460Rough


namespace E460Avg
open Finset

/-- Among `q·P` consecutive integers, exactly `q·φ(P)` are coprime to `P`. -/
lemma count_shift (P a q : ℕ) : #{x ∈ Ico a (a + q * P) | P.Coprime x} = q * P.totient := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a + (q + 1) * P = (a + q * P) + P by ring,
      ← Finset.Ico_union_Ico_eq_Ico (b := a + q * P) (by omega) (by omega), Finset.filter_union,
      Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
      ih, Nat.filter_coprime_Ico_eq_totient]
    ring

/-- Shifted version: `n - t` runs over a complete block as `n` does (`t ≤ N`). -/
lemma block_count (P q N t : ℕ) (hNt : t ≤ N) :
    #{n ∈ Ico N (N + q * P) | P.Coprime (n - t)} = q * P.totient := by
  rw [← count_shift P (N - t) q]
  apply Finset.card_nbij' (fun n => n - t) (fun x => x + t)
  · intro n hn
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Ico] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Ico] at hx ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.add_sub_cancel]; exact hx.2
  · intro n hn
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Ico] at hn
    show n - t + t = n
    omega
  · intro x _
    show x + t - t = x
    omega

/-- The rough condition is coprimality with the primorial. -/
lemma rough_iff (t m : ℕ) : (∀ p : ℕ, p.Prime → p ∣ m → t < p) ↔ (primorial t).Coprime m := by
  unfold primorial
  rw [Nat.coprime_prod_left_iff]
  constructor
  · intro h p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact (Nat.Prime.coprime_iff_not_dvd hp.2).mpr (fun hd => by have := h p hp.2 hd; omega)
  · intro h p hp hd
    by_contra hle
    have := h p (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hp⟩)
    exact (Nat.Prime.coprime_iff_not_dvd hp).mp this hd

lemma primorial_dvd {s t : ℕ} (h : s ≤ t) : primorial s ∣ primorial t := by
  unfold primorial
  apply Finset.prod_dvd_prod_of_subset
  intro p
  simp only [Finset.mem_filter, Finset.mem_range]
  intro hp
  exact ⟨by omega, hp.2⟩

/-- **Finite averaging lemma.** Over any block of `P_T` consecutive `n ≥ T`, the truncated rough sum
`∑_{1 ≤ t ≤ T, P_t ⊥ n - t} 1/t` has total `∑_t (P_T / P_t) φ(P_t) / t`, i.e. mean
`∑_t (φ(P_t)/P_t)/t`. -/
theorem mean (T N : ℕ) (hNT : T ≤ N) :
    ∑ n ∈ Ico N (N + primorial T), ∑ t ∈ Icc 1 T,
      (if (primorial t).Coprime (n - t) then (1 : ℝ) / t else 0)
    = ∑ t ∈ Icc 1 T, (((primorial T / primorial t) * (primorial t).totient : ℕ) : ℝ) / t := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  have hdvd : primorial t ∣ primorial T := primorial_dvd htT
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hL : N + primorial T = N + (primorial T / primorial t) * primorial t := by
    rw [Nat.div_mul_cancel hdvd]
  rw [hL, block_count _ _ _ _ (by omega)]
  ring

end E460Avg


namespace E460Limsup
open Finset E460Rough E460Avg OMA.S_erdos_460

/-- In every block of `P_T` consecutive `n > T` some `n` has `partialSum n` at least the mean
`(∑_{1≤t≤T} (P_T/P_t) φ(P_t) / t) / P_T = ∑_{1≤t≤T} (φ(P_t)/P_t)/t`. -/
theorem exists_large (T N : ℕ) (hNT : T < N) :
    ∃ n ∈ Ico N (N + primorial T),
      (∑ t ∈ Icc 1 T, (((primorial T / primorial t) * (primorial t).totient : ℕ) : ℝ) / t)
        / (primorial T : ℝ) ≤ partialSum n := by
  have hL : 0 < primorial T := primorial_pos T
  have hne : (Ico N (N + primorial T)).Nonempty := ⟨N, by simp [hL]⟩
  have hsum := mean T N hNT.le
  obtain ⟨n, hn, hle⟩ := Finset.exists_le_of_sum_le hne
    (f := fun _ => (∑ t ∈ Icc 1 T, (((primorial T / primorial t) * (primorial t).totient : ℕ) : ℝ) / t)
        / (primorial T : ℝ))
    (g := fun n => ∑ t ∈ Icc 1 T, (if (primorial t).Coprime (n - t) then (1 : ℝ) / t else 0)) (by
      rw [hsum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel_left]
      field_simp
      exact le_rfl)
  refine ⟨n, hn, le_trans hle (le_trans ?_ (dom n))⟩
  have hnN : N ≤ n := (Finset.mem_Ico.mp hn).1
  show ∑ t ∈ Icc 1 T, (if (primorial t).Coprime (n - t) then (1 : ℝ) / t else 0) ≤ _
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht
    classical
    simp only [R, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨ht.1.1, by omega⟩, (rough_iff t (n - t)).mpr ht.2⟩
  · intro t _ _
    positivity

end E460Limsup


namespace E460Cond
open Finset E460Rough E460Avg E460Limsup OMA.S_erdos_460

/-- `C T = ∑_{1≤t≤T} (φ(P_t)/P_t)/t`, the exact block mean of the truncated rough sum. -/
noncomputable def C (T : ℕ) : ℝ :=
  ∑ t ∈ Icc 1 T, ((primorial t).totient : ℝ) / (primorial t : ℝ) / (t : ℝ)

lemma C_eq (T : ℕ) :
    (∑ t ∈ Icc 1 T, (((primorial T / primorial t) * (primorial t).totient : ℕ) : ℝ) / t)
      / (primorial T : ℝ) = C T := by
  unfold C
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hdvd : primorial t ∣ primorial T := primorial_dvd (Finset.mem_Icc.mp ht).2
  have hPt : (primorial t : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos t).ne'
  have hPT : (primorial T : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos T).ne'
  rw [Nat.cast_mul, Nat.cast_div hdvd hPt]
  field_simp

/-- **Conditional lim sup theorem.** If `C T → ∞`, then for every bound `B`, infinitely many `n`
have `partialSum n ≥ B`, i.e. `limsup partialSum = ∞`. (Not uniform divergence.) -/
theorem limsup_of_C (hC : Filter.Tendsto C Filter.atTop Filter.atTop) (B : ℝ) :
    ∃ᶠ n in Filter.atTop, B ≤ partialSum n := by
  obtain ⟨T, hT⟩ := (hC.eventually_ge_atTop B).exists
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hle⟩ := exists_large T (max N (T + 1)) (by omega)
  refine ⟨n, ?_, ?_⟩
  · have := (Finset.mem_Ico.mp hn).1; omega
  · rw [C_eq] at hle; linarith

/-- The exact analytic input still missing (Mertens-type lower bound), stated as a `Prop`. -/
def MertensLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, 2 ≤ t → c / Real.log t ≤ ((primorial t).totient : ℝ) / (primorial t : ℝ)

end E460Cond


namespace E460Mertens
open Finset Filter E460Cond
open scoped Topology

/-- `f n = 1 / ((n+1) log (n+1))`. -/
noncomputable def f (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))

lemma f_nonneg (n : ℕ) : 0 ≤ f n := by
  unfold f
  have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  positivity

lemma f_anti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := by
  intro m n hm hmn
  unfold f
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hm' : (2 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith
  have hl : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos (by linarith)
  have hl2 : Real.log ((m : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by linarith) hmn'
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul hmn' hl2 hl.le (by linarith)

/-- Condensed terms dominate a harmonic series. -/
lemma condensed_ge (k : ℕ) : 1 / (2 * Real.log 2) * (1 / ((k : ℝ) + 1)) ≤ (2 : ℝ) ^ k * f (2 ^ k) := by
  unfold f
  push_cast
  have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : (2 : ℝ) ^ k + 1 ≤ 2 ^ (k + 1) := by rw [pow_succ]; linarith
  have hL : Real.log ((2 : ℝ) ^ k + 1) ≤ ((k : ℝ) + 1) * Real.log 2 := by
    calc Real.log ((2 : ℝ) ^ k + 1) ≤ Real.log ((2 : ℝ) ^ (k + 1)) := Real.log_le_log (by positivity) hA
      _ = ((k : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hLpos : 0 < Real.log ((2 : ℝ) ^ k + 1) := Real.log_pos (by linarith)
  have hden : ((2 : ℝ) ^ k + 1) * Real.log ((2 : ℝ) ^ k + 1) ≤ 2 ^ (k + 1) * (((k : ℝ) + 1) * Real.log 2) :=
    mul_le_mul hA hL hLpos.le (by positivity)
  rw [one_div_mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (((2 : ℝ) ^ k + 1) * Real.log ((2 : ℝ) ^ k + 1))
      ≤ 2 ^ (k + 1) * (((k : ℝ) + 1) * Real.log 2) := by linarith
    _ = 2 ^ k * (2 * Real.log 2 * ((k : ℝ) + 1)) := by rw [pow_succ]; ring

/-- Divergence of `∑ 1/(t log t)` via Cauchy condensation (kept as a second proof). -/
theorem f_tendsto_condensation : Tendsto (fun N : ℕ => ∑ n ∈ range N, f n) atTop atTop := by
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg f_nonneg]
  intro hs
  have hc := (summable_condensed_iff_of_nonneg f_nonneg f_anti).mpr hs
  have hh : Summable (fun k : ℕ => 1 / (2 * Real.log 2) * (1 / ((k : ℝ) + 1))) :=
    Summable.of_nonneg_of_le (fun k => by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity) condensed_ge hc
  have hh2 : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1)) := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine (hh.mul_left (2 * Real.log 2)).congr fun k => ?_
    field_simp
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine hh2.congr fun k => ?_
  push_cast; ring

/-- `g x = 1 / (x log x)`. -/
noncomputable def g (x : ℝ) : ℝ := 1 / (x * Real.log x)

lemma g_anti (N : ℕ) : AntitoneOn g (Set.Icc 2 (2 + N)) := by
  intro x hx y hy hxy
  simp only [Set.mem_Icc] at hx hy
  unfold g
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hl : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  apply one_div_le_one_div_of_le (mul_pos (by linarith) hlx)
  exact mul_le_mul hxy hl hlx.le (by linarith)

/-- `∫₂^{2+N} dx/(x log x) = log log (2+N) − log log 2`. -/
lemma integral_g (N : ℕ) :
    ∫ x in (2 : ℝ)..(2 + N), g x = Real.log (Real.log (2 + N)) - Real.log (Real.log 2) := by
  have hN : (2 : ℝ) ≤ 2 + N := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.log (Real.log x)) ?_ ?_
  · intro x hx
    rw [Set.uIcc_of_le hN] at hx
    have hx2 : 2 ≤ x := hx.1
    have hl : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hd := (Real.hasDerivAt_log (by linarith : x ≠ 0)).log hl
    have hx0 : x ≠ 0 := by linarith
    have hg : g x = x⁻¹ / Real.log x := by unfold g; field_simp
    rw [hg]; exact hd
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hN]
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_id.mul (Real.continuousOn_log.mono (fun x hx => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have := hx.1; intro h; rw [h] at this; norm_num at this))
    · intro x hx
      have h1 : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
      have h2 : 0 < x := by linarith [hx.1]
      positivity

/-- **Divergence of `∑_{t≥2} 1/(t log t)` by integral comparison.** -/
theorem f_tendsto : Tendsto (fun N : ℕ => ∑ n ∈ range N, f n) atTop atTop := by
  have hsum : ∀ N : ℕ, Real.log (Real.log (2 + N)) - Real.log (Real.log 2) ≤
      ∑ n ∈ range (N + 1), f n := by
    intro N
    rw [← integral_g N]
    refine ((g_anti N).integral_le_sum).trans (le_of_eq ?_)
    rw [Finset.sum_range_succ']
    have h0 : f 0 = 0 := by simp [f]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g, f]
    rw [show ((i + 1 : ℕ) : ℝ) + 1 = 2 + (i : ℝ) by push_cast; ring]
  have hlim : Tendsto (fun N : ℕ => Real.log (Real.log (2 + N)) - Real.log (Real.log 2)) atTop atTop := by
    have h := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left _ 2 tendsto_natCast_atTop_atTop))
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-Real.log (Real.log 2)) h
  exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_mono hsum hlim)

/-- `MertensLower → C T → ∞`. -/
theorem C_tendsto (h : MertensLower) : Tendsto C atTop atTop := by
  obtain ⟨c, hc, hb⟩ := h
  have hle : ∀ T : ℕ, c * ∑ n ∈ range T, f n ≤ C T := by
    intro T
    unfold C
    rw [Finset.mul_sum]
    have hre : ∑ t ∈ Icc 1 T, ((primorial t).totient : ℝ) / (primorial t : ℝ) / (t : ℝ) =
        ∑ n ∈ range T, ((primorial (n + 1)).totient : ℝ) / (primorial (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      clear hb
      induction T with
      | zero => simp
      | succ T ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
    rw [hre]
    refine Finset.sum_le_sum fun n _ => ?_
    unfold f
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, zero_add, Real.log_one, mul_zero, div_zero, mul_zero]
      positivity
    · have h2 : 2 ≤ n + 1 := by omega
      have hb' := hb (n + 1) h2
      have hl : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)
      push_cast at hb' ⊢
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc c * (1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)))
          = c / Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right hb' hpos.le
  exact tendsto_atTop_mono hle (Tendsto.const_mul_atTop hc f_tendsto)

/-- **Conditional lim sup for Erdős 460**, with `MertensLower` as the only premise. -/
theorem limsup_of_mertens (h : MertensLower) (B : ℝ) :
    ∃ᶠ n in atTop, B ≤ OMA.S_erdos_460.partialSum n :=
  limsup_of_C (C_tendsto h) B

end E460Mertens



namespace E460Mertens1
open Finset Chebyshev

lemma prod_Ioc_eq_factorial (n : ℕ) : ∏ x ∈ Ioc 0 n, x = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_Ioc_succ_top (by omega), ih, Nat.factorial_succ]; ring

/-- The primes of `s` dividing `m > 0` have log-sum at most `log m`. -/
lemma sum_log_primes_dvd (m : ℕ) (hm : 0 < m) (s : Finset ℕ) :
    ∑ p ∈ s.filter (fun p => p.Prime ∧ p ∣ m), Real.log p ≤ Real.log m := by
  set F := s.filter (fun p => p.Prime ∧ p ∣ m)
  have hdvd : ∏ p ∈ F, p ∣ m :=
    Finset.prod_primes_dvd m (fun p hp => (mem_filter.mp hp).2.1.prime) (fun p hp => (mem_filter.mp hp).2.2)
  have hpos : 0 < ∏ p ∈ F, p := Finset.prod_pos (fun p hp => (mem_filter.mp hp).2.1.pos)
  have hle : ∏ p ∈ F, p ≤ m := Nat.le_of_dvd hm hdvd
  calc ∑ p ∈ F, Real.log p = Real.log (∏ p ∈ F, (p : ℝ)) :=
        (Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (mem_filter.mp hp).2.1.ne_zero)).symm
    _ = Real.log ((∏ p ∈ F, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ Real.log m := Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)

/-- Weak Legendre: `∑_{p ≤ n} ⌊n/p⌋ log p ≤ log n!` (double counting). -/
lemma legendre_weak (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p ≤ Real.log n.factorial := by
  have hcard : ∀ p ∈ Nat.primesLE n,
      ((n / p : ℕ) : ℝ) * Real.log p =
        ∑ m ∈ Ioc 0 n, (if p.Prime ∧ p ∣ m then Real.log p else 0) := by
    intro p hp
    have hpr : p.Prime := (Nat.mem_primesBelow.mp hp).2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [← Nat.Ioc_filter_dvd_card_eq_div n p]
    congr 1
    apply filter_congr
    intro m _
    simp [hpr]
  rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
  calc ∑ m ∈ Ioc 0 n, ∑ p ∈ Nat.primesLE n, (if p.Prime ∧ p ∣ m then Real.log p else 0)
      ≤ ∑ m ∈ Ioc 0 n, Real.log m := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [← Finset.sum_filter]
        exact sum_log_primes_dvd m (Finset.mem_Ioc.mp hm).1 _
    _ = Real.log ((∏ m ∈ Ioc 0 n, m : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_prod]
        intro m hm; exact Nat.cast_ne_zero.mpr (Finset.mem_Ioc.mp hm).1.ne'
    _ = Real.log n.factorial := by rw [prod_Ioc_eq_factorial]

/-- **Mertens-type bound.** `∑_{p ≤ n} (log p)/p ≤ log n + log 4` for `n ≥ 1`. -/
theorem mertens1 (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hθ : ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log 4 * n := by
    rw [← theta_eq_sum_primesLE_log]; exact theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hfl : ∀ p ∈ Nat.primesLE n, (n : ℝ) * (Real.log p / p) ≤
      ((n / p : ℕ) : ℝ) * Real.log p + Real.log p := by
    intro p hp
    have hpr : p.Prime := (Nat.mem_primesBelow.mp hp).2
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
    have h1 : (n : ℝ) ≤ p * (((n / p : ℕ) : ℝ) + 1) := by
      have := Nat.lt_mul_div_succ n hpr.pos
      exact_mod_cast this.le
    have h2 : (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by rw [div_le_iff₀ hpR]; linarith
    calc (n : ℝ) * (Real.log p / p) = ((n : ℝ) / p) * Real.log p := by ring
      _ ≤ (((n / p : ℕ) : ℝ) + 1) * Real.log p := mul_le_mul_of_nonneg_right h2 hl
      _ = _ := by ring
  have hfact : Real.log n.factorial ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) (by exact_mod_cast Nat.factorial_le_pow n)
  have hsum : (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ n * Real.log n + n * Real.log 4 := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ Nat.primesLE n, (n : ℝ) * (Real.log p / p)
        ≤ ∑ p ∈ Nat.primesLE n, (((n / p : ℕ) : ℝ) * Real.log p + Real.log p) := Finset.sum_le_sum hfl
      _ = ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p + ∑ p ∈ Nat.primesLE n, Real.log p :=
          Finset.sum_add_distrib
      _ ≤ n * Real.log n + Real.log 4 * n := add_le_add ((legendre_weak n).trans hfact) hθ
      _ = _ := by ring
  have := (mul_le_mul_iff_of_pos_left hnR).mp (by linarith [hsum] : (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ n * (Real.log n + Real.log 4))
  exact this

end E460Mertens1


namespace E460EulerRatio
open Finset E460Mertens1

lemma ratio_nonneg (p : ℕ) (hp : 2 ≤ p) (δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ (1 - (p : ℝ) ^ (-1 - δ)) / (1 - 1 / p) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  apply div_nonneg
  · have := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ p) (by linarith : -1 - δ ≤ 0)
    linarith
  · have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith

/-- Each Euler factor ratio is at most `exp(2δ log p / p)`. -/
lemma ratio_le (p : ℕ) (hp : 2 ≤ p) (δ : ℝ) (hδ : 0 ≤ δ) :
    (1 - (p : ℝ) ^ (-1 - δ)) / (1 - 1 / p) ≤ Real.exp (2 * δ * Real.log p / p) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpne : (p : ℝ) ≠ 0 := by linarith
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  set q := (p : ℝ) ^ (-δ) with hq
  have hpow : (p : ℝ) ^ (-1 - δ) = q / p := by
    rw [show (-1 - δ) = -δ + (-1) by ring, Real.rpow_add hp0, Real.rpow_neg_one, ← hq]
    field_simp
  have hqexp : q = Real.exp (-(δ * Real.log p)) := by
    rw [hq, Real.rpow_def_of_pos hp0]; ring_nf
  have hq1 : 1 - δ * Real.log p ≤ q := by
    rw [hqexp]; linarith [Real.add_one_le_exp (-(δ * Real.log p))]
  have hratio : (1 - (p : ℝ) ^ (-1 - δ)) / (1 - 1 / p) = 1 + (1 - q) / (p - 1) := by
    rw [hpow]; field_simp; ring
  rw [hratio]
  have hdl : 0 ≤ δ * Real.log p := mul_nonneg hδ hl
  have hy : (1 - q) / (p - 1) ≤ 2 * δ * Real.log p / p := by
    rw [div_le_div_iff₀ (by linarith) hp0]
    calc (1 - q) * p ≤ (δ * Real.log p) * p := mul_le_mul_of_nonneg_right (by linarith) hp0.le
      _ ≤ (δ * Real.log p) * (2 * (p - 1)) := mul_le_mul_of_nonneg_left (by linarith) hdl
      _ = 2 * δ * Real.log p * (p - 1) := by ring
  calc 1 + (1 - q) / (p - 1) ≤ 1 + 2 * δ * Real.log p / p := by linarith
    _ ≤ Real.exp (2 * δ * Real.log p / p) := by
        linarith [Real.add_one_le_exp (2 * δ * Real.log p / p)]

/-- **Euler-product ratio bound.** For `n ≥ 2` and `δ = 1/log n`,
`∏_{p≤n} (1 − p^(−1−δ))/(1 − 1/p) ≤ exp 6`. -/
theorem prod_le (n : ℕ) (hn : 2 ≤ n) :
    ∏ p ∈ Nat.primesLE n, (1 - (p : ℝ) ^ (-1 - 1 / Real.log n)) / (1 - 1 / p) ≤ Real.exp 6 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
  have hlnpos : 0 < Real.log n := lt_of_lt_of_le hl2 hln
  set δ := 1 / Real.log n with hδdef
  have hδ : 0 ≤ δ := by positivity
  have hp2 : ∀ p ∈ Nat.primesLE n, 2 ≤ p := fun p hp => (Nat.mem_primesBelow.mp hp).2.two_le
  have hM := mertens1 n (by omega)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  calc ∏ p ∈ Nat.primesLE n, (1 - (p : ℝ) ^ (-1 - δ)) / (1 - 1 / p)
      ≤ ∏ p ∈ Nat.primesLE n, Real.exp (2 * δ * Real.log p / p) :=
        Finset.prod_le_prod (fun p hp => ratio_nonneg p (hp2 p hp) δ hδ)
          (fun p hp => ratio_le p (hp2 p hp) δ hδ)
    _ = Real.exp (∑ p ∈ Nat.primesLE n, 2 * δ * Real.log p / p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 6 := by
        apply Real.exp_le_exp.mpr
        have hs : ∑ p ∈ Nat.primesLE n, 2 * δ * Real.log p / p =
            2 * δ * ∑ p ∈ Nat.primesLE n, Real.log p / p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        rw [hs]
        have h1 : 2 * δ * ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ 2 * δ * (Real.log n + Real.log 4) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
        have h2 : 2 * δ * (Real.log n + Real.log 4) = 2 + 2 * Real.log 4 / Real.log n := by
          rw [hδdef]; field_simp
        have h3 : 2 * Real.log 4 / Real.log n ≤ 4 := by
          rw [div_le_iff₀ hlnpos, h4]; linarith
        linarith

end E460EulerRatio


namespace E460Zeta
open Finset

/-- `m ↦ m^(−s)` as a multiplicative map. -/
noncomputable def fs (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-s)
  map_one' := by simp
  map_mul' m n := by push_cast; exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)

/-- Finite Euler product = sum over `(n+1)`-smooth numbers. -/
lemma prod_hasSum (s : ℝ) (hs : 1 < s) (n : ℕ) :
    HasSum (fun m : (n + 1).smoothNumbers => ((m : ℕ) : ℝ) ^ (-s))
      (∏ p ∈ Nat.primesLE n, (1 - (p : ℝ) ^ (-s))⁻¹) := by
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := fs s) (fun {p} hp => by
      show ‖(p : ℝ) ^ (-s)‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)) (n + 1)).2
  exact h

/-- `∑_{i<a} (i+2)^(−s) ≤ 1/(s−1)` by integral comparison. -/
lemma psum_le (s : ℝ) (hs : 1 < s) (a : ℕ) : ∑ i ∈ range a, ((i : ℝ) + 2) ^ (-s) ≤ 1 / (s - 1) := by
  have ha : (1 : ℝ) ≤ 1 + a := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc 1 (1 + a)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have hsum := hanti.sum_le_integral
  have hint : ∫ x in (1 : ℝ)..(1 + a), x ^ (-s) = ((1 + a) ^ (-s + 1) - 1 ^ (-s + 1)) / (-s + 1) := by
    apply integral_rpow
    right
    refine ⟨by linarith, ?_⟩
    rw [Set.uIcc_of_le ha]
    intro h0; linarith [h0.1]
  rw [hint] at hsum
  have hpos : 0 ≤ (1 + (a : ℝ)) ^ (-s + 1) := by positivity
  have hb : ((1 + (a : ℝ)) ^ (-s + 1) - 1 ^ (-s + 1)) / (-s + 1) ≤ 1 / (s - 1) := by
    rw [Real.one_rpow, show -s + 1 = -(s - 1) by ring, div_neg, ← neg_div]
    have hpos' : 0 ≤ (1 + (a : ℝ)) ^ (-(s - 1)) := by positivity
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith
  calc ∑ i ∈ range a, ((i : ℝ) + 2) ^ (-s)
      = ∑ i ∈ range a, (1 + ((i + 1 : ℕ) : ℝ)) ^ (-s) := by
        refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring_nf
    _ ≤ _ := hsum
    _ ≤ 1 / (s - 1) := hb

/-- `∑_{m ≥ 0} m^(−s) ≤ 1 + 1/(s−1)` (the `m = 0` term is `0`). -/
lemma tsum_le (s : ℝ) (hs : 1 < s) : ∑' m : ℕ, ((m : ℝ) ^ (-s)) ≤ 1 + 1 / (s - 1) := by
  apply Real.tsum_le_of_sum_range_le (fun m => by positivity)
  intro N
  calc ∑ m ∈ range N, ((m : ℝ) ^ (-s))
      ≤ ∑ m ∈ range (N + 2), ((m : ℝ) ^ (-s)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
          (fun _ _ _ => by positivity)
    _ = ∑ i ∈ range N, ((i : ℝ) + 2) ^ (-s) + 1 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_add, Real.zero_rpow (by linarith : -s ≠ 0), Nat.cast_one,
          Real.one_rpow, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring_nf
    _ ≤ 1 / (s - 1) + 1 := by linarith [psum_le s hs N]
    _ = 1 + 1 / (s - 1) := by ring

/-- **Finite Euler product bound.** For real `s > 1` and every `n`,
`∏_{p≤n} (1 − p^(−s))⁻¹ ≤ 1 + 1/(s − 1)`. -/
theorem finite_euler_le (s : ℝ) (hs : 1 < s) (n : ℕ) :
    ∏ p ∈ Nat.primesLE n, (1 - (p : ℝ) ^ (-s))⁻¹ ≤ 1 + 1 / (s - 1) := by
  rw [← (prod_hasSum s hs n).tsum_eq]
  have hsum : Summable (fun m : ℕ => ((m : ℝ) ^ (-s))) := Real.summable_nat_rpow.mpr (by linarith)
  exact (tsum_comp_le_tsum_of_inj hsum (fun m => by positivity) Subtype.val_injective).trans
    (tsum_le s hs)

end E460Zeta


namespace E460Final
open Finset E460Cond E460EulerRatio E460Zeta

/-- `φ(P_t)/P_t = ∏_{p≤t} (1 − 1/p)`. -/
lemma totient_ratio (t : ℕ) :
    ((primorial t).totient : ℝ) / (primorial t : ℝ) = ∏ p ∈ Nat.primesLE t, (1 - 1 / (p : ℝ)) := by
  have hq := Nat.totient_eq_mul_prod_factors (primorial t)
  rw [primeFactors_primorial] at hq
  have hr : ((primorial t).totient : ℝ) = (primorial t : ℝ) * ∏ p ∈ Nat.primesLE t, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) hq
    push_cast at this
    exact this
  have hP : (primorial t : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos t).ne'
  rw [hr, mul_div_cancel_left₀ _ hP]
  simp only [one_div]

/-- **MertensLower holds** with `c = e^{−6} / (1 + 1/log 2)`. -/
theorem mertens_lower : MertensLower := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.exp (-6) / (1 + 1 / Real.log 2), by positivity, fun t ht => ?_⟩
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hL2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) htR
  have hL : 0 < Real.log t := lt_of_lt_of_le hl2 hL2
  set δ := 1 / Real.log t with hδ
  have hδpos : 0 < δ := by positivity
  have hp2 : ∀ p ∈ Nat.primesLE t, 2 ≤ p := fun p hp => (Nat.mem_primesBelow.mp hp).2.two_le
  -- the two checked bounds
  have hE : ∏ p ∈ Nat.primesLE t, (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹ ≤ 1 + Real.log t := by
    have := finite_euler_le (1 + δ) (by linarith) t
    rwa [show 1 + δ - 1 = δ by ring, hδ, one_div_one_div] at this
  have hR := prod_le t ht
  rw [← hδ] at hR
  -- split ∏ (1 − 1/p)⁻¹
  have hsplit : ∏ p ∈ Nat.primesLE t, (1 - 1 / (p : ℝ))⁻¹ =
      (∏ p ∈ Nat.primesLE t, (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹) *
        ∏ p ∈ Nat.primesLE t, (1 - (p : ℝ) ^ (-1 - δ)) / (1 - 1 / p) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2 p hp
    have hlt : (p : ℝ) ^ (-1 - δ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    have h1 : 1 - (p : ℝ) ^ (-1 - δ) ≠ 0 := by linarith
    have h2 : 1 - 1 / (p : ℝ) ≠ 0 := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    rw [show -(1 + δ) = -1 - δ by ring]
    field_simp
  set X := ∏ p ∈ Nat.primesLE t, (1 - 1 / (p : ℝ)) with hX
  have hXpos : 0 < X := Finset.prod_pos (fun p hp => by
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2 p hp
    have : 1 / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith)
  have hRnn : 0 ≤ ∏ p ∈ Nat.primesLE t, (1 - (p : ℝ) ^ (-1 - δ)) / (1 - 1 / p) :=
    Finset.prod_nonneg (fun p hp => ratio_nonneg p (hp2 p hp) δ hδpos.le)
  have hXinv : X⁻¹ ≤ (1 + Real.log t) * Real.exp 6 := by
    rw [hX, ← Finset.prod_inv_distrib, hsplit]
    exact mul_le_mul hE hR hRnn (by positivity)
  have hXlow : 1 / ((1 + Real.log t) * Real.exp 6) ≤ X := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hXinv hXpos.le
    rw [mul_inv_cancel₀ hXpos.ne'] at this
    linarith
  rw [totient_ratio t, ← hX]
  refine le_trans ?_ hXlow
  have hkey : 1 + Real.log t ≤ (1 + 1 / Real.log 2) * Real.log t := by
    have : 1 ≤ Real.log t / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
    have e : (1 + 1 / Real.log 2) * Real.log t = Real.log t + Real.log t / Real.log 2 := by
      field_simp
    linarith
  rw [div_div, Real.exp_neg, show 1 / ((1 + Real.log t) * Real.exp 6) = (Real.exp 6)⁻¹ / (1 + Real.log t) by
    field_simp]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hkey

/-- **Erdős 460, unbounded lim sup (assumption-free).** For every `B`, infinitely many `n` have
`partialSum n ≥ B`. This is NOT uniform divergence (`OMA.S_erdos_460.main`). -/
theorem limsup_unbounded (B : ℝ) : ∃ᶠ n in Filter.atTop, B ≤ OMA.S_erdos_460.partialSum n :=
  E460Mertens.limsup_of_mertens mertens_lower B

end E460Final


namespace E460Gap
open Finset Filter E460Rough E460Avg E460Limsup E460Cond E460Final OMA.S_erdos_460

/-- The truncated rough sum `S_T(n)`. -/
noncomputable def ST (T n : ℕ) : ℝ :=
  ∑ t ∈ Icc 1 T, (if (primorial t).Coprime (n - t) then (1 : ℝ) / t else 0)

lemma trunc_le (T n : ℕ) (hn : T < n) : ST T n ≤ partialSum n := by
  classical
  refine le_trans ?_ (dom n)
  unfold ST
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht
    simp only [R, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨ht.1.1, by omega⟩, (rough_iff t (n - t)).mpr ht.2⟩
  · intro t _ _; positivity

lemma ST_periodic (T n : ℕ) (hn : T ≤ n) : ST T (n + primorial T) = ST T n := by
  unfold ST
  refine Finset.sum_congr rfl fun t ht => ?_
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  obtain ⟨q, hq⟩ := primorial_dvd htT
  have e : n + primorial T - t = (n - t) + q * primorial t := by
    rw [hq, Nat.mul_comm (primorial t) q]; omega
  simp only [e, Nat.coprime_add_mul_right_right]

lemma ST_periodic_mul (T n k : ℕ) (hn : T ≤ n) : ST T (n + k * primorial T) = ST T n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) * primorial T = (n + k * primorial T) + primorial T by ring,
      ST_periodic T _ (by omega), ih]

/-- **Bounded gaps.** For every `B` there are `P > 0` and `N₀` such that every interval
`[N, N + P)` with `N ≥ N₀` contains some `n` with `partialSum n ≥ B`. -/
theorem bounded_gap (B : ℝ) :
    ∃ P > 0, ∃ N0, ∀ N ≥ N0, ∃ n ∈ Ico N (N + P), B ≤ partialSum n := by
  obtain ⟨T, hT⟩ := ((E460Mertens.C_tendsto mertens_lower).eventually_ge_atTop B).exists
  refine ⟨primorial T, primorial_pos T, T + 1, fun N hN => ?_⟩
  obtain ⟨n, hn, hle⟩ := exists_large T N (by omega)
  rw [C_eq] at hle
  exact ⟨n, hn, hT.trans hle⟩

/-- **A whole residue class.** For every `B` there are `P > 0` and `n₀` with
`partialSum (n₀ + k·P) ≥ B` for all `k`. -/
theorem residue_class (B : ℝ) :
    ∃ P > 0, ∃ n0, ∀ k : ℕ, B ≤ partialSum (n0 + k * P) := by
  obtain ⟨T, hT⟩ := ((E460Mertens.C_tendsto mertens_lower).eventually_ge_atTop B).exists
  have hL : 0 < primorial T := primorial_pos T
  have hne : (Ico (T + 1) (T + 1 + primorial T)).Nonempty := ⟨T + 1, by simp [hL]⟩
  have hsum := mean T (T + 1) (by omega)
  obtain ⟨n0, hn0, hle⟩ := Finset.exists_le_of_sum_le hne
    (f := fun _ => (∑ t ∈ Icc 1 T, (((primorial T / primorial t) * (primorial t).totient : ℕ) : ℝ) / t)
        / (primorial T : ℝ))
    (g := fun n => ST T n) (by
      unfold ST
      rw [hsum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel_left]
      field_simp
      exact le_rfl)
  have hn0T : T + 1 ≤ n0 := (Finset.mem_Ico.mp hn0).1
  rw [C_eq] at hle
  refine ⟨primorial T, hL, n0, fun k => ?_⟩
  calc B ≤ C T := hT
    _ ≤ ST T n0 := hle
    _ = ST T (n0 + k * primorial T) := (ST_periodic_mul T n0 k (by omega)).symm
    _ ≤ partialSum (n0 + k * primorial T) := trunc_le T _ (by nlinarith [hL])

/-- **Positive lower density (counting form).** For every `B` there are `P > 0` and `n₀` such that
for all `k`, at least `k` of the `n < n₀ + k·P` satisfy `partialSum n ≥ B`. -/
theorem lower_density (B : ℝ) :
    ∃ P > 0, ∃ n0, ∀ k : ℕ, k ≤ #{n ∈ range (n0 + k * P) | B ≤ partialSum n} := by
  classical
  obtain ⟨P, hP, n0, h⟩ := residue_class B
  refine ⟨P, hP, n0, fun k => ?_⟩
  calc k = #((range k).image (fun i => n0 + i * P)) := by
        rw [Finset.card_image_of_injective _ (fun a b hab => by
          have : a * P = b * P := by simpa using hab
          exact Nat.eq_of_mul_eq_mul_right hP this), card_range]
    _ ≤ #{n ∈ range (n0 + k * P) | B ≤ partialSum n} := by
        apply card_le_card
        intro n hn
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
        rw [Finset.mem_range] at hi
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by nlinarith, h i⟩

end E460Gap


namespace E460Obstruction
open Finset E460Rough E460Gap

lemma prime_dvd_primorial {p t : ℕ} (hp : p.Prime) (hpt : p ≤ t) : p ∣ primorial t := by
  unfold primorial
  apply Finset.dvd_prod_of_mem
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, hp⟩

/-- **(1)** If `P_T ∣ n` and `n > T ≥ 1`, the truncated rough sum is exactly `1`. -/
theorem ST_eq_one (T n : ℕ) (hT : 1 ≤ T) (hTn : T < n) (hdvd : primorial T ∣ n) :
    E460Gap.ST T n = 1 := by
  unfold E460Gap.ST
  rw [Finset.sum_eq_single 1]
  · have h1 : primorial 1 = 1 := by decide
    simp [h1]
  · intro t ht ht1
    have ht2 : 2 ≤ t := by have := (Finset.mem_Icc.mp ht).1; omega
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hp := Nat.minFac_prime (show t ≠ 1 by omega)
    have hpt : t.minFac ≤ t := Nat.minFac_le (by omega)
    have hpn : t.minFac ∣ n := (prime_dvd_primorial hp (by omega)).trans hdvd
    have hpd : t.minFac ∣ n - t := Nat.dvd_sub hpn (Nat.minFac_dvd t)
    rw [if_neg]
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (prime_dvd_primorial hp hpt) hpd
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩) h

/-- **(2)** If `P_T ∣ n`, every rough offset `t ∈ R n` (any size) is coprime to `P_T`. -/
theorem rough_coprime (T n t : ℕ) (hdvd : primorial T ∣ n) (ht : t ∈ R n) :
    Nat.Coprime (primorial T) t := by
  obtain ⟨h1, h2, h3⟩ := mem_R ht
  apply Nat.coprime_of_dvd
  intro p hp hpP hpt
  have hpn : p ∣ n := hpP.trans hdvd
  have hpd : p ∣ n - t := Nat.dvd_sub hpn hpt
  have hle : p ≤ t := Nat.le_of_dvd (by omega) hpt
  have := h3 p hp hpd
  omega

end E460Obstruction



namespace E460CRT
open Finset

lemma coprime_mod_iff (Q x : ℕ) : Nat.Coprime Q x ↔ Nat.Coprime Q (x % Q) := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm Q (x % Q), ← Nat.gcd_rec]

/-- One block of `Q` consecutive `k`: exactly `φ(Q)` values make `c + k·A` coprime to `Q`. -/
lemma block (A Q c K : ℕ) (hQ : 0 < Q) (hAQ : Nat.Coprime A Q) :
    #{k ∈ Ico K (K + Q) | Nat.Coprime Q (c + k * A)} = Q.totient := by
  set f : ℕ → ℕ := fun k => (c + k * A) % Q with hf
  have hinj : Set.InjOn f (Ico K (K + Q)) := by
    intro k1 h1 k2 h2 h12
    simp only [coe_Ico, Set.mem_Ico] at h1 h2
    have hm : c + k1 * A ≡ c + k2 * A [MOD Q] := h12
    have hm2 : k1 * A ≡ k2 * A [MOD Q] := Nat.ModEq.add_left_cancel' c hm
    have hm3 : k1 ≡ k2 [MOD Q] := Nat.ModEq.cancel_right_of_coprime (by
      rw [Nat.gcd_comm]; exact hAQ) hm2
    obtain ⟨a, rfl⟩ : ∃ a, k1 = K + a := ⟨k1 - K, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, k2 = K + b := ⟨k2 - K, by omega⟩
    have hab : a ≡ b [MOD Q] := Nat.ModEq.add_left_cancel' K hm3
    have := hab
    unfold Nat.ModEq at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have himg : (Ico K (K + Q)).image f = range Q := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨k, -, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ hQ)
    · rw [card_image_of_injOn hinj, card_range, Nat.card_Ico]; omega
  calc #{k ∈ Ico K (K + Q) | Nat.Coprime Q (c + k * A)}
      = #{k ∈ Ico K (K + Q) | Nat.Coprime Q (f k)} := by
        congr 1; apply filter_congr; intro k _; exact coprime_mod_iff Q _
    _ = #(((Ico K (K + Q)).image f).filter (fun y => Nat.Coprime Q y)) := by
        rw [filter_image, card_image_of_injOn (hinj.mono (filter_subset _ _))]
    _ = Q.totient := by rw [himg, Nat.totient_eq_card_coprime]

/-- **Conditional residue count (CRT).** For coprime `A, Q`, any `c` and start `K₀`, over `m·Q`
consecutive `k`, the number of `k` with `A·Q` coprime to `c + k·A` is `m·φ(Q)` if `A` is coprime to
`c`, and `0` otherwise. -/
theorem crt_count (A Q c K0 m : ℕ) (hQ : 0 < Q) (hAQ : Nat.Coprime A Q) :
    #{k ∈ Ico K0 (K0 + m * Q) | Nat.Coprime (A * Q) (c + k * A)} =
      if Nat.Coprime A c then m * Q.totient else 0 := by
  have hsplit : ∀ k, Nat.Coprime (A * Q) (c + k * A) ↔ Nat.Coprime A c ∧ Nat.Coprime Q (c + k * A) := by
    intro k; rw [Nat.coprime_mul_iff_left, Nat.coprime_add_mul_right_right]
  split_ifs with hc
  · have hfc : (Ico K0 (K0 + m * Q)).filter (fun k => Nat.Coprime (A * Q) (c + k * A)) =
        (Ico K0 (K0 + m * Q)).filter (fun k => Nat.Coprime Q (c + k * A)) :=
      filter_congr (fun k _ => by rw [hsplit]; exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩)
    rw [hfc]
    clear hfc
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show K0 + (m + 1) * Q = (K0 + m * Q) + Q by ring,
        ← Finset.Ico_union_Ico_eq_Ico (b := K0 + m * Q) (by omega) (by omega), Finset.filter_union,
        Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
        ih, block A Q c _ hQ hAQ]
      ring
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ h
    exact hc ((hsplit k).mp h).1

end E460CRT


namespace E460CRTPrimorial
open Finset E460CRT

lemma mem_primesLE {p n : ℕ} : p ∈ Nat.primesLE n ↔ p ≤ n ∧ p.Prime := by
  unfold Nat.primesLE; rw [Nat.mem_primesBelow]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

/-- `Q_t`: the product of the primes in `(R, t]`. -/
def Qt (R t : ℕ) : ℕ := ∏ p ∈ (Nat.primesLE t).filter (fun p => R < p), p

lemma split (R t : ℕ) (h : R ≤ t) : primorial t = primorial R * Qt R t := by
  unfold Qt
  rw [primorial_eq_prod_primesLE, primorial_eq_prod_primesLE,
    ← Finset.prod_filter_mul_prod_filter_not (Nat.primesLE t) (fun p => p ≤ R)]
  congr 2
  · ext p; simp only [mem_filter, mem_primesLE]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, h1⟩
  · ext p; simp only [mem_filter, not_le]

lemma coprime_split (R t : ℕ) : Nat.Coprime (primorial R) (Qt R t) := by
  unfold Qt
  rw [primorial_eq_prod_primesLE]
  apply Nat.Coprime.prod_right
  intro p hp
  apply Nat.Coprime.prod_left
  intro q hq
  obtain ⟨hpt, hpp⟩ := mem_primesLE.mp (mem_filter.mp hp).1
  have hRp := (mem_filter.mp hp).2
  obtain ⟨hqR, hqp⟩ := mem_primesLE.mp hq
  exact (Nat.coprime_primes hqp hpp).mpr (by omega)

/-- **Conditional residue count for a primorial class.** For `R ≤ t ≤ T`, `t ≤ r` and any start `K₀`:
among the `P_T / P_R` consecutive `k`, the number with `n = r + k·P_R` making `n − t` coprime to `P_t`
(i.e. `t`-rough) is `(P_T / P_t)·φ(Q_t)` if `gcd(P_R, r − t) = 1`, and `0` otherwise. -/
theorem primorial_class (R t T r K0 : ℕ) (hRt : R ≤ t) (htT : t ≤ T) (hr : t ≤ r) :
    #{k ∈ Ico K0 (K0 + primorial T / primorial R) | Nat.Coprime (primorial t) (r + k * primorial R - t)} =
      if Nat.Coprime (primorial R) (r - t) then (primorial T / primorial t) * (Qt R t).totient else 0 := by
  have hQpos : 0 < Qt R t := Finset.prod_pos (fun p hp => (mem_primesLE.mp (mem_filter.mp hp).1).2.pos)
  have hsp := split R t hRt
  obtain ⟨q, hq⟩ : primorial t ∣ primorial T := by
    unfold primorial
    apply Finset.prod_dvd_prod_of_subset
    intro p
    simp only [Finset.mem_filter, Finset.mem_range]
    intro hp
    exact ⟨by omega, hp.2⟩
  have hRpos : 0 < primorial R := primorial_pos R
  have hlen : primorial T / primorial R = q * Qt R t := by
    rw [hq, hsp, show primorial R * Qt R t * q = primorial R * (q * Qt R t) by ring,
      Nat.mul_div_cancel_left _ hRpos]
  have hq' : primorial T / primorial t = q := by
    rw [hq]; exact Nat.mul_div_cancel_left _ (primorial_pos t)
  rw [hlen, hq', ← crt_count (primorial R) (Qt R t) (r - t) K0 q hQpos (coprime_split R t), hsp]
  congr 1
  apply filter_congr
  intro k _
  rw [show r + k * primorial R - t = r - t + k * primorial R by omega]

end E460CRTPrimorial

namespace E460Class
open Finset E460Final E460CRTPrimorial

/-- **Mertens bound for the class factor.** There is `c > 0` with `φ(Q_t)/Q_t ≥ c / log t` for all
`R ≤ t`, `t ≥ 2`, where `Q_t = ∏_{R<p≤t} p`. -/
theorem Qt_mertens : ∃ c : ℝ, 0 < c ∧ ∀ R t : ℕ, R ≤ t → 2 ≤ t →
    c / Real.log t ≤ ((Qt R t).totient : ℝ) / (Qt R t : ℝ) := by
  obtain ⟨c, hc, hb⟩ := mertens_lower
  refine ⟨c, hc, fun R t hRt ht => (hb t ht).trans ?_⟩
  have hsp := split R t hRt
  have htot : (primorial t).totient = (primorial R).totient * (Qt R t).totient := by
    rw [hsp]; exact Nat.totient_mul (coprime_split R t)
  have hRpos : (0 : ℝ) < primorial R := by exact_mod_cast primorial_pos R
  have hQpos : (0 : ℝ) < Qt R t := by
    exact_mod_cast Finset.prod_pos (fun p hp => (mem_primesLE.mp (mem_filter.mp hp).1).2.pos)
  have hR1 : ((primorial R).totient : ℝ) / (primorial R : ℝ) ≤ 1 := by
    rw [div_le_one hRpos]; exact_mod_cast Nat.totient_le _
  have hQ0 : 0 ≤ ((Qt R t).totient : ℝ) / (Qt R t : ℝ) := by positivity
  calc ((primorial t).totient : ℝ) / (primorial t : ℝ)
      = ((primorial R).totient : ℝ) / (primorial R : ℝ) * (((Qt R t).totient : ℝ) / (Qt R t : ℝ)) := by
        rw [htot, hsp]; push_cast; field_simp
    _ ≤ 1 * (((Qt R t).totient : ℝ) / (Qt R t : ℝ)) := mul_le_mul_of_nonneg_right hR1 hQ0
    _ = _ := one_mul _

end E460Class


namespace E460AP
open Finset Filter E460Mertens

lemma integral_g_gen (x0 x1 : ℝ) (h0 : 2 ≤ x0) (h01 : x0 ≤ x1) :
    ∫ x in x0..x1, g x = Real.log (Real.log x1) - Real.log (Real.log x0) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.log (Real.log x)) ?_ ?_
  · intro x hx
    rw [Set.uIcc_of_le h01] at hx
    have hx2 : 2 ≤ x := le_trans h0 hx.1
    have hl : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hd := (Real.hasDerivAt_log (by linarith : x ≠ 0)).log hl
    have hx0 : x ≠ 0 := by linarith
    have hg : g x = x⁻¹ / Real.log x := by unfold g; field_simp
    rw [hg]; exact hd
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h01]
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_id.mul (Real.continuousOn_log.mono (fun x hx => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h; have := hx.1; rw [h] at this; linarith))
    · intro x hx
      have h1 : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
      have h2 : 0 < x := by linarith [hx.1]
      positivity

/-- **Divergence along an arithmetic progression.** For `a ≥ 2`, `M ≥ 1`:
`∑_{j<N} 1/((a + jM) log (a + jM)) → ∞`. -/
theorem ap_tendsto (a M : ℕ) (ha : 2 ≤ a) (hM : 1 ≤ M) :
    Tendsto (fun N : ℕ => ∑ j ∈ range N, g ((a : ℝ) + (M : ℝ) * j)) atTop atTop := by
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (M : ℝ) ≠ 0 := by linarith
  have hanti : ∀ N : ℕ, AntitoneOn (fun y : ℝ => g ((a : ℝ) + (M : ℝ) * y)) (Set.Icc 0 (0 + N)) := by
    intro N x hx y hy hxy
    simp only [Set.mem_Icc] at hx hy
    have hgx : 2 ≤ (a : ℝ) + M * x := by nlinarith
    have hxy' : (a : ℝ) + M * x ≤ a + M * y := by nlinarith
    unfold g
    have hlx : 0 < Real.log ((a : ℝ) + M * x) := Real.log_pos (by linarith)
    have hl : Real.log ((a : ℝ) + M * x) ≤ Real.log ((a : ℝ) + M * y) := Real.log_le_log (by linarith) hxy'
    apply one_div_le_one_div_of_le (mul_pos (by linarith) hlx)
    exact mul_le_mul hxy' hl hlx.le (by linarith)
  have hbound : ∀ N : ℕ, (M : ℝ)⁻¹ * (Real.log (Real.log ((a : ℝ) + M * N)) - Real.log (Real.log a)) ≤
      ∑ j ∈ range N, g ((a : ℝ) + (M : ℝ) * j) := by
    intro N
    have h1 := (hanti N).integral_le_sum
    simp only [zero_add] at h1
    rw [intervalIntegral.integral_comp_add_mul (fun x => g x) hM0, mul_zero, add_zero,
      integral_g_gen _ _ haR (by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]), smul_eq_mul] at h1
    exact h1
  have hlim : Tendsto (fun N : ℕ => (M : ℝ)⁻¹ *
      (Real.log (Real.log ((a : ℝ) + M * N)) - Real.log (Real.log a))) atTop atTop := by
    apply Tendsto.const_mul_atTop (inv_pos.mpr (by linarith))
    have h := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left _ (a : ℝ)
        (Tendsto.const_mul_atTop (by linarith : (0 : ℝ) < M) tendsto_natCast_atTop_atTop)))
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-Real.log (Real.log a)) h
  exact tendsto_atTop_mono hbound hlim

end E460AP


namespace E460ClassFull
open Finset Filter E460Gap E460CRT E460CRTPrimorial E460Class E460AP

set_option maxHeartbeats 1000000 in
/-- **Unboundedness in every primorial residue class.** For every `R`, `r`, `B` and `N₀` there is
`n ≥ N₀` with `n ≡ r (mod P_R)` and `partialSum n ≥ B`. -/
theorem class_unbounded (R r : ℕ) (B : ℝ) (N0 : ℕ) :
    ∃ n ≥ N0, n % primorial R = r % primorial R ∧ B ≤ OMA.S_erdos_460.partialSum n := by
  classical
  set A := primorial R with hA
  have hApos : 0 < A := primorial_pos R
  obtain ⟨c, hc, hQ⟩ := Qt_mertens
  -- the progression of offsets t_j = a + jA with a ≡ r − 1 (mod A), a ≥ R + 2
  set u := r % A with hu
  set v := (u + A - 1) % A with hv
  set a := v + A * (R + 2) with ha
  have ha2 : R + 2 ≤ a := by have : R + 2 ≤ A * (R + 2) := Nat.le_mul_of_pos_left _ hApos; omega
  -- choose J
  have hT := ap_tendsto a A (by omega) hApos
  obtain ⟨J, hJ⟩ := ((hT.eventually_ge_atTop (B / c)).and (eventually_ge_atTop 1)).exists
  set T := a + J * A with hTdef
  set r' := u + A * (N0 + T + 1) with hr'
  have hr'T : T < r' := by have : N0 + T + 1 ≤ A * (N0 + T + 1) := Nat.le_mul_of_pos_left _ hApos; omega
  have hr'N : N0 ≤ r' := by have : N0 + T + 1 ≤ A * (N0 + T + 1) := Nat.le_mul_of_pos_left _ hApos; omega
  set L := primorial T / A with hL
  -- per-offset facts
  have hfacts : ∀ j ∈ range J,
      let t := a + j * A
      R ≤ t ∧ t ≤ T ∧ t ≤ r' ∧ 2 ≤ t ∧ Nat.Coprime A (r' - t) := by
    intro j hj
    rw [mem_range] at hj
    have hjA : j * A ≤ J * A := Nat.mul_le_mul_right _ hj.le
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    -- r' − t ≡ 1 (mod A)
    obtain ⟨w, hw⟩ : ∃ w, w = (u + A - 1) / A := ⟨_, rfl⟩
    have hvw : v + A * w = u + A - 1 := by rw [hw]; exact Nat.mod_add_div _ _
    have hu' : u < A := Nat.mod_lt _ hApos
    have hle : a + j * A ≤ r' := by omega
    have hmod : 1 ≡ r' - (a + j * A) [MOD A] := by
      rw [Nat.modEq_iff_dvd]
      refine ⟨(w : ℤ) - 1 + (N0 + T + 1) - (R + 2) - j, ?_⟩
      have hvw' : (v : ℤ) + A * (w : ℤ) = u + A - 1 := by
        have := congrArg (fun z : ℕ => (z : ℤ)) hvw
        simp only [Nat.cast_add, Nat.cast_mul] at this
        rw [this, Nat.cast_sub (by omega)]; push_cast; ring
      have hcast : ((r' - (a + j * A) : ℕ) : ℤ) = (u : ℤ) + A * (N0 + T + 1) - (v + A * (R + 2) + j * A) := by
        rw [Nat.cast_sub hle, hr', ha]; push_cast; ring
      rw [hcast]
      linear_combination -hvw'
    rw [coprime_mod_iff, ← (hmod : 1 % A = (r' - (a + j * A)) % A), ← coprime_mod_iff]
    exact Nat.coprime_one_right A
  -- lower bound for ST on the class
  have hSTlow : ∀ n : ℕ, (∑ j ∈ range J,
      (if (primorial (a + j * A)).Coprime (n - (a + j * A)) then (1 : ℝ) / ((a + j * A : ℕ) : ℝ) else 0))
      ≤ E460Gap.ST T n := by
    intro n
    unfold E460Gap.ST
    have hinj : Set.InjOn (fun j => a + j * A) (range J) := by
      intro x _ y _ hxy
      have hxy' : a + x * A = a + y * A := hxy
      have : x * A = y * A := by omega
      exact Nat.eq_of_mul_eq_mul_right hApos this
    rw [← Finset.sum_image (f := fun t => if (primorial t).Coprime (n - t) then (1 : ℝ) / (t : ℝ) else 0) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
      have := hfacts j hj
      exact mem_Icc.mpr ⟨by omega, this.2.1⟩
    · intro t _ _; split_ifs <;> positivity
  -- each offset contributes at least L·c·g(t_j) to the class sum
  have hcontrib : ∀ j ∈ range J,
      (L : ℝ) * (c * E460Mertens.g ((a : ℝ) + (A : ℝ) * j)) ≤
        ∑ k ∈ range L, (if (primorial (a + j * A)).Coprime (r' + k * A - (a + j * A))
          then (1 : ℝ) / ((a + j * A : ℕ) : ℝ) else 0) := by
    intro j hj
    obtain ⟨hR, hTt, hr't, h2, hcop⟩ := hfacts j hj
    set t := a + j * A with ht
    have hcount := primorial_class R t T r' 0 hR hTt hr't
    rw [if_pos hcop, zero_add] at hcount
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.range_eq_Ico, hcount]
    obtain ⟨m, hm⟩ := E460Avg.primorial_dvd hTt
    have hsp := split R t hR
    have hQpos : 0 < Qt R t := Finset.prod_pos (fun p hp => (mem_primesLE.mp (mem_filter.mp hp).1).2.pos)
    have hm' : primorial T / primorial t = m := by rw [hm]; exact Nat.mul_div_cancel_left _ (primorial_pos t)
    have hLm : L = Qt R t * m := by
      rw [hL, hm, hsp, show A * Qt R t * m = A * (Qt R t * m) by ring]; exact Nat.mul_div_cancel_left _ hApos
    rw [hm', hLm]
    have hb := hQ R t hR h2
    have htR : (2 : ℝ) ≤ t := by exact_mod_cast h2
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have hQR : (0 : ℝ) < Qt R t := by exact_mod_cast hQpos
    have hcast : ((a : ℝ) + (A : ℝ) * j) = (t : ℝ) := by rw [ht]; push_cast; ring
    rw [hcast]
    unfold E460Mertens.g
    rw [div_le_div_iff₀ (by positivity) hQR] at hb
    push_cast
    have htpos : (0 : ℝ) < t := by linarith
    rw [show ((Qt R t : ℝ) * m) * (c * (1 / ((t : ℝ) * Real.log t))) =
        (m / t) * (c * Qt R t / Real.log t) by field_simp]
    rw [show ((m : ℝ) * ((Qt R t).totient : ℝ)) * (1 / (t : ℝ)) = (m / t) * ((Qt R t).totient : ℝ) by
      field_simp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ hlt]; linarith
  -- pigeonhole over the class period
  have hLpos : 0 < L := by
    obtain ⟨m, hm⟩ := E460Avg.primorial_dvd (show R ≤ T by omega)
    rw [hL, hm]; rw [Nat.mul_div_cancel_left _ hApos]
    exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hm; exact (primorial_pos T).ne' hm)
  have hne : (range L).Nonempty := ⟨0, mem_range.mpr hLpos⟩
  have hsum : ∑ _k ∈ range L, B ≤ ∑ k ∈ range L, E460Gap.ST T (r' + k * A) := by
    rw [Finset.sum_const, card_range, nsmul_eq_mul]
    calc (L : ℝ) * B ≤ (L : ℝ) * (c * ∑ j ∈ range J, E460Mertens.g ((a : ℝ) + (A : ℝ) * j)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := hJ.1
          rw [div_le_iff₀ hc] at this; linarith
      _ = ∑ j ∈ range J, (L : ℝ) * (c * E460Mertens.g ((a : ℝ) + (A : ℝ) * j)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ ∑ j ∈ range J, ∑ k ∈ range L, (if (primorial (a + j * A)).Coprime (r' + k * A - (a + j * A))
            then (1 : ℝ) / ((a + j * A : ℕ) : ℝ) else 0) := Finset.sum_le_sum hcontrib
      _ = ∑ k ∈ range L, ∑ j ∈ range J, (if (primorial (a + j * A)).Coprime (r' + k * A - (a + j * A))
            then (1 : ℝ) / ((a + j * A : ℕ) : ℝ) else 0) := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun k _ => hSTlow _
  obtain ⟨k, -, hk⟩ := Finset.exists_le_of_sum_le hne hsum
  refine ⟨r' + k * A, by omega, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_right, hr', Nat.add_mul_mod_self_left, Nat.mod_mod]
  · exact hk.trans (trunc_le T _ (by omega))

end E460ClassFull


namespace E460Modulus
open Finset Filter E460Gap E460CRT E460CRTPrimorial E460Class E460AP

lemma coprime_step_Q (M t : ℕ) (hM : 0 < M) : Nat.Coprime (M * primorial M) (Qt M t) := by
  apply Nat.Coprime.mul_left _ (coprime_split M t)
  unfold Qt
  apply Nat.Coprime.prod_right
  intro p hp
  have hMp := (mem_filter.mp hp).2
  have hpp := (mem_primesLE.mp (mem_filter.mp hp).1).2
  exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hpp).mpr
    (fun h => by have := Nat.le_of_dvd hM h; omega))

/-- **Every modulus, whole progression.** For every `M > 0`, residue `r`, bound `B` and `N₀` there are
`n₀ ≥ N₀` with `n₀ ≡ r (mod M)` and a step `P` with `M ∣ P` such that `partialSum (n₀ + k·P) ≥ B`
for all `k`. -/
theorem modulus_progression (M r : ℕ) (hM : 0 < M) (B : ℝ) (N0 : ℕ) :
    ∃ n0 ≥ N0, ∃ P > 0, n0 % M = r % M ∧ M ∣ P ∧
      ∀ k : ℕ, B ≤ OMA.S_erdos_460.partialSum (n0 + k * P) := by
  classical
  set A := M * primorial M with hA
  have hApos : 0 < A := Nat.mul_pos hM (primorial_pos M)
  obtain ⟨c, hc, hQ⟩ := Qt_mertens
  set u := r % A with hu
  set v := (u + A - 1) % A with hv
  set a := v + A * (M + 2) with ha
  have ha2 : M + 2 ≤ a := by have : M + 2 ≤ A * (M + 2) := Nat.le_mul_of_pos_left _ hApos; omega
  have hT := ap_tendsto a A (by omega) hApos
  obtain ⟨J, hJ⟩ := ((hT.eventually_ge_atTop (B / c)).and (eventually_ge_atTop 1)).exists
  set T := a + J * A with hTdef
  set r' := u + A * (N0 + T + 1) with hr'
  have hr'T : T < r' := by have : N0 + T + 1 ≤ A * (N0 + T + 1) := Nat.le_mul_of_pos_left _ hApos; omega
  have hr'N : N0 ≤ r' := by have : N0 + T + 1 ≤ A * (N0 + T + 1) := Nat.le_mul_of_pos_left _ hApos; omega
  set K := primorial T with hK
  have hfacts : ∀ j ∈ range J,
      let t := a + j * A
      M ≤ t ∧ t ≤ T ∧ t ≤ r' ∧ 2 ≤ t ∧ Nat.Coprime A (r' - t) := by
    intro j hj
    rw [mem_range] at hj
    have hjA : j * A ≤ J * A := Nat.mul_le_mul_right _ hj.le
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    obtain ⟨w, hw⟩ : ∃ w, w = (u + A - 1) / A := ⟨_, rfl⟩
    have hvw : v + A * w = u + A - 1 := by rw [hw]; exact Nat.mod_add_div _ _
    have hu' : u < A := Nat.mod_lt _ hApos
    have hle : a + j * A ≤ r' := by omega
    have hmod : 1 ≡ r' - (a + j * A) [MOD A] := by
      rw [Nat.modEq_iff_dvd]
      refine ⟨(w : ℤ) - 1 + (N0 + T + 1) - (M + 2) - j, ?_⟩
      have hvw' : (v : ℤ) + A * (w : ℤ) = u + A - 1 := by
        have := congrArg (fun z : ℕ => (z : ℤ)) hvw
        simp only [Nat.cast_add, Nat.cast_mul] at this
        rw [this, Nat.cast_sub (by omega)]; push_cast; ring
      have hcast : ((r' - (a + j * A) : ℕ) : ℤ) = (u : ℤ) + A * (N0 + T + 1) - (v + A * (M + 2) + j * A) := by
        rw [Nat.cast_sub hle, hr', ha]; push_cast; ring
      rw [hcast]
      linear_combination -hvw'
    rw [coprime_mod_iff, ← (hmod : 1 % A = (r' - (a + j * A)) % A), ← coprime_mod_iff]
    exact Nat.coprime_one_right A
  have hSTlow : ∀ n : ℕ, (∑ j ∈ range J,
      (if (primorial (a + j * A)).Coprime (n - (a + j * A)) then (1 : ℝ) / ((a + j * A : ℕ) : ℝ) else 0))
      ≤ E460Gap.ST T n := by
    intro n
    unfold E460Gap.ST
    have hinj : Set.InjOn (fun j => a + j * A) (range J) := by
      intro x _ y _ hxy
      have hxy' : a + x * A = a + y * A := hxy
      have : x * A = y * A := by omega
      exact Nat.eq_of_mul_eq_mul_right hApos this
    rw [← Finset.sum_image (f := fun t => if (primorial t).Coprime (n - t) then (1 : ℝ) / (t : ℝ) else 0) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
      have := hfacts j hj
      exact mem_Icc.mpr ⟨by omega, this.2.1⟩
    · intro t _ _; split_ifs <;> positivity
  have hcontrib : ∀ j ∈ range J,
      (K : ℝ) * (c * E460Mertens.g ((a : ℝ) + (A : ℝ) * j)) ≤
        ∑ k ∈ range K, (if (primorial (a + j * A)).Coprime (r' + k * A - (a + j * A))
          then (1 : ℝ) / ((a + j * A : ℕ) : ℝ) else 0) := by
    intro j hj
    obtain ⟨hR, hTt, hr't, h2, hcop⟩ := hfacts j hj
    set t := a + j * A with ht
    have hQpos : 0 < Qt M t := Finset.prod_pos (fun p hp => (mem_primesLE.mp (mem_filter.mp hp).1).2.pos)
    have hsp := split M t hR
    obtain ⟨m, hm⟩ := E460Avg.primorial_dvd hTt
    have hKQ : K = Qt M t * (primorial M * m) := by rw [hK, hm, hsp]; ring
    have hKdiv : K / Qt M t * Qt M t = K := by
      rw [hKQ, Nat.mul_div_cancel_left _ hQpos]; ring
    have hcrt := crt_count A (Qt M t) (r' - t) 0 (K / Qt M t) hQpos (coprime_step_Q M t hM)
    rw [if_pos hcop, zero_add, hKdiv] at hcrt
    have hsub : (Ico 0 K).filter (fun k => Nat.Coprime (A * Qt M t) (r' - t + k * A)) ⊆
        (range K).filter (fun k => (primorial t).Coprime (r' + k * A - t)) := by
      intro k hk
      rw [mem_filter, Finset.mem_Ico] at hk
      rw [mem_filter, mem_range]
      refine ⟨hk.1.2, ?_⟩
      rw [show r' + k * A - t = r' - t + k * A by omega, hsp]
      apply Nat.Coprime.coprime_dvd_left _ hk.2
      exact Nat.mul_dvd_mul_right (Dvd.intro_left _ hA.symm) _
    have hcard := card_le_card hsub
    rw [hcrt] at hcard
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hb := hQ M t hR h2
    have htR : (2 : ℝ) ≤ t := by exact_mod_cast h2
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have hQR : (0 : ℝ) < Qt M t := by exact_mod_cast hQpos
    have hcast : ((a : ℝ) + (A : ℝ) * j) = (t : ℝ) := by rw [ht]; push_cast; ring
    rw [hcast]
    unfold E460Mertens.g
    rw [div_le_div_iff₀ (by positivity) hQR] at hb
    obtain ⟨m', hm'⟩ : ∃ m', K / Qt M t = m' := ⟨_, rfl⟩
    rw [hm'] at hKdiv hcard
    have hKm : (K : ℝ) = (m' : ℝ) * Qt M t := by
      have := congrArg (fun z : ℕ => (z : ℝ)) hKdiv; push_cast at this; linarith
    have htpos : (0 : ℝ) < t := by linarith
    have hm'0 : (0 : ℝ) ≤ (m' : ℝ) / t := div_nonneg (Nat.cast_nonneg _) htpos.le
    have hcardR : (((m' * (Qt M t).totient : ℕ)) : ℝ) ≤
        ((#((range K).filter (fun k => (primorial t).Coprime (r' + k * A - t))) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcard
    calc (K : ℝ) * (c * (1 / ((t : ℝ) * Real.log t)))
        = ((m' : ℝ) / t) * (c * Qt M t / Real.log t) := by rw [hKm]; field_simp
      _ ≤ ((m' : ℝ) / t) * ((Qt M t).totient : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hm'0
          rw [div_le_iff₀ hlt]; linarith
      _ = ((m' * (Qt M t).totient : ℕ) : ℝ) * (1 / (t : ℝ)) := by push_cast; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcardR (one_div_nonneg.mpr htpos.le)
  have hKpos : 0 < K := primorial_pos T
  have hne : (range K).Nonempty := ⟨0, mem_range.mpr hKpos⟩
  have hsum : ∑ _k ∈ range K, B ≤ ∑ k ∈ range K, E460Gap.ST T (r' + k * A) := by
    rw [Finset.sum_const, card_range, nsmul_eq_mul]
    calc (K : ℝ) * B ≤ (K : ℝ) * (c * ∑ j ∈ range J, E460Mertens.g ((a : ℝ) + (A : ℝ) * j)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := hJ.1
          rw [div_le_iff₀ hc] at this; linarith
      _ = ∑ j ∈ range J, (K : ℝ) * (c * E460Mertens.g ((a : ℝ) + (A : ℝ) * j)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ ∑ j ∈ range J, ∑ k ∈ range K, (if (primorial (a + j * A)).Coprime (r' + k * A - (a + j * A))
            then (1 : ℝ) / ((a + j * A : ℕ) : ℝ) else 0) := Finset.sum_le_sum hcontrib
      _ = ∑ k ∈ range K, ∑ j ∈ range J, (if (primorial (a + j * A)).Coprime (r' + k * A - (a + j * A))
            then (1 : ℝ) / ((a + j * A : ℕ) : ℝ) else 0) := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun k _ => hSTlow _
  obtain ⟨k, -, hk⟩ := Finset.exists_le_of_sum_le hne hsum
  set n0 := r' + k * A with hn0
  have hMA : M ∣ A := Dvd.intro _ hA.symm
  refine ⟨n0, by omega, M * K, Nat.mul_pos hM hKpos, ?_, Dvd.intro _ rfl, fun k' => ?_⟩
  · have hexp : n0 = u + (primorial M * (N0 + T + 1) + primorial M * k) * M := by
      rw [hn0, hr', hA]; ring
    rw [hexp, Nat.add_mul_mod_self_right, hu, Nat.mod_mod_of_dvd _ hMA]
  · have hper := ST_periodic_mul T n0 (k' * M) (by omega)
    rw [show k' * M * primorial T = k' * (M * K) by rw [hK]; ring] at hper
    calc B ≤ E460Gap.ST T n0 := hk
      _ = E460Gap.ST T (n0 + k' * (M * K)) := hper.symm
      _ ≤ _ := trunc_le T _ (by omega)

/-- Corollary: unbounded in every residue class modulo every `M > 0`. -/
theorem modulus_unbounded (M r : ℕ) (hM : 0 < M) (B : ℝ) (N0 : ℕ) :
    ∃ n ≥ N0, n % M = r % M ∧ B ≤ OMA.S_erdos_460.partialSum n := by
  obtain ⟨n0, hn0, P, -, hr, -, h⟩ := modulus_progression M r hM B N0
  exact ⟨n0, hn0, hr, by simpa using h 0⟩

end E460Modulus


/-!
# Erdős 460 on highly divisible `n`: why prime-charging cannot extend the window

The term `a₁ = 1` is always selected, so its complement `n - 1` is a blocker. A single blocker may own
arbitrarily many primes `r > T`. By CRT, `primorial T ∣ n` is compatible with `r ∣ n - 1` for every prime
`r ∈ (T, X]`; then every prime `p` whose `p - 1` has a prime factor in `(T, X]` is rejected.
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


/-! ## Forcing on the CRT families: complements whose prime factors are too large to be blocked -/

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


/-- **General forcing lemma.** Assume every prime `q ≤ X` divides `n` or `n - 1` ("`n` and `n - 1` own all primes
`≤ X`"). Let `1 ≤ b < n` with `m = n - b` coprime to `n` and to `n - 1`, and suppose that for every prime `r ∣ m`,
every multiplier `k ≥ 2` with `r·k ≤ n` has a prime factor `≤ X`. Then `b` is a term of `a n`. -/
theorem forced_general (n X b : ℕ) (hb1 : 1 ≤ b) (hbn : b < n)
    (hown : ∀ q : ℕ, q.Prime → q ≤ X → (q : ℤ) ∣ (n : ℤ) ∨ (q : ℤ) ∣ (n : ℤ) - 1)
    (hc0 : Int.gcd ((n : ℤ) - (b : ℤ)) (n : ℤ) = 1) (hc1 : Int.gcd ((n : ℤ) - (b : ℤ)) ((n : ℤ) - 1) = 1)
    (hk : ∀ r : ℕ, r.Prime → r ∣ n - b → ∀ k : ℕ, 2 ≤ k → r * k ≤ n → ∃ q : ℕ, q.Prime ∧ q ≤ X ∧ q ∣ k) :
    ∃ k, a n k = b := by
  have hc : ∀ i, a n i < b → Int.gcd ((n : ℤ) - (b : ℤ)) ((n : ℤ) - ((a n i : ℕ) : ℤ)) = 1 := by
    intro i hi
    set b' := a n i with hb'
    by_contra hg
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hg
    have hr1 : (r : ℤ) ∣ (n : ℤ) - (b : ℤ) := (Int.natCast_dvd_natCast.mpr hrd).trans (Int.gcd_dvd_left _ _)
    have hr2 : (r : ℤ) ∣ (n : ℤ) - (b' : ℤ) := (Int.natCast_dvd_natCast.mpr hrd).trans (Int.gcd_dvd_right _ _)
    have kill : ∀ y : ℤ, (r : ℤ) ∣ y → Int.gcd ((n : ℤ) - (b : ℤ)) y = 1 → False := by
      intro y hy hcop
      have h3 : (r : ℤ) ∣ ((Int.gcd ((n : ℤ) - (b : ℤ)) y : ℕ) : ℤ) := Int.dvd_coe_gcd hr1 hy
      rw [hcop] at h3
      have : r ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h3)
      exact hr.one_lt.ne' (Nat.dvd_one.mp this)
    by_cases e0 : b' = 0
    · rw [e0] at hr2; exact kill _ (by simpa using hr2) hc0
    by_cases e1 : b' = 1
    · rw [e1] at hr2; exact kill _ (by simpa using hr2) hc1
    have hcop : Int.gcd ((n : ℤ) - (b' : ℤ)) (n : ℤ) = 1 := by
      rcases term_cases n i with h0 | h1 | h
      · exact absurd h0 e0
      · exact absurd h1 e1
      · exact h
    have hb'01 : b' ≠ 0 ∧ b' ≠ 1 := ⟨e0, e1⟩
    have hi2 : 2 ≤ i := by
      by_contra h; push Not at h; interval_cases i
      · exact hb'01.1 (by rw [hb', a_zero])
      · exact hb'01.2 (by rw [hb', a_one])
    have hcop1 := coprime_with_one n i hi2 hb'01.1
    rw [← hb'] at hcop1
    have hrn' : r ∣ n - b' := by
      have : ((n - b' : ℕ) : ℤ) = (n : ℤ) - b' := by push_cast [(by omega : b' ≤ n)]; ring
      rw [← this] at hr2; exact Int.natCast_dvd_natCast.mp hr2
    obtain ⟨kq, hkq⟩ := hrn'
    have hrb : r ∣ n - b := by
      have : ((n - b : ℕ) : ℤ) = (n : ℤ) - b := by push_cast [hbn.le]; ring
      rw [← this] at hr1; exact Int.natCast_dvd_natCast.mp hr1
    have hrle : r ≤ n - b := Nat.le_of_dvd (by omega) hrb
    by_cases hk1 : kq ≤ 1
    · -- `n - b' = r` (or `0`), impossible since `n - b' > n - b ≥ r`
      interval_cases kq <;> omega
    · obtain ⟨q, hq, hqX, hqk⟩ := hk r hr hrb kq (by omega) (by omega)
      have hqd : (q : ℤ) ∣ (n : ℤ) - (b' : ℤ) := by
        have : ((n - b' : ℕ) : ℤ) = (n : ℤ) - b' := by push_cast [(by omega : b' ≤ n)]; ring
        rw [← this, hkq]; exact Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_left hqk r)
      have kq' : ∀ y : ℤ, (q : ℤ) ∣ y → Int.gcd ((n : ℤ) - (b' : ℤ)) y = 1 → False := by
        intro y hy hc
        have h3 : (q : ℤ) ∣ ((Int.gcd ((n : ℤ) - (b' : ℤ)) y : ℕ) : ℤ) := Int.dvd_coe_gcd hqd hy
        rw [hc] at h3
        have : q ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h3)
        exact hq.one_lt.ne' (Nat.dvd_one.mp this)
      rcases hown q hq hqX with h | h
      · exact kq' _ h hcop
      · exact kq' _ h hcop1
  obtain ⟨k, -, hk'⟩ := greedy_mem' n b hb1 hc
  exact ⟨k, hk'⟩

/-- **Quotient form.** If every prime factor `r` of `m = n - b` satisfies `n < (X + 1)·r`, then `b` is forced. -/
theorem forced_quotient (n X b : ℕ) (hb1 : 1 ≤ b) (hbn : b < n)
    (hown : ∀ q : ℕ, q.Prime → q ≤ X → (q : ℤ) ∣ (n : ℤ) ∨ (q : ℤ) ∣ (n : ℤ) - 1)
    (hc0 : Int.gcd ((n : ℤ) - (b : ℤ)) (n : ℤ) = 1) (hc1 : Int.gcd ((n : ℤ) - (b : ℤ)) ((n : ℤ) - 1) = 1)
    (hq : ∀ r : ℕ, r.Prime → r ∣ n - b → n < (X + 1) * r) : ∃ k, a n k = b := by
  refine forced_general n X b hb1 hbn hown hc0 hc1 (fun r hr hrd k hk2 hrk => ?_)
  have := hq r hr hrd
  have hkX : k ≤ X := by
    by_contra h; push Not at h
    have : (X + 1) * r ≤ k * r := Nat.mul_le_mul_right r h
    nlinarith
  exact ⟨k.minFac, Nat.minFac_prime (by omega), (Nat.minFac_le (by omega)).trans hkX, Nat.minFac_dvd k⟩

/-- **Sieve form (weaker quotient condition).** Let `p` be any number such that every prime `< p` is `≤ X` (e.g.
the least prime `> X`). If every prime factor `r` of `m` satisfies `n < p·r`, then `b` is forced: every multiplier
`2 ≤ k < p` has its least prime factor `< p`, hence `≤ X`. -/
theorem forced_sieve (n X b p : ℕ) (hb1 : 1 ≤ b) (hbn : b < n)
    (hown : ∀ q : ℕ, q.Prime → q ≤ X → (q : ℤ) ∣ (n : ℤ) ∨ (q : ℤ) ∣ (n : ℤ) - 1)
    (hc0 : Int.gcd ((n : ℤ) - (b : ℤ)) (n : ℤ) = 1) (hc1 : Int.gcd ((n : ℤ) - (b : ℤ)) ((n : ℤ) - 1) = 1)
    (hp : ∀ q : ℕ, q.Prime → q < p → q ≤ X)
    (hq : ∀ r : ℕ, r.Prime → r ∣ n - b → n < p * r) : ∃ k, a n k = b := by
  refine forced_general n X b hb1 hbn hown hc0 hc1 (fun r hr hrd k hk2 hrk => ?_)
  have := hq r hr hrd
  have hkp : k < p := by
    by_contra h; push Not at h
    have : p * r ≤ k * r := Nat.mul_le_mul_right r h
    nlinarith
  have hmf := Nat.minFac_prime (show k ≠ 1 by omega)
  exact ⟨k.minFac, hmf, hp _ hmf (lt_of_le_of_lt (Nat.minFac_le (by omega)) hkp), Nat.minFac_dvd k⟩

/-- **Tail limitation.** If `p² ≤ n` and every prime factor `r` of `m = n - b < n` satisfies `n < p·r`, then `m` is
`1` or a prime: the forcing lemmas can only certify offsets whose complement `n - b` is `1` or prime. -/
theorem forced_complement_prime (n b p : ℕ) (hbn : b < n) (hp2 : p * p ≤ n)
    (hq : ∀ r : ℕ, r.Prime → r ∣ n - b → n < p * r) : n - b = 1 ∨ (n - b).Prime := by
  by_contra h
  push Not at h
  obtain ⟨h1, hnp⟩ := h
  have hm2 : 2 ≤ n - b := by omega
  set m := n - b with hmdef
  have hr := Nat.minFac_prime (show m ≠ 1 by omega)
  obtain ⟨c, hc⟩ := Nat.minFac_dvd m
  have hc2 : 2 ≤ c := by
    by_contra hc'; push Not at hc'
    interval_cases c
    · omega
    · have hmeq : m.minFac = m := by simpa using hc.symm
      exact hnp (hmeq ▸ hr)
  have hqp := Nat.minFac_prime (show c ≠ 1 by omega)
  have hqm : c.minFac ∣ m := (Nat.minFac_dvd c).trans ⟨m.minFac, by rw [mul_comm]; exact hc⟩
  have h1' := hq _ hr (Nat.minFac_dvd m)
  have h2' := hq _ hqp hqm
  have hrq : m.minFac * c.minFac ≤ m := by
    calc m.minFac * c.minFac ≤ m.minFac * c := Nat.mul_le_mul_left _ (Nat.minFac_le (by omega))
      _ = m := hc.symm
  have hmn : m ≤ n := by omega
  have A : n * n < (p * m.minFac) * (p * c.minFac) := Nat.mul_lt_mul'' h1' h2'
  have B : (p * m.minFac) * (p * c.minFac) = (p * p) * (m.minFac * c.minFac) := by ring
  have C : (p * p) * (m.minFac * c.minFac) ≤ n * (m.minFac * c.minFac) := Nat.mul_le_mul_right _ hp2
  have D : n * (m.minFac * c.minFac) ≤ n * m := Nat.mul_le_mul_left _ hrq
  have E : n * m ≤ n * n := Nat.mul_le_mul_left _ hmn
  have F : n * n < n * m := lt_of_lt_of_le A (by rw [B]; exact C.trans D)
  exact absurd (lt_of_lt_of_le F E) (lt_irrefl _)


/-! ## Descending differences: overlap-maximal composites -/

/-- Eligibility of an offset `b`: `n - b` coprime to `n` and to `n - 1`. -/
def Elig (n b : ℕ) : Prop :=
  Int.gcd ((n : ℤ) - (b : ℤ)) (n : ℤ) = 1 ∧ Int.gcd ((n : ℤ) - (b : ℤ)) ((n : ℤ) - 1) = 1

/-- Overlap-maximality of `b`: every eligible composite difference larger than `n - b` (i.e. offset `2 ≤ b' < b`)
is coprime to `n - b`. -/
def OverlapMax (n b : ℕ) : Prop :=
  ∀ b' : ℕ, 2 ≤ b' → b' < b → Elig n b' → ¬ (n - b').Prime → Nat.Coprime (n - b') (n - b)

/-- **Forcing of overlap-maximal differences.** If `1 ≤ b < n`, `n - b` is eligible and overlap-maximal, then `b` is
a term: prime competitors cannot be larger than `n - b` while sharing a prime with it, and composite ones are
excluded by hypothesis. -/
theorem forced_overlap_max (n b : ℕ) (hb1 : 1 ≤ b) (hbn : b < n) (he : Elig n b) (hmax : OverlapMax n b) :
    ∃ k, a n k = b := by
  obtain ⟨hc0, hc1⟩ := he
  have hc : ∀ i, a n i < b → Int.gcd ((n : ℤ) - (b : ℤ)) ((n : ℤ) - ((a n i : ℕ) : ℤ)) = 1 := by
    intro i hi
    set b' := a n i with hb'
    by_contra hg
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hg
    have hr1 : (r : ℤ) ∣ (n : ℤ) - (b : ℤ) := (Int.natCast_dvd_natCast.mpr hrd).trans (Int.gcd_dvd_left _ _)
    have hr2 : (r : ℤ) ∣ (n : ℤ) - (b' : ℤ) := (Int.natCast_dvd_natCast.mpr hrd).trans (Int.gcd_dvd_right _ _)
    have kill : ∀ y : ℤ, (r : ℤ) ∣ y → Int.gcd ((n : ℤ) - (b : ℤ)) y = 1 → False := by
      intro y hy hcop
      have h3 : (r : ℤ) ∣ ((Int.gcd ((n : ℤ) - (b : ℤ)) y : ℕ) : ℤ) := Int.dvd_coe_gcd hr1 hy
      rw [hcop] at h3
      have : r ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h3)
      exact hr.one_lt.ne' (Nat.dvd_one.mp this)
    by_cases e0 : b' = 0
    · rw [e0] at hr2; exact kill _ (by simpa using hr2) hc0
    by_cases e1 : b' = 1
    · rw [e1] at hr2; exact kill _ (by simpa using hr2) hc1
    have hcop : Int.gcd ((n : ℤ) - (b' : ℤ)) (n : ℤ) = 1 := by
      rcases term_cases n i with h0 | h1 | h
      · exact absurd h0 e0
      · exact absurd h1 e1
      · exact h
    have hi2 : 2 ≤ i := by
      by_contra h; push Not at h; interval_cases i
      · exact e0 (by rw [hb', a_zero])
      · exact e1 (by rw [hb', a_one])
    have hcop1 := coprime_with_one n i hi2 e0
    rw [← hb'] at hcop1
    have hdn : ((n - b' : ℕ) : ℤ) = (n : ℤ) - b' := by push_cast [(by omega : b' ≤ n)]; ring
    have hbn' : ((n - b : ℕ) : ℤ) = (n : ℤ) - b := by push_cast [hbn.le]; ring
    have hrd' : r ∣ n - b' := by rw [← hdn] at hr2; exact Int.natCast_dvd_natCast.mp hr2
    have hrb : r ∣ n - b := by rw [← hbn'] at hr1; exact Int.natCast_dvd_natCast.mp hr1
    by_cases hpr : (n - b').Prime
    · -- a prime competitor sharing `r` equals `r ≤ n - b < n - b'`
      have := (Nat.prime_dvd_prime_iff_eq hr hpr).mp hrd'
      have := Nat.le_of_dvd (by omega) hrb
      omega
    · have hb'2 : 2 ≤ b' := by omega
      have hcp := hmax b' hb'2 hi ⟨hcop, hcop1⟩ hpr
      have hg1 := Nat.dvd_gcd hrd' hrb
      rw [Nat.Coprime.gcd_eq_one hcp] at hg1
      exact hr.one_lt.ne' (Nat.dvd_one.mp hg1)
  obtain ⟨k, -, hk'⟩ := greedy_mem' n b hb1 hc
  exact ⟨k, hk'⟩


open scoped Classical in
/-- **Few overlap-maximal composites.** The eligible, composite, overlap-maximal offsets `2 ≤ b < n` are pairwise
coprime in their differences, so `b ↦ minFac (n - b)` is injective into the primes `p` with `p² ≤ n`. Hence there are
at most `#{primes ≤ √n}` of them. -/
theorem overlapMax_card (n : ℕ) :
    ((Ico 2 n).filter (fun b => Elig n b ∧ ¬ (n - b).Prime ∧ 2 ≤ n - b ∧ OverlapMax n b)).card ≤
      ((range (Nat.sqrt n + 1)).filter Nat.Prime).card := by
  apply card_le_card_of_injOn (fun b => (n - b).minFac)
  · intro b hb
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hb
    obtain ⟨⟨hb2, hbn⟩, -, hnp, hm2, -⟩ := hb
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, Nat.minFac_prime (by omega)⟩
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n - b) hnp
    have : (n - b).minFac ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]; nlinarith [hsq, Nat.sub_le n b]
    omega
  · intro x hx y hy hxy
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hx hy
    obtain ⟨⟨hx2, hxn⟩, hxe, hxnp, hxm, hxmax⟩ := hx
    obtain ⟨⟨hy2, hyn⟩, hye, hynp, hym, hymax⟩ := hy
    simp only at hxy
    by_contra hne
    -- the larger difference blocks the smaller one unless coprime; but they share `minFac`
    have key : ∀ u v : ℕ, 2 ≤ u → u < v → Elig n u → ¬ (n - u).Prime → 2 ≤ n - v → OverlapMax n v →
        (n - u).minFac = (n - v).minFac → False := by
      intro u v hu huv heu hnpu hmv hmaxv heq
      have hcp := hmaxv u hu huv heu hnpu
      have h1 : (n - v).minFac ∣ n - u := heq ▸ Nat.minFac_dvd (n - u)
      have h2 : (n - v).minFac ∣ n - v := Nat.minFac_dvd (n - v)
      have hg := Nat.dvd_gcd h1 h2
      rw [Nat.Coprime.gcd_eq_one hcp] at hg
      exact (Nat.minFac_prime (by omega)).one_lt.ne' (Nat.dvd_one.mp hg)
    rcases lt_or_gt_of_ne hne with h | h
    · exact key x y hx2 h hxe hxnp hym hymax hxy
    · exact key y x hy2 h hye hynp hxm hxmax hxy.symm


open scoped Classical in
/-- **Exact tail implication.** Under the ownership hypothesis (every prime `≤ X` divides `n` or `n - 1`) and a
sieve parameter `p` (every prime `< p` is `≤ X`), the certified offsets in `(X, n)` — overlap-maximal eligible
composites and sieve-forced eligible complements — are all selected, so their reciprocal mass is a lower bound for
`TAIL(n, X) = Σ_{selected b ∈ (X, n)} 1/b`. -/
theorem certified_tail (n X p : ℕ) (hX : 1 ≤ X)
    (hown : ∀ q : ℕ, q.Prime → q ≤ X → (q : ℤ) ∣ (n : ℤ) ∨ (q : ℤ) ∣ (n : ℤ) - 1)
    (hp : ∀ q : ℕ, q.Prime → q < p → q ≤ X) :
    ∑ b ∈ (Ioo X n).filter (fun b => Elig n b ∧
        ((¬ (n - b).Prime ∧ 2 ≤ n - b ∧ OverlapMax n b) ∨ (∀ r : ℕ, r.Prime → r ∣ n - b → n < p * r))),
      (1 : ℝ) / b ≤
    ∑ b ∈ (Ioo X n).filter (fun b => ∃ k, a n k = b), (1 : ℝ) / b := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro b hb
    simp only [mem_filter, mem_Ioo] at hb ⊢
    obtain ⟨⟨hXb, hbn⟩, he, hcase⟩ := hb
    refine ⟨⟨hXb, hbn⟩, ?_⟩
    rcases hcase with ⟨-, -, hmax⟩ | hq
    · exact forced_overlap_max n b (by omega) hbn he hmax
    · exact forced_sieve n X b p (by omega) hbn hown he.1 he.2 hp hq
  · intro b _ _; positivity


/-! ## Tail accounting: prime ownership, eligible-prime baseline, replacement gains -/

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

/-- `n - 1` is always selected (difference `1`). -/
lemma pred_term (n : ℕ) (hn : 2 ≤ n) : ∃ k, a n k = n - 1 := by
  obtain ⟨k, -, hk⟩ := greedy_mem' n (n - 1) (by omega) (fun i _ => by
    rw [show (n : ℤ) - ((n - 1 : ℕ) : ℤ) = 1 by push_cast [(by omega : 1 ≤ n)]; ring]
    exact Int.gcd_one_left _)
  exact ⟨k, hk⟩

/-- **Prime ownership.** For `n ≥ 2` and every prime `r ≤ n` there is exactly one selected value `c < n` with
`r ∣ n - c`: either `c = n - r` (the prime itself is the selected difference) or the unique earlier blocker. -/
theorem prime_owner (n r : ℕ) (hn : 2 ≤ n) (hr : r.Prime) (hrn : r ≤ n) :
    ∃! c, (∃ k, a n k = c) ∧ c < n ∧ r ∣ n - c := by
  have uniq : ∀ c₁ c₂, (∃ k, a n k = c₁) → c₁ < n → r ∣ n - c₁ →
      (∃ k, a n k = c₂) → c₂ < n → r ∣ n - c₂ → c₁ < c₂ → False := by
    intro c₁ c₂ h1 hc1 hr1 h2 hc2 hr2 hlt
    by_cases hc21 : c₂ = 1
    · have e0 : c₁ = 0 := by omega
      rw [e0] at hr1
      rw [hc21] at hr2
      have h3 : r ∣ (n - 1) + 1 := by rwa [show n - 1 + 1 = n - 0 by omega]
      exact hr.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right hr2).mp h3))
    · have hcop := terms_coprime_nat n c₂ c₁ hn h2 h1 hlt hc2
      have hg := Nat.dvd_gcd hr2 hr1
      rw [Nat.Coprime.gcd_eq_one hcop] at hg
      exact hr.one_lt.ne' (Nat.dvd_one.mp hg)
  have hex : ∃ c, (∃ k, a n k = c) ∧ c < n ∧ r ∣ n - c := by
    by_cases hterm : ∃ k, a n k = n - r
    · exact ⟨n - r, hterm, by have := hr.two_le; omega, by rw [show n - (n - r) = r by omega]⟩
    · have hb1 : 1 ≤ n - r := by
        by_contra h0
        exact hterm ⟨0, by rw [a_zero]; omega⟩
      obtain ⟨i, hi, hg⟩ := blocker_of_not_term n (n - r) hb1 hterm
      refine ⟨a n i, ⟨i, rfl⟩, by omega, ?_⟩
      have e1 : (n : ℤ) - ((n - r : ℕ) : ℤ) = ((r : ℕ) : ℤ) := by push_cast [hrn]; ring
      have e2 : (n : ℤ) - ((a n i : ℕ) : ℤ) = ((n - a n i : ℕ) : ℤ) := by
        push_cast [(by omega : a n i ≤ n)]; ring
      rw [e1, e2, Int.gcd_natCast_natCast] at hg
      by_contra hnd
      exact hg ((Nat.Prime.coprime_iff_not_dvd hr).mpr hnd)
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, hc, fun c' hc' => ?_⟩
  rcases lt_trichotomy c' c with h | h | h
  · exact (uniq c' c hc'.1 hc'.2.1 hc'.2.2 hc.1 hc.2.1 hc.2.2 h).elim
  · exact h
  · exact (uniq c c' hc.1 hc.2.1 hc.2.2 hc'.1 hc'.2.1 hc'.2.2 h).elim

/-- **Eligible primes: selected or owned by exactly one larger selected composite.** If `r < n` is a prime with
`r ∤ n` and `r ∤ n - 1`, then either `n - r` is selected (difference `r`), or there is exactly one selected `c ≥ 2`
with `c < n - r`, `r ∣ n - c`, and `n - c` composite (`n - c > r`, not prime). -/
theorem eligible_prime_owner (n r : ℕ) (hn : 2 ≤ n) (hr : r.Prime) (hrn : r < n)
    (h0 : ¬ r ∣ n) (h1 : ¬ r ∣ n - 1) :
    (∃ k, a n k = n - r) ∨
      ∃! c, (∃ k, a n k = c) ∧ 2 ≤ c ∧ c < n - r ∧ r ∣ n - c ∧ r < n - c ∧ ¬ (n - c).Prime := by
  obtain ⟨c, ⟨hct, hcn, hrc⟩, huniq⟩ := prime_owner n r hn hr hrn.le
  by_cases hterm : ∃ k, a n k = n - r
  · exact Or.inl hterm
  · right
    have hne : c ≠ n - r := fun h => hterm (h ▸ hct)
    have hc0 : c ≠ 0 := by rintro rfl; exact h0 (by simpa using hrc)
    have hc1 : c ≠ 1 := by rintro rfl; exact h1 hrc
    have hle : r ≤ n - c := Nat.le_of_dvd (by omega) hrc
    have hlt : r < n - c := by omega
    have hnp : ¬ (n - c).Prime := fun hpr => (by
      have := (Nat.prime_dvd_prime_iff_eq hr hpr).mp hrc; omega)
    refine ⟨c, ⟨hct, by omega, by omega, hrc, hlt, hnp⟩, fun c' hc' => ?_⟩
    exact huniq c' ⟨hc'.1, by omega, hc'.2.2.2.1⟩

open scoped Classical in
/-- Eligible-prime baseline window: offsets `b ∈ (X, n)` whose difference `n - b` is a prime not dividing
`n(n - 1)`. -/
noncomputable def baseSet (n X : ℕ) : Finset ℕ :=
  (Ioo X n).filter (fun b => (n - b).Prime ∧ ¬ (n - b) ∣ n ∧ ¬ (n - b) ∣ n - 1)

open scoped Classical in
/-- Selected offsets `c ∈ [2, n)` whose difference `n - c` is composite. -/
noncomputable def compSet (n : ℕ) : Finset ℕ :=
  (Ico 2 n).filter (fun c => (∃ k, a n k = c) ∧ ¬ (n - c).Prime ∧ 2 ≤ n - c)

open scoped Classical in
/-- **Replacement gain** of a selected composite `c` at cutoff `X`: its own weight (only if `c > X`) minus the
baseline weight of the eligible primes it owns. -/
noncomputable def gain (n X c : ℕ) : ℝ :=
  (if X < c then (1 : ℝ) / c else 0) -
    ∑ b ∈ (baseSet n X).filter (fun b => (n - b) ∣ (n - c)), (1 : ℝ) / b

open scoped Classical in
/-- Each baseline prime is owned by no composite (if selected) or by exactly one composite (if not). -/
lemma owner_card (n X b : ℕ) (hn : 2 ≤ n) (hb : b ∈ baseSet n X) :
    ((compSet n).filter (fun c => (n - b) ∣ (n - c))).card = if (∃ k, a n k = b) then 0 else 1 := by
  simp only [baseSet, mem_filter, mem_Ioo] at hb
  obtain ⟨⟨hXb, hbn⟩, hp, h0, h1⟩ := hb
  obtain ⟨c0, ⟨hc0t, hc0n, hc0r⟩, huniq⟩ := prime_owner n (n - b) hn hp (by omega)
  split_ifs with hterm
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hdvd
    simp only [compSet, mem_filter, mem_Ico] at hc
    obtain ⟨⟨-, hcn⟩, hct, hcnp, -⟩ := hc
    have e1 := huniq c ⟨hct, hcn, hdvd⟩
    have e2 := huniq b ⟨hterm, hbn, dvd_rfl⟩
    exact hcnp (by rw [e1, ← e2]; exact hp)
  · rw [card_eq_one]
    refine ⟨c0, ?_⟩
    ext c
    simp only [mem_filter, compSet, mem_Ico, mem_singleton]
    constructor
    · rintro ⟨⟨⟨-, hcn⟩, hct, -, -⟩, hdvd⟩
      exact huniq c ⟨hct, hcn, hdvd⟩
    · intro hc
      rw [hc]
      have hne : c0 ≠ b := fun h => hterm (h ▸ hc0t)
      have hc00 : c0 ≠ 0 := by
        intro h; rw [h] at hc0r; exact h0 (by simpa using hc0r)
      have hc01 : c0 ≠ 1 := by
        intro h; rw [h] at hc0r; exact h1 hc0r
      have hle : n - b ≤ n - c0 := Nat.le_of_dvd (by omega) hc0r
      have hnp : ¬ (n - c0).Prime := fun hpr => by
        have := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hc0r; omega
      exact ⟨⟨⟨by omega, hc0n⟩, hc0t, hnp, by have := hp.two_le; omega⟩, hc0r⟩

open scoped Classical in
/-- **Exact tail accounting.** For `n ≥ 2` and `1 ≤ X`,
`TAIL(n, X) = [X < n - 1]/(n - 1) + Σ_{eligible primes r < n - X} 1/(n - r) + Σ_{selected composites c} gain(c)`,
where `gain(c) = [X < c]/c - Σ_{owned eligible primes r ∣ n - c, n - r > X} 1/(n - r)`. -/
theorem tail_accounting (n X : ℕ) (hn : 2 ≤ n) (hX : 1 ≤ X) :
    ∑ b ∈ (Ioo X n).filter (fun b => ∃ k, a n k = b), (1 : ℝ) / b =
      (if X < n - 1 then (1 : ℝ) / ((n - 1 : ℕ) : ℝ) else 0) + ∑ b ∈ baseSet n X, (1 : ℝ) / b +
        ∑ c ∈ compSet n, gain n X c := by
  set S := (Ioo X n).filter (fun b => ∃ k, a n k = b) with hS
  set B := baseSet n X with hB
  set C := compSet n with hC
  -- split the selected tail by the shape of the difference
  have s1 : ∑ b ∈ S.filter (fun b => (n - b).Prime), (1 : ℝ) / b +
      ∑ b ∈ S.filter (fun b => ¬ (n - b).Prime), (1 : ℝ) / b = ∑ b ∈ S, (1 : ℝ) / b :=
    sum_filter_add_sum_filter_not _ _ _
  have s2 : ∑ b ∈ (S.filter (fun b => ¬ (n - b).Prime)).filter (fun b => n - b = 1), (1 : ℝ) / b +
      ∑ b ∈ (S.filter (fun b => ¬ (n - b).Prime)).filter (fun b => ¬ n - b = 1), (1 : ℝ) / b =
        ∑ b ∈ S.filter (fun b => ¬ (n - b).Prime), (1 : ℝ) / b :=
    sum_filter_add_sum_filter_not _ _ _
  -- the difference-one part
  have hone : ∑ b ∈ (S.filter (fun b => ¬ (n - b).Prime)).filter (fun b => n - b = 1), (1 : ℝ) / b =
      if X < n - 1 then (1 : ℝ) / ((n - 1 : ℕ) : ℝ) else 0 := by
    split_ifs with h
    · have : (S.filter (fun b => ¬ (n - b).Prime)).filter (fun b => n - b = 1) = {n - 1} := by
        ext b
        simp only [hS, mem_filter, mem_Ioo, mem_singleton]
        constructor
        · rintro ⟨-, hb⟩; omega
        · rintro rfl
          refine ⟨⟨⟨⟨h, by omega⟩, pred_term n hn⟩, ?_⟩, by omega⟩
          rw [show n - (n - 1) = 1 by omega]; exact Nat.not_prime_one
      rw [this, sum_singleton]
    · apply sum_eq_zero
      intro b hb
      simp only [hS, mem_filter, mem_Ioo] at hb
      omega
  -- the prime part equals the selected baseline
  have hprime : S.filter (fun b => (n - b).Prime) = B.filter (fun b => ∃ k, a n k = b) := by
    ext b
    simp only [hS, hB, baseSet, mem_filter, mem_Ioo]
    constructor
    · rintro ⟨⟨⟨hXb, hbn⟩, ht⟩, hp⟩
      obtain ⟨c, -, hu⟩ := prime_owner n (n - b) hn hp (by omega)
      have eb := hu b ⟨ht, hbn, dvd_rfl⟩
      refine ⟨⟨⟨hXb, hbn⟩, hp, fun hd => ?_, fun hd => ?_⟩, ht⟩
      · have e0 := hu 0 ⟨⟨0, a_zero n⟩, by omega, by simpa using hd⟩; omega
      · have e1 := hu 1 ⟨⟨1, a_one n⟩, by omega, hd⟩; omega
    · rintro ⟨⟨⟨hXb, hbn⟩, hp, -, -⟩, ht⟩
      exact ⟨⟨⟨hXb, hbn⟩, ht⟩, hp⟩
  -- the composite part equals the selected composites above the cutoff
  have hcomp : (S.filter (fun b => ¬ (n - b).Prime)).filter (fun b => ¬ n - b = 1) =
      C.filter (fun c => X < c) := by
    ext b
    simp only [hS, hC, compSet, mem_filter, mem_Ioo, mem_Ico]
    constructor
    · rintro ⟨⟨⟨⟨hXb, hbn⟩, ht⟩, hp⟩, h1⟩
      exact ⟨⟨⟨by omega, hbn⟩, ht, hp, by omega⟩, hXb⟩
    · rintro ⟨⟨⟨-, hbn⟩, ht, hp, h2⟩, hXb⟩
      exact ⟨⟨⟨⟨hXb, hbn⟩, ht⟩, hp⟩, by omega⟩
  -- baseline split
  have s3 : ∑ b ∈ B.filter (fun b => ∃ k, a n k = b), (1 : ℝ) / b +
      ∑ b ∈ B.filter (fun b => ¬ ∃ k, a n k = b), (1 : ℝ) / b = ∑ b ∈ B, (1 : ℝ) / b :=
    sum_filter_add_sum_filter_not _ _ _
  -- the gains: positive parts and owned-prime losses
  have g1 : ∑ c ∈ C, gain n X c = ∑ c ∈ C, (if X < c then (1 : ℝ) / c else 0) -
      ∑ c ∈ C, ∑ b ∈ B.filter (fun b => (n - b) ∣ (n - c)), (1 : ℝ) / b := by
    rw [← sum_sub_distrib]; rfl
  have g2 : ∑ c ∈ C, (if X < c then (1 : ℝ) / c else 0) = ∑ c ∈ C.filter (fun c => X < c), (1 : ℝ) / c :=
    (sum_filter _ _).symm
  have g3 : ∑ c ∈ C, ∑ b ∈ B.filter (fun b => (n - b) ∣ (n - c)), (1 : ℝ) / b =
      ∑ b ∈ B.filter (fun b => ¬ ∃ k, a n k = b), (1 : ℝ) / b := by
    calc ∑ c ∈ C, ∑ b ∈ B.filter (fun b => (n - b) ∣ (n - c)), (1 : ℝ) / b
        = ∑ c ∈ C, ∑ b ∈ B, (if (n - b) ∣ (n - c) then (1 : ℝ) / b else 0) := by
          refine sum_congr rfl (fun c _ => sum_filter _ _)
      _ = ∑ b ∈ B, ∑ c ∈ C, (if (n - b) ∣ (n - c) then (1 : ℝ) / b else 0) := sum_comm
      _ = ∑ b ∈ B, ((C.filter (fun c => (n - b) ∣ (n - c))).card : ℝ) * ((1 : ℝ) / b) := by
          refine sum_congr rfl (fun b _ => ?_)
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ = ∑ b ∈ B, (if (∃ k, a n k = b) then (0 : ℝ) else (1 : ℝ) / b) := by
          refine sum_congr rfl (fun b hb => ?_)
          rw [hC, owner_card n X b hn hb]
          split_ifs <;> simp
      _ = ∑ b ∈ B.filter (fun b => ¬ ∃ k, a n k = b), (1 : ℝ) / b := by
          rw [sum_filter]
          refine sum_congr rfl (fun b _ => ?_)
          split_ifs <;> simp_all
  rw [← s1, ← s2, hone, hprime, hcomp, g1, g2, g3]
  linarith [s3]

/-- Owned primes of any selected composite `c` are its prime factors, each with `2·p ≤ n - c`. -/
lemma owned_sub (n X c : ℕ) (hc : c ∈ compSet n) :
    (baseSet n X).filter (fun b => (n - b) ∣ (n - c)) ⊆ (n - c).primeFactors.image (fun p => n - p) := by
  intro b hb
  simp only [baseSet, compSet, mem_filter, mem_Ioo, mem_Ico] at hb hc
  obtain ⟨⟨⟨hXb, hbn⟩, hp, -, -⟩, hd⟩ := hb
  obtain ⟨⟨-, hcn⟩, -, -, hc2⟩ := hc
  rw [mem_image]
  exact ⟨n - b, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩, by omega⟩

/-- A proper prime factor `p` of a composite `d` satisfies `2p ≤ d`. -/
lemma two_mul_le_of_prime_dvd_composite {p d : ℕ} (hp : p.Prime) (hd : p ∣ d) (hd0 : 0 < d)
    (hnp : ¬ d.Prime) : 2 * p ≤ d := by
  obtain ⟨k, rfl⟩ := hd
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · omega
    · exact absurd (by simpa using hp) hnp
  · nlinarith

open scoped Classical in
/-- Owned primes of a selected composite above the cutoff are *exactly* its prime factors. -/
lemma owned_eq (n X c : ℕ) (hn : 2 ≤ n) (hc : c ∈ compSet n) (hXc : X < c) :
    (baseSet n X).filter (fun b => (n - b) ∣ (n - c)) = (n - c).primeFactors.image (fun p => n - p) := by
  refine Subset.antisymm (owned_sub n X c hc) ?_
  intro b hb
  rw [mem_image] at hb
  obtain ⟨p, hpf, rfl⟩ := hb
  obtain ⟨hp, hpd, hd0⟩ := Nat.mem_primeFactors.mp hpf
  have hc' := hc
  simp only [compSet, mem_filter, mem_Ico] at hc'
  obtain ⟨⟨hc2, hcn⟩, hct, hnp, hc2'⟩ := hc'
  have h2p := two_mul_le_of_prime_dvd_composite hp hpd (by omega) hnp
  have hp2 := hp.two_le
  obtain ⟨c', -, hu⟩ := prime_owner n p hn hp (by omega)
  have ec := hu c ⟨hct, hcn, hpd⟩
  simp only [baseSet, mem_filter, mem_Ioo]
  rw [show n - (n - p) = p by omega]
  refine ⟨⟨⟨by omega, by omega⟩, hp, fun h0 => ?_, fun h1 => ?_⟩, hpd⟩
  · have := hu 0 ⟨⟨0, a_zero n⟩, by omega, by simpa using h0⟩; omega
  · have := hu 1 ⟨⟨1, a_one n⟩, by omega, h1⟩; omega

open scoped Classical in
/-- **Gain bounds.** For a selected composite `c` (difference `d = n - c`, `ω = #primeFactors d`):
if `X < c` then `1/c - 2ω/n ≤ gain(c) ≤ 1/c - ω/n`; in every case `gain(c) ≥ [X < c]/c - 2ω/n` and
`gain(c) ≤ [X < c]/c`. -/
theorem gain_bounds (n X c : ℕ) (hn : 2 ≤ n) (hc : c ∈ compSet n) :
    ((if X < c then (1 : ℝ) / c else 0) - 2 * ((n - c).primeFactors.card : ℝ) / n ≤ gain n X c) ∧
    gain n X c ≤ (if X < c then (1 : ℝ) / c else 0) ∧
    (X < c → gain n X c ≤ (1 : ℝ) / c - ((n - c).primeFactors.card : ℝ) / n) := by
  have hc' := hc
  simp only [compSet, mem_filter, mem_Ico] at hc'
  obtain ⟨⟨hc2, hcn⟩, hct, hnp, hc2'⟩ := hc'
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpf : ∀ p ∈ (n - c).primeFactors, (1 : ℝ) / n ≤ (1 : ℝ) / ((n - p : ℕ) : ℝ) ∧
      (1 : ℝ) / ((n - p : ℕ) : ℝ) ≤ 2 / n := by
    intro p hpm
    obtain ⟨hp, hpd, -⟩ := Nat.mem_primeFactors.mp hpm
    have h2p := two_mul_le_of_prime_dvd_composite hp hpd (by omega) hnp
    have hpos : (0 : ℝ) < ((n - p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - p)
    have hle : ((n - p : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n p
    have hge : (n : ℝ) ≤ 2 * ((n - p : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - p) := by omega
      exact_mod_cast this
    constructor
    · exact one_div_le_one_div_of_le hpos hle
    · rw [div_le_div_iff₀ hpos hnR]; linarith
  have hinj : Set.InjOn (fun p => n - p) ((n - c).primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    have hp' := Nat.le_of_mem_primeFactors hp
    have hq' := Nat.le_of_mem_primeFactors hq
    simp only at hpq
    omega
  -- the owned loss, bounded through the image of the prime factors
  set L := ∑ b ∈ (baseSet n X).filter (fun b => (n - b) ∣ (n - c)), (1 : ℝ) / b with hL
  have hsumI : ∑ b ∈ (n - c).primeFactors.image (fun p => n - p), (1 : ℝ) / b =
      ∑ p ∈ (n - c).primeFactors, (1 : ℝ) / ((n - p : ℕ) : ℝ) := sum_image hinj
  have hupI : ∑ p ∈ (n - c).primeFactors, (1 : ℝ) / ((n - p : ℕ) : ℝ) ≤
      2 * ((n - c).primeFactors.card : ℝ) / n := by
    calc _ ≤ ∑ p ∈ (n - c).primeFactors, (2 : ℝ) / n := sum_le_sum (fun p hp => (hpf p hp).2)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hloI : ((n - c).primeFactors.card : ℝ) / n ≤
      ∑ p ∈ (n - c).primeFactors, (1 : ℝ) / ((n - p : ℕ) : ℝ) := by
    calc ((n - c).primeFactors.card : ℝ) / n = ∑ p ∈ (n - c).primeFactors, (1 : ℝ) / n := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum (fun p hp => (hpf p hp).1)
  have hLup : L ≤ 2 * ((n - c).primeFactors.card : ℝ) / n := by
    refine le_trans ?_ (hsumI ▸ hupI)
    exact sum_le_sum_of_subset_of_nonneg (owned_sub n X c hc) (fun b _ _ => by positivity)
  have hL0 : 0 ≤ L := sum_nonneg (fun b _ => by positivity)
  have hgain : gain n X c = (if X < c then (1 : ℝ) / c else 0) - L := rfl
  refine ⟨by rw [hgain]; linarith, by rw [hgain]; linarith, fun hXc => ?_⟩
  have hLeq : L = ∑ p ∈ (n - c).primeFactors, (1 : ℝ) / ((n - p : ℕ) : ℝ) := by
    rw [hL, owned_eq n X c hn hc hXc, hsumI]
  rw [hgain, if_pos hXc]
  linarith

open scoped Classical in
/-- **Total owned loss.** The baseline primes that are *not* selected (all owned by composites) have
`2·(n - b) ≤ n`, so the total loss `Σ_c (owned baseline weight)` is at most `(2/n)·#{primes p ≤ n/2}`. -/
theorem total_loss_le (n X : ℕ) (hn : 2 ≤ n) :
    ∑ b ∈ (baseSet n X).filter (fun b => ¬ ∃ k, a n k = b), (1 : ℝ) / b ≤
      2 * (((range (n / 2 + 1)).filter Nat.Prime).card : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have key : ∀ b ∈ (baseSet n X).filter (fun b => ¬ ∃ k, a n k = b),
      (n - b).Prime ∧ 2 * (n - b) ≤ n ∧ b < n := by
    intro b hb
    simp only [baseSet, mem_filter, mem_Ioo] at hb
    obtain ⟨⟨⟨hXb, hbn⟩, hp, h0, h1⟩, hnt⟩ := hb
    rcases eligible_prime_owner n (n - b) hn hp (by omega) h0 h1 with ht | ⟨c, ⟨hct, hc2, hcb, hdvd, hlt, hnp⟩, -⟩
    · exact absurd (by rwa [show n - (n - b) = b by omega] at ht) hnt
    · have := two_mul_le_of_prime_dvd_composite hp hdvd (by omega) hnp
      exact ⟨hp, by omega, hbn⟩
  calc ∑ b ∈ (baseSet n X).filter (fun b => ¬ ∃ k, a n k = b), (1 : ℝ) / b
      ≤ ∑ b ∈ (baseSet n X).filter (fun b => ¬ ∃ k, a n k = b), (2 : ℝ) / n := by
        refine sum_le_sum (fun b hb => ?_)
        obtain ⟨-, h2, hbn⟩ := key b hb
        have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
        have : (n : ℝ) ≤ 2 * b := by exact_mod_cast (by omega : n ≤ 2 * b)
        rw [div_le_div_iff₀ hbpos hnR]; linarith
    _ = 2 * (((baseSet n X).filter (fun b => ¬ ∃ k, a n k = b)).card : ℝ) / n := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * (((range (n / 2 + 1)).filter Nat.Prime).card : ℝ) / n := by
        have hcard : ((baseSet n X).filter (fun b => ¬ ∃ k, a n k = b)).card ≤
            ((range (n / 2 + 1)).filter Nat.Prime).card := by
          apply card_le_card_of_injOn (fun b => n - b)
          · intro b hb
            obtain ⟨hp, h2, -⟩ := key b hb
            simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
            exact ⟨by omega, hp⟩
          · intro x hx y hy hxy
            have := (key x hx).2.2
            have := (key y hy).2.2
            simp only at hxy
            omega
        have : (((baseSet n X).filter (fun b => ¬ ∃ k, a n k = b)).card : ℝ) ≤
            (((range (n / 2 + 1)).filter Nat.Prime).card : ℝ) := by exact_mod_cast hcard
        rw [div_le_div_iff_of_pos_right hnR]; linarith

open scoped Classical in
/-- **Few selected composites.** Selected composite differences are pairwise coprime, so `c ↦ minFac (n - c)` is
injective; if every prime `≤ X` divides `n` or `n - 1`, these least prime factors lie in `(X, √n]`. Hence
`#compSet n ≤ #{primes p : X < p ≤ √n}`. -/
theorem compSet_card (n X : ℕ) (hn : 2 ≤ n)
    (hown : ∀ q : ℕ, q.Prime → q ≤ X → q ∣ n ∨ q ∣ n - 1) :
    (compSet n).card ≤ ((range (Nat.sqrt n + 1)).filter (fun p => p.Prime ∧ X < p)).card := by
  apply card_le_card_of_injOn (fun c => (n - c).minFac)
  · intro c hc
    have hc' : c ∈ compSet n := hc
    simp only [compSet, mem_filter, mem_Ico] at hc'
    obtain ⟨⟨hc2, hcn⟩, hct, hnp, hc2'⟩ := hc'
    have hmp := Nat.minFac_prime (show n - c ≠ 1 by omega)
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n - c) hnp
    have hle : (n - c).minFac ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]; nlinarith [hsq, Nat.sub_le n c]
    refine ⟨by omega, hmp, ?_⟩
    by_contra hX
    push Not at hX
    obtain ⟨c', -, hu⟩ := prime_owner n _ hn hmp (le_trans (Nat.minFac_le (by omega)) (Nat.sub_le n c))
    have ec := hu c ⟨hct, hcn, Nat.minFac_dvd _⟩
    rcases hown _ hmp hX with h0 | h1
    · have := hu 0 ⟨⟨0, a_zero n⟩, by omega, by simpa using h0⟩; omega
    · have := hu 1 ⟨⟨1, a_one n⟩, by omega, h1⟩; omega
  · intro x hx y hy hxy
    have hx' : x ∈ compSet n := hx
    have hy' : y ∈ compSet n := hy
    simp only [compSet, mem_filter, mem_Ico] at hx' hy'
    obtain ⟨⟨-, hxn⟩, hxt, -, hx2⟩ := hx'
    obtain ⟨⟨-, hyn⟩, hyt, -, hy2⟩ := hy'
    simp only at hxy
    obtain ⟨c', -, hu⟩ := prime_owner n _ hn (Nat.minFac_prime (show n - x ≠ 1 by omega))
      (le_trans (Nat.minFac_le (by omega)) (Nat.sub_le n x))
    have ex := hu x ⟨hxt, hxn, Nat.minFac_dvd _⟩
    have ey := hu y ⟨hyt, hyn, by rw [hxy]; exact Nat.minFac_dvd _⟩
    omega

end E460Charge


/-! ## Bounded mean of the prime baseline on a fixed progression; unbounded composite mass -/

namespace E460Baseline
open Finset Filter Real

/-- Unrestricted prime baseline `B₀(n) = Σ_{r prime, r < n} 1/(n - r)`; it dominates the eligible baseline. -/
noncomputable def B0 (n : ℕ) : ℝ := ∑ r ∈ (range n).filter Nat.Prime, (1 : ℝ) / ((n - r : ℕ) : ℝ)

/-- Harmonic progression of step `P` from `1`: `Σ_{i<K} 1/(1 + iP) ≤ 1 + (1 + log K)/P`. -/
lemma harm_prog (P K : ℕ) (hP : 0 < P) :
    ∑ i ∈ range K, (1 : ℝ) / ((1 + i * P : ℕ) : ℝ) ≤ 1 + (1 + Real.log K) / P := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have h1 : ∑ i ∈ range K, (1 : ℝ) / ((1 + i * P : ℕ) : ℝ) ≤
      ∑ i ∈ range (K + 1), (1 : ℝ) / ((1 + i * P : ℕ) : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) (fun _ _ _ => by positivity)
  rw [sum_range_succ'] at h1
  have h2 : ∑ i ∈ range K, (1 : ℝ) / ((1 + (i + 1) * P : ℕ) : ℝ) ≤
      ∑ i ∈ range K, (1 / ((i : ℝ) + 1)) / P := by
    refine sum_le_sum (fun i _ => ?_)
    rw [div_div]
    have hi : (0 : ℝ) < ((i : ℝ) + 1) * P := by positivity
    apply one_div_le_one_div_of_le hi
    push_cast
    nlinarith
  have hH : ∑ i ∈ range K, (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 + Real.log K := by
    have := harmonic_le_one_add_log K
    unfold harmonic at this
    push_cast at this
    simpa [one_div] using this
  rw [← sum_div] at h2
  have h3 : (∑ i ∈ range K, (1 : ℝ) / ((i : ℝ) + 1)) / P ≤ (1 + Real.log K) / P :=
    div_le_div_of_nonneg_right hH hPR.le
  simp only [zero_mul, add_zero, Nat.cast_one, div_one] at h1
  linarith

/-- **Shifted harmonic progression.** For fixed `r`, the values `a + kP - r` with `r < a + kP` form a progression
of step `P` starting at `≥ 1`, so `Σ_{k<K, r < a+kP} 1/(a + kP - r) ≤ 1 + (1 + log K)/P`. -/
lemma shifted_le (a r P K : ℕ) (hP : 0 < P) :
    ∑ k ∈ range K, (if r < a + k * P then (1 : ℝ) / ((a + k * P - r : ℕ) : ℝ) else 0) ≤
      1 + (1 + Real.log K) / P := by
  classical
  have hex : ∃ k, r < a + k * P :=
    ⟨r + 1, lt_of_lt_of_le (Nat.lt_succ_self r)
      (le_trans (Nat.le_mul_of_pos_right (r + 1) hP) (Nat.le_add_left _ a))⟩
  have hk0s : r < a + Nat.find hex * P := Nat.find_spec hex
  have hbefore : ∀ k, k < Nat.find hex → ¬ r < a + k * P := fun k hk => Nat.find_min hex hk
  have hpt : ∀ k ∈ range K, (if r < a + k * P then (1 : ℝ) / ((a + k * P - r : ℕ) : ℝ) else 0) ≤
      (if Nat.find hex ≤ k then (1 : ℝ) / ((1 + (k - Nat.find hex) * P : ℕ) : ℝ) else 0) := by
    intro k _
    by_cases hk : Nat.find hex ≤ k
    · have hm : Nat.find hex * P ≤ k * P := Nat.mul_le_mul_right P hk
      have hlt : r < a + k * P := lt_of_lt_of_le hk0s (Nat.add_le_add_left hm a)
      rw [if_pos hlt, if_pos hk]
      have hge : 1 + (k - Nat.find hex) * P ≤ a + k * P - r := by
        rw [Nat.sub_mul]
        generalize k * P = u at hm hlt ⊢
        generalize Nat.find hex * P = v at hm hk0s ⊢
        omega
      apply one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hge)
    · rw [if_neg (hbefore k (by omega)), if_neg hk]
  refine le_trans (sum_le_sum hpt) ?_
  rw [← sum_filter]
  have hinj : Set.InjOn (fun k => k - Nat.find hex) ((range K).filter (fun k => Nat.find hex ≤ k) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [coe_filter, mem_range] at hx hy
    simp only at hxy
    have := hx.2; have := hy.2
    omega
  calc ∑ k ∈ (range K).filter (fun k => Nat.find hex ≤ k), (1 : ℝ) / ((1 + (k - Nat.find hex) * P : ℕ) : ℝ)
      = ∑ i ∈ ((range K).filter (fun k => Nat.find hex ≤ k)).image (fun k => k - Nat.find hex),
          (1 : ℝ) / ((1 + i * P : ℕ) : ℝ) :=
        (sum_image (f := fun i => (1 : ℝ) / ((1 + i * P : ℕ) : ℝ)) hinj).symm
    _ ≤ ∑ i ∈ range K, (1 : ℝ) / ((1 + i * P : ℕ) : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [mem_image, mem_filter, mem_range] at hi ⊢
          obtain ⟨k, ⟨hk, -⟩, rfl⟩ := hi
          omega
        · intro _ _ _; positivity
    _ ≤ _ := harm_prog P K hP

/-- **Swapped sum.** `Σ_{k<K} B₀(a + kP) ≤ π(a + KP) · (1 + (1 + log K)/P)`. -/
lemma sum_B0_le (a P K : ℕ) (hP : 0 < P) :
    ∑ k ∈ range K, B0 (a + k * P) ≤
      (Nat.primeCounting (a + K * P) : ℝ) * (1 + (1 + Real.log K) / P) := by
  classical
  have hk : ∀ k ∈ range K, B0 (a + k * P) =
      ∑ r ∈ (range (a + K * P)).filter Nat.Prime,
        (if r < a + k * P then (1 : ℝ) / ((a + k * P - r : ℕ) : ℝ) else 0) := by
    intro k hkK
    rw [B0, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    have hm : k * P ≤ K * P := Nat.mul_le_mul_right P (le_of_lt (mem_range.mp hkK))
    ext r
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le h1 (Nat.add_le_add_left hm a), h2⟩, h1⟩
    · rintro ⟨⟨-, h2⟩, h1⟩; exact ⟨h1, h2⟩
  rw [sum_congr rfl hk, sum_comm]
  have hA : (0 : ℝ) ≤ 1 + (1 + Real.log K) / P := by
    have := Real.log_natCast_nonneg K
    positivity
  calc ∑ r ∈ (range (a + K * P)).filter Nat.Prime, ∑ k ∈ range K,
        (if r < a + k * P then (1 : ℝ) / ((a + k * P - r : ℕ) : ℝ) else 0)
      ≤ ∑ r ∈ (range (a + K * P)).filter Nat.Prime, (1 + (1 + Real.log K) / P) :=
        sum_le_sum (fun r _ => shifted_le a r P K hP)
    _ = (((range (a + K * P)).filter Nat.Prime).card : ℝ) * (1 + (1 + Real.log K) / P) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hA
        have h1 : ((range (a + K * P)).filter Nat.Prime).card = Nat.primeCounting' (a + K * P) :=
          Nat.primesBelow_card_eq_primeCounting' _
        have h2 : Nat.primeCounting' (a + K * P) ≤ Nat.primeCounting (a + K * P) :=
          Nat.monotone_primeCounting' (Nat.le_succ _)
        rw [h1]
        exact_mod_cast h2

/-- **Bounded baseline mean on every fixed progression.** For fixed `a` and step `P > 0` (fixed before `K`),
eventually `Σ_{k<K} B₀(a + kP) ≤ 3K`: the mean of the prime baseline over the first `K` members of the
progression is at most the absolute constant `3` (Chebyshev: `π(x) ≤ (log 4 + 1/2)·x/log x` eventually). -/
theorem baseline_mean (a P : ℕ) (hP : 0 < P) :
    ∀ᶠ K : ℕ in atTop, ∑ k ∈ range K, B0 (a + k * P) ≤ 3 * K := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hcheb := Chebyshev.eventually_primeCounting_le (ε := 1 / 2) (by norm_num)
  have htend : Tendsto (fun K : ℕ => ((a + K * P : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_atTop_mono (fun K => ?_) tendsto_id
    exact le_trans (Nat.le_mul_of_pos_right K hP) (Nat.le_add_left _ a)
  have hlog : Tendsto (fun K : ℕ => Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually hcheb, hlog.eventually_ge_atTop (4 * ((P : ℝ) + 1)),
    eventually_ge_atTop (4 * a + 1)] with K hπ hL hK
  simp only [Nat.floor_natCast] at hπ
  set x : ℝ := ((a + K * P : ℕ) : ℝ) with hx
  set L : ℝ := Real.log K with hLdef
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hxK : (K : ℝ) ≤ x := by
    rw [hx]; exact_mod_cast le_trans (Nat.le_mul_of_pos_right K hP) (Nat.le_add_left _ a)
  have hxle : x ≤ 5 / 4 * K * P := by
    have h4a : 4 * (a : ℝ) ≤ K := by exact_mod_cast (by omega : 4 * a ≤ K)
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
    have hKP : (K : ℝ) ≤ K * P := by nlinarith
    rw [hx]; push_cast; linarith
  have hL0 : 0 < L := by have : (0 : ℝ) < 4 * ((P : ℝ) + 1) := by positivity
                         linarith
  have hLx : L ≤ Real.log x := Real.log_le_log (by linarith) hxK
  have hLx0 : 0 < Real.log x := lt_of_lt_of_le hL0 hLx
  have hc : Real.log 4 + 1 / 2 ≤ 1.9 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have := Real.log_two_lt_d9
    rw [h4]; norm_num at this ⊢; linarith
  set c : ℝ := Real.log 4 + 1 / 2 with hcdef
  set A : ℝ := 1 + (1 + L) / P with hAdef
  have hA : 0 ≤ A := by rw [hAdef]; positivity
  have hAP : A * P = P + 1 + L := by
    rw [hAdef, add_mul, div_mul_cancel₀ _ hPR.ne', one_mul]; ring
  have hx0 : 0 ≤ x := le_trans (by positivity) hxK
  have hc0 : 0 ≤ c := by rw [hcdef]; have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  have e1 : c * x ≤ 1.9 * (5 / 4 * K * P) := mul_le_mul hc hxle hx0 (by norm_num)
  have hPL : (P : ℝ) + 1 + L ≤ 5 / 4 * L := by linarith
  have e2 : c * x * ((P : ℝ) + 1 + L) ≤ 1.9 * (5 / 4 * K * P) * (5 / 4 * L) :=
    mul_le_mul e1 hPL (by positivity) (by positivity)
  have hKP0 : (0 : ℝ) ≤ K * P := by positivity
  have e3 : (K : ℝ) * P * L ≤ K * P * Real.log x := mul_le_mul_of_nonneg_left hLx hKP0
  have h4 : c * x * A * P ≤ 3 * K * Real.log x * P := by
    rw [mul_assoc (c * x) A P, hAP]; nlinarith
  have h5 : c * x * A ≤ 3 * K * Real.log x := le_of_mul_le_mul_right h4 hPR
  have hsum := sum_B0_le a P K hP
  calc ∑ k ∈ range K, B0 (a + k * P) ≤ (Nat.primeCounting (a + K * P) : ℝ) * A := hsum
    _ ≤ c * x / Real.log x * A := mul_le_mul_of_nonneg_right hπ hA
    _ = c * x * A / Real.log x := by ring
    _ ≤ 3 * K := by rw [div_le_iff₀ hLx0]; linarith

open scoped Classical in
/-- The eligible baseline at any cutoff is dominated by `B₀`. -/
lemma base_le_B0 (n X : ℕ) : ∑ b ∈ E460Charge.baseSet n X, (1 : ℝ) / b ≤ B0 n := by
  have hmem : ∀ b ∈ E460Charge.baseSet n X, X < b ∧ b < n ∧ (n - b).Prime := by
    intro b hb
    simp only [E460Charge.baseSet, mem_filter, mem_Ioo] at hb
    exact ⟨hb.1.1, hb.1.2, hb.2.1⟩
  have hinj : Set.InjOn (fun b => n - b) (E460Charge.baseSet n X : Set ℕ) := by
    intro x hx y hy hxy
    have := (hmem x hx).2.1; have := (hmem y hy).2.1
    simp only at hxy; omega
  calc ∑ b ∈ E460Charge.baseSet n X, (1 : ℝ) / b
      = ∑ b ∈ E460Charge.baseSet n X, (1 : ℝ) / ((n - (n - b) : ℕ) : ℝ) :=
        sum_congr rfl (fun b hb => by rw [show n - (n - b) = b by have := (hmem b hb).2.1; omega])
    _ = ∑ r ∈ (E460Charge.baseSet n X).image (fun b => n - b), (1 : ℝ) / ((n - r : ℕ) : ℝ) :=
        (sum_image (f := fun r => (1 : ℝ) / ((n - r : ℕ) : ℝ)) hinj).symm
    _ ≤ B0 n := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro r hr
          simp only [mem_image] at hr
          obtain ⟨b, hb, rfl⟩ := hr
          obtain ⟨hXb, hbn, hp⟩ := hmem b hb
          simp only [mem_filter, mem_range]
          exact ⟨by omega, hp⟩
        · intro _ _ _; positivity

open scoped Classical in
/-- **Unbounded composite-tail mass with bounded prime baseline, in every residue class.** For every modulus
`M > 0`, residue `r`, bound `B`, start `N₀` and cutoff `X`, there is `n ≥ N₀` with `n ≡ r (mod M)`,
`B₀(n) ≤ 3`, and selected composite differences above `X` of reciprocal mass `≥ B`. Route: the checked
progression `modulus_progression` (partialSum `≥ B + X + 6` on all of `n₀ + kP`), the bounded baseline mean on
that fixed progression, and the exact accounting `exact_split` / `tail_accounting` / `gain_bounds` at cutoff `1`. -/
theorem composite_mass_unbounded (M r : ℕ) (hM : 0 < M) (B : ℝ) (N0 X : ℕ) :
    ∃ n ≥ N0, n % M = r % M ∧ B0 n ≤ 3 ∧
      B ≤ ∑ c ∈ (E460Charge.compSet n).filter (fun c => X < c), (1 : ℝ) / c := by
  obtain ⟨n0, hn0, P, hP, hr, hMP, hbig⟩ :=
    E460Modulus.modulus_progression M r hM (B + X + 6) (N0 + 2)
  obtain ⟨K, hK, hK1⟩ := ((baseline_mean n0 P hP).and (eventually_ge_atTop 1)).exists
  have hne : (range K).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨k, -, hk⟩ := exists_le_of_sum_le hne (f := fun k => B0 (n0 + k * P)) (g := fun _ => (3 : ℝ))
    (by rw [sum_const, card_range, nsmul_eq_mul]; linarith)
  set n := n0 + k * P with hn
  have hn2 : 2 ≤ n := by omega
  refine ⟨n, by omega, ?_, hk, ?_⟩
  · obtain ⟨t, rfl⟩ := hMP
    rw [hn, show n0 + k * (M * t) = n0 + M * (k * t) by ring, Nat.add_mul_mod_self_left, hr]
  -- exact accounting at cutoff `1`
  have hps := hbig k
  rw [← hn] at hps
  have hsplit := E460Charge.exact_split n 1 hn2 le_rfl (by omega)
  have hIcc : (Icc 2 1).filter (fun b => ∃ j, OMA.S_erdos_460.a n j = b) = ∅ := by
    ext b; simp only [mem_filter, mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hIcc, sum_empty] at hsplit
  have hacc := E460Charge.tail_accounting n 1 hn2 le_rfl
  have hone : (if 1 < n - 1 then (1 : ℝ) / ((n - 1 : ℕ) : ℝ) else 0) ≤ 1 := by
    split_ifs
    · rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ n - 1)
    · norm_num
  have hbase := base_le_B0 n 1
  have hgain : ∑ c ∈ E460Charge.compSet n, E460Charge.gain n 1 c ≤
      ∑ c ∈ E460Charge.compSet n, (1 : ℝ) / c := by
    refine sum_le_sum (fun c hc => ?_)
    have h := (E460Charge.gain_bounds n 1 c hn2 hc).2.1
    have hc2 : 2 ≤ c := by
      simp only [E460Charge.compSet, mem_filter, mem_Ico] at hc; exact hc.1.1
    rwa [if_pos (by omega)] at h
  have hsplitX := sum_filter_add_sum_filter_not (E460Charge.compSet n) (fun c => X < c) (fun c => (1 : ℝ) / c)
  have hsmall : ∑ c ∈ (E460Charge.compSet n).filter (fun c => ¬ X < c), (1 : ℝ) / c ≤ X + 1 := by
    calc ∑ c ∈ (E460Charge.compSet n).filter (fun c => ¬ X < c), (1 : ℝ) / c
        ≤ ∑ c ∈ (E460Charge.compSet n).filter (fun c => ¬ X < c), (1 : ℝ) := by
          refine sum_le_sum (fun c _ => ?_)
          rcases Nat.eq_zero_or_pos c with h0 | hpos
          · rw [h0]; norm_num
          · rw [div_le_one (by exact_mod_cast hpos)]; exact_mod_cast hpos
      _ = ((E460Charge.compSet n).filter (fun c => ¬ X < c)).card := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((range (X + 1)).card : ℝ) := by
          apply Nat.cast_le.mpr (card_le_card _)
          intro c hc
          simp only [mem_filter, mem_range] at hc ⊢; omega
      _ = X + 1 := by rw [card_range]; push_cast; ring
  linarith

/-- **Admissible (CRT) form.** If some `n* ≥ 1` has every prime `q ≤ X` dividing `n*` or `n* - 1`, then for every
`B`, `N₀` there are arbitrarily large `n ≥ N₀` in the same class modulo `primorial X` — hence with the same
ownership of all primes `≤ X` — with `B₀(n) ≤ 3` and selected composite mass above `X` at least `B`. -/
theorem admissible_composite_unbounded (X ns : ℕ) (hns : 1 ≤ ns)
    (hown : ∀ q : ℕ, q.Prime → q ≤ X → q ∣ ns ∨ q ∣ ns - 1) (B : ℝ) (N0 : ℕ) :
    ∃ n ≥ N0, (∀ q : ℕ, q.Prime → q ≤ X → q ∣ n ∨ q ∣ n - 1) ∧ B0 n ≤ 3 ∧
      B ≤ ∑ c ∈ (E460Charge.compSet n).filter (fun c => X < c), (1 : ℝ) / c := by
  obtain ⟨n, hn, hmod, hB0, hmass⟩ :=
    composite_mass_unbounded (primorial X) ns (primorial_pos X) B (N0 + 1) X
  refine ⟨n, by omega, fun q hq hqX => ?_, hB0, hmass⟩
  have hqM : q ∣ primorial X := E460Charge.prime_dvd_primorial hq hqX
  have hmodq : n ≡ ns [MOD q] := Nat.ModEq.of_dvd hqM hmod
  have hmodq1 : n - 1 ≡ ns - 1 [MOD q] := by
    have : (n - 1) + 1 ≡ (ns - 1) + 1 [MOD q] := by
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hns]
    exact Nat.ModEq.add_right_cancel' 1 this
  rcases hown q hq hqX with h | h
  · exact Or.inl ((Nat.ModEq.dvd_iff hmodq dvd_rfl).mpr h)
  · exact Or.inr ((Nat.ModEq.dvd_iff hmodq1 dvd_rfl).mpr h)

end E460Baseline

#print axioms E460Modulus.modulus_progression
#print axioms E460Charge.prime_owner
#print axioms E460Charge.exact_split
#print axioms E460Charge.tail_accounting
#print axioms E460Charge.gain_bounds
#print axioms E460Baseline.shifted_le
#print axioms E460Baseline.sum_B0_le
#print axioms E460Baseline.baseline_mean
#print axioms E460Baseline.base_le_B0
#print axioms E460Baseline.composite_mass_unbounded
#print axioms E460Baseline.admissible_composite_unbounded

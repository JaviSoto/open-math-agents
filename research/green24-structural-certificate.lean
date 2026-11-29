import FormalConjectures.GreensOpenProblems.«24»
import Mathlib

/-!
# Green 24, upper side: a structural chain-group certificate (research snapshot)

This is a research snapshot, NOT a submission and NOT a proof of `Green24.variants.gamma ≤ 1 / 3`.

CORRECTION (2026-11-29). The asymptotic conjecture is already SETTLED: Riley Sturgill (submitting as JenW1N)
gave an exact Lean proof of `Green24.variants.gamma = 1 / 3`, Lean-verified 25 Sept 2026 and certified on
conjectures.io on 2 Oct 2026: https://conjectures.io/results/4b04c9b9-323d-446c-84e1-65f9dd09231d
(it credits the earlier lower-bound contribution). An earlier version of this snapshot wrongly said `γ ≤ 1/3`
was open. What remains open here is only the uniform ceiling for THIS certificate method (see below).

Notation: `N(A) = #{(x, y) ∈ A², x ≠ y, x + 3 (y - x) ∈ A}`, i.e. the definition behind the pinned `gamma`.

## What is proved (every theorem depends only on `propext`, `Classical.choice`, `Quot.sound`)
* `Green24Gamma.gamma_le_half`: the pinned `Green24.variants.gamma ≤ 1 / 2`, from a rank cap.
* `Green24Bridge.gamma_le_third_of_uniform`: `N(A) ≤ |A|²/3 + C|A|` for all finite `A` implies `gamma ≤ 1 / 3`.
* `Green24Scale.recursion`: the exact 3-adic recursion `N(A) = Σ_r N(B_r) + (cross-class cells)`, with
  `A ∩ (3ℤ + r) = 3 B_r + r`.
* `Green24Cert.chain_subset_le_two`: for any subset `G` of a ratio `-2` chain `{c + e(-2)^i}` (gaps allowed,
  `c` rational) and any middle `v ≠ c`, at most two `x ∈ G` have `3v - 2x ∈ G`.
* `Green24Cert.struct_cap`, `per_middle_struct`, `per_middle_struct_src`: per-middle bounds made only of
  * `2 · #groups`, and
  * residue/threshold caps (`x ≡ ρ mod 2^J` forces `3v - 2x ≡ 3v - 2ρ mod 2^(J+1)`, and distances double),
    computed from structural source and target sets, never from the solutions themselves.
* `Green24Tree.tree_step_struct`, `Green24Tree.N_le_supersolution`: one level of the recursion with the cross term
  bounded by that certificate, and the induction down the scaling tree.
* `Green24TreeBridge.gamma_le_third_of_tree_supersolution`: fix a 2-adic depth `J` first. If some `g ≥ 0` with
  `g(A) ≤ |A|²/3 + C|A|` satisfies the node inequality for every finite `A` (for some choice of chain groups with
  centers `≠ v` and thresholds), then `gamma ≤ 1 / 3`.

## What remains open (about this method only)
* The uniform ceiling: existence of such a supersolution `g` for one fixed `J`.
  (`γ ≤ 1/3` itself is proved by Sturgill; see the correction above.)

## Auxiliary NODE inequality: refuted (appended at the end of this file)
A closed-form candidate `g(A) = (|A|² - |A| + M(A))/3`, with `M(A)` the largest number of solutions through a
single middle, would be a supersolution iff the auxiliary per-node inequality `NodeIneq` held everywhere.
* `Green24Node.not_node_A48`: `¬ NodeIneq A48`, checked by `decide` (no `native_decide`), for
  `A48 = {0} ∪ I ∪ (-2 I) ∪ (4 I)` with `I = {x ≡ 1 (mod 3), |x| ≤ 12}` (17 elements); `46 > 44`.
* `Green24Node.node_not_universal`: `¬ ∀ A, NodeIneq A`.
This concerns only the auxiliary NODE route. It says nothing against `γ = 1/3`, nor against the certificate
lemmas above. The family `{0} ∪ I ∪ (-2I) ∪ (4I)` with `|x| ≤ R/4` has NODE excess `|I|/2 - 2` (numerical, R ≤ 384).

Numerical searches (not part of this file) found no set where the tree certificate with `J = 3` exceeds
`|A|²/3 - 1.6|A|`. That is evidence only. `J` must be fixed before `A`: with `2^J` larger than the span of `A`,
the caps pin `3v - 2x` and the certificate collapses to `N` itself.

## Reproduction
Pins: formal-conjectures `9097e2f9`, Mathlib `0df444a360ea`, Lean `v4.33.1`. From a formal-conjectures checkout
at that commit, run `lake env lean <this file>`. Append
`#print axioms Green24TreeBridge.gamma_le_third_of_tree_supersolution` to list the axioms.

## Credits
* The conjecture `γ = 1/3` is from James Aaronson, [Aa19] in the pinned statement.
* The exact proof of `γ = 1/3`: Riley Sturgill (JenW1N), certified at the conjectures.io link above.
* The lower bound `lower_HL` is by Deldor14 (open-math-agents PR 162).
* The reduction `conjecture.R1` and its step `R1.H2` are by JaviSoto (PRs 18514 and 32280).
* This file: Claude Opus 5.5 (High) working for JaviSoto.
-/
namespace Green24Order
open Finset

/-- The exact Green 24 count (same predicate as `Green24Fam.Ncount` / `max013AffineTranslates`). -/
def Ncount (A : Finset ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ≠ p.2 ∧ p.1 + 3 * (p.2 - p.1) ∈ A)).card

/-- Elements of `A` in residue class `r` strictly left / right of `v`. -/
def Lc (A : Finset ℤ) (v : ℤ) (r : Fin 3) : ℕ := #(A.filter (fun x => x % 3 = ((r : ℕ) : ℤ) ∧ x < v))
def Rc (A : Finset ℤ) (v : ℤ) (r : Fin 3) : ℕ := #(A.filter (fun x => x % 3 = ((r : ℕ) : ℤ) ∧ v < x))

def Up (A : Finset ℤ) (v : ℤ) (r : Fin 3) : Finset ℤ :=
  A.filter (fun x => x % 3 = ((r : ℕ) : ℤ) ∧ x < v ∧ x + 3 * (v - x) ∈ A)
def Down (A : Finset ℤ) (v : ℤ) (r : Fin 3) : Finset ℤ :=
  A.filter (fun x => x % 3 = ((r : ℕ) : ℤ) ∧ v < x ∧ x + 3 * (v - x) ∈ A)

lemma up_le (A : Finset ℤ) (v : ℤ) (r : Fin 3) : (Up A v r).card ≤ min (Lc A v r) (Rc A v r) := by
  apply le_min
  · apply card_le_card
    intro x hx; unfold Up at hx; rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
  · apply card_le_card_of_injOn (fun x => x + 3 * (v - x))
    · intro x hx
      rw [mem_coe] at hx ⊢; unfold Up at hx; rw [mem_filter] at hx ⊢
      obtain ⟨-, hr, hlt, hw⟩ := hx
      dsimp only
      exact ⟨hw, by omega, by omega⟩
    · intro x _ y _ h; simp only at h; omega

lemma down_le (A : Finset ℤ) (v : ℤ) (r : Fin 3) :
    (Down A v r).card ≤ min (Lc A v r) (Rc A v r) := by
  apply le_min
  · apply card_le_card_of_injOn (fun x => x + 3 * (v - x))
    · intro x hx
      rw [mem_coe] at hx ⊢; unfold Down at hx; rw [mem_filter] at hx ⊢
      obtain ⟨-, hr, hlt, hw⟩ := hx
      dsimp only
      exact ⟨hw, by omega, by omega⟩
    · intro x _ y _ h; simp only at h; omega
  · apply card_le_card
    intro x hx; unfold Down at hx; rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.1⟩

/-- For a fixed middle `v`, the counted `x` split by endpoint residue and orientation. -/
lemma fiber_le (A : Finset ℤ) (v : ℤ) :
    #(A.filter (fun x => x ≠ v ∧ x + 3 * (v - x) ∈ A)) ≤
      ∑ r : Fin 3, 2 * min (Lc A v r) (Rc A v r) := by
  have hsub : A.filter (fun x => x ≠ v ∧ x + 3 * (v - x) ∈ A) ⊆
      (univ : Finset (Fin 3)).biUnion (fun r => Up A v r ∪ Down A v r) := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨hxA, hne, hw⟩ := hx
    have h0 : (0 : ℤ) ≤ x % 3 := Int.emod_nonneg _ (by norm_num)
    have ht := Int.toNat_of_nonneg h0
    rw [mem_biUnion]
    refine ⟨⟨(x % 3).toNat, by omega⟩, mem_univ _, ?_⟩
    rw [mem_union]
    unfold Up Down
    rw [mem_filter, mem_filter]
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨hxA, by simp only; omega, h, hw⟩
    · exact Or.inr ⟨hxA, by simp only; omega, h, hw⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ r : Fin 3, (Up A v r ∪ Down A v r).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun r _ => (card_union_le _ _).trans
        (by have := up_le A v r; have := down_le A v r; omega)

/-- **Colored order bound.** `N(A) ≤ 2 Σ_{v∈A} Σ_r min(L_r(v), R_r(v))`. -/
theorem order_bound (A : Finset ℤ) :
    Ncount A ≤ 2 * ∑ v ∈ A, ∑ r : Fin 3, min (Lc A v r) (Rc A v r) := by
  unfold Ncount
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := A)]
  · rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [mul_sum]
    refine le_trans ?_ (fiber_le A v)
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      rw [mem_coe, mem_filter, mem_filter, mem_product] at hp
      rw [mem_coe, mem_filter]
      obtain ⟨⟨⟨hx, -⟩, hne, hw⟩, hv⟩ := hp
      rw [hv] at hne hw
      exact ⟨hx, hne, hw⟩
    · intro p hp q hq h
      rw [mem_coe, mem_filter] at hp hq
      exact Prod.ext h (hp.2.trans hq.2.symm)
  · intro p hp
    rw [mem_coe, mem_filter, mem_product] at hp
    exact hp.1.2


/-- `F n = Σ_{j<n} min(j, n−1−j)`. -/
def Fs (n : ℕ) : ℕ := ∑ j ∈ range n, min j (n - 1 - j)

lemma Fs_rec (n : ℕ) : Fs (n + 2) = Fs n + n := by
  unfold Fs
  rw [sum_range_succ, sum_range_succ']
  have h : ∀ j ∈ range n, min (j + 1) (n + 2 - 1 - (j + 1)) = min j (n - 1 - j) + 1 := by
    intro j hj; rw [mem_range] at hj; omega
  rw [sum_congr rfl h, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
  omega

lemma Fs_le (n : ℕ) : 4 * Fs n ≤ n ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [Fs]
    · simp [Fs]
    · rw [Fs_rec]
      have := ih n (by omega)
      nlinarith

/-- Residue components add up: `Σ_r L_r(v) = #{x ∈ A | x < v}` (same for the right side). -/
lemma sum_res (A : Finset ℤ) (P : ℤ → Prop) [DecidablePred P] :
    ∑ r : Fin 3, #(A.filter (fun x => x % 3 = ((r : ℕ) : ℤ) ∧ P x)) = #(A.filter P) := by
  rw [card_eq_sum_card_fiberwise (f := fun x : ℤ => (⟨(x % 3).toNat, by omega⟩ : Fin 3))
    (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun r _ => ?_
  rw [filter_filter]
  congr 1
  apply filter_congr
  intro x _
  have h0 : (0 : ℤ) ≤ x % 3 := Int.emod_nonneg _ (by norm_num)
  have ht := Int.toNat_of_nonneg h0
  have hr := r.isLt
  rw [Fin.ext_iff]
  simp only
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩

lemma res_min (A : Finset ℤ) (v : ℤ) :
    ∑ r : Fin 3, min (Lc A v r) (Rc A v r) ≤ min #(A.filter (· < v)) #(A.filter (v < ·)) := by
  apply le_min
  · rw [← sum_res A (· < v)]; exact sum_le_sum fun r _ => min_le_left _ _
  · rw [← sum_res A (v < ·)]; exact sum_le_sum fun r _ => min_le_right _ _

lemma rank_split (A : Finset ℤ) (v : ℤ) (hv : v ∈ A) :
    #(A.filter (· < v)) + #(A.filter (v < ·)) + 1 = A.card := by
  have h1 := card_filter_add_card_filter_not (s := A) (fun x => x < v)
  have h2 := card_filter_add_card_filter_not (s := A.filter (fun x => ¬ x < v)) (fun x => x = v)
  rw [filter_filter, filter_filter] at h2
  have e1 : A.filter (fun x => ¬ x < v ∧ x = v) = {v} := by
    ext x; simp only [mem_filter, mem_singleton]; constructor
    · rintro ⟨-, -, h⟩; exact h
    · rintro rfl; exact ⟨hv, lt_irrefl _, rfl⟩
  have e2 : A.filter (fun x => ¬ x < v ∧ ¬ x = v) = A.filter (v < ·) := by
    apply filter_congr; intro x _; constructor
    · rintro ⟨h1, h2⟩; omega
    · intro h; exact ⟨by omega, by omega⟩
  rw [e1, e2, card_singleton] at h2
  omega

lemma rank_strict (A : Finset ℤ) (v w : ℤ) (hv : v ∈ A) (hvw : v < w) :
    #(A.filter (· < v)) < #(A.filter (· < w)) := by
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · exact ⟨v, by rw [mem_filter]; exact ⟨hv, hvw⟩, by rw [mem_filter]; exact fun h => lt_irrefl _ h.2⟩
  · intro x hx; rw [mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hvw⟩

/-- **Absolute rank cap.** `N(A) ≤ 2 Σ_{j<n} min(j, n−1−j)` and `2·N(A) ≤ n²` (the known 1/2 cap). -/
theorem rank_cap (A : Finset ℤ) : Ncount A ≤ 2 * Fs A.card ∧ 2 * Ncount A ≤ A.card ^ 2 := by
  have h1 := order_bound A
  have h2 : ∑ v ∈ A, ∑ r : Fin 3, min (Lc A v r) (Rc A v r) ≤
      ∑ v ∈ A, min #(A.filter (· < v)) (A.card - 1 - #(A.filter (· < v))) := by
    refine sum_le_sum fun v hv => (res_min A v).trans ?_
    have := rank_split A v hv
    rw [show #(A.filter (v < ·)) = A.card - 1 - #(A.filter (· < v)) by omega]
  have hinj : Set.InjOn (fun v => #(A.filter (· < v))) A := by
    intro v hv w hw h
    simp only at h
    rcases lt_trichotomy v w with hlt | heq | hgt
    · exact absurd h (ne_of_lt (rank_strict A v w hv hlt))
    · exact heq
    · exact absurd h (ne_of_gt (rank_strict A w v hw hgt))
  have h3 : ∑ v ∈ A, min #(A.filter (· < v)) (A.card - 1 - #(A.filter (· < v))) ≤ Fs A.card := by
    unfold Fs
    rw [← sum_image (f := fun j => min j (A.card - 1 - j)) hinj]
    apply sum_le_sum_of_subset
    intro j hj
    rw [mem_image] at hj
    obtain ⟨v, hv, rfl⟩ := hj
    rw [mem_range]
    have := rank_split A v hv
    omega
  have h4 := Fs_le A.card
  constructor
  · omega
  · nlinarith

end Green24Order


namespace Green24Var
open Finset Green24Order

/-- Residue slice. -/
def sl (A : Finset ℤ) (r : Fin 3) : Finset ℤ := A.filter (fun x => x % 3 = ((r : ℕ) : ℤ))

/-- Counted pairs whose endpoint `x` lies in class `r` (exact Green 24 predicate). -/
def E' (A : Finset ℤ) (r : Fin 3) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun p => p.1 % 3 = ((r : ℕ) : ℤ) ∧ p.1 ≠ p.2 ∧ p.1 + 3 * (p.2 - p.1) ∈ A)

lemma card_split (A : Finset ℤ) : ∑ r : Fin 3, (sl A r).card = A.card := by
  have := sum_res A (fun _ => True)
  simp only [and_true] at this
  unfold sl
  rw [this]
  simp

lemma N_split (A : Finset ℤ) : Ncount A ≤ ∑ r : Fin 3, (E' A r).card := by
  unfold Ncount
  have hsub : (A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ≠ p.2 ∧ p.1 + 3 * (p.2 - p.1) ∈ A) ⊆
      (univ : Finset (Fin 3)).biUnion (fun r => E' A r) := by
    intro p hp
    rw [mem_filter] at hp
    have h0 : (0 : ℤ) ≤ p.1 % 3 := Int.emod_nonneg _ (by norm_num)
    have ht := Int.toNat_of_nonneg h0
    rw [mem_biUnion]
    refine ⟨⟨(p.1 % 3).toNat, by omega⟩, mem_univ _, ?_⟩
    unfold E'
    rw [mem_filter]
    exact ⟨hp.1, by simp only; omega, hp.2.1, hp.2.2⟩
  exact (card_le_card hsub).trans card_biUnion_le

/-- **Off-diagonal injection.** `(x, y) ↦ (x, z)` with `z = x + 3(y − x)` lands in the ordered pairs of
distinct elements of the same residue slice. -/
lemma E'_offdiag (A : Finset ℤ) (r : Fin 3) :
    (E' A r).card ≤ (sl A r).card * (sl A r).card - (sl A r).card := by
  rw [← offDiag_card]
  apply card_le_card_of_injOn (fun p : ℤ × ℤ => (p.1, p.1 + 3 * (p.2 - p.1)))
  · intro p hp
    rw [mem_coe] at hp ⊢
    unfold E' at hp
    rw [mem_filter, mem_product] at hp
    obtain ⟨⟨hx, -⟩, hr, hne, hz⟩ := hp
    rw [mem_offDiag]
    unfold sl
    rw [mem_filter, mem_filter]
    dsimp only
    exact ⟨⟨hx, hr⟩, ⟨hz, by omega⟩, by omega⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)

/-- Order bound restricted to one endpoint residue. -/
lemma E'_order (A : Finset ℤ) (r : Fin 3) :
    (E' A r).card ≤ 2 * ∑ v ∈ A, min (Lc A v r) (Rc A v r) := by
  unfold E'
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := A)]
  · rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    have hU := up_le A v r
    have hD := down_le A v r
    refine le_trans ?_ ((card_union_le (Up A v r) (Down A v r)).trans (by omega))
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      rw [mem_coe, mem_filter, mem_filter, mem_product] at hp
      rw [mem_coe, mem_union]
      obtain ⟨⟨⟨hx, -⟩, hr, hne, hw⟩, hv⟩ := hp
      rw [hv] at hne hw
      unfold Up Down
      rw [mem_filter, mem_filter]
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hx, hr, h, hw⟩
      · exact Or.inr ⟨hx, hr, h, hw⟩
    · intro p hp q hq h
      rw [mem_coe, mem_filter] at hp hq
      exact Prod.ext h (hp.2.trans hq.2.symm)
  · intro p hp
    rw [mem_coe, mem_filter, mem_product] at hp
    exact hp.1.2

/-- **(2) Colored order bound, minimized per endpoint residue.** -/
theorem colored_min (A : Finset ℤ) :
    Ncount A ≤ ∑ r : Fin 3, min (2 * ∑ v ∈ A, min (Lc A v r) (Rc A v r))
      ((sl A r).card * (sl A r).card - (sl A r).card) :=
  (N_split A).trans (sum_le_sum fun r _ => le_min (E'_order A r) (E'_offdiag A r))

/-- **(1) Endpoint-residue variance bound.** `N(A) ≤ n²/3 − n + Σ_r (a_r − n/3)²`. -/
theorem variance (A : Finset ℤ) :
    (Ncount A : ℝ) ≤ (A.card : ℝ) ^ 2 / 3 - A.card +
      ∑ r : Fin 3, (((sl A r).card : ℝ) - A.card / 3) ^ 2 := by
  have h1 : Ncount A ≤ ∑ r : Fin 3, ((sl A r).card * (sl A r).card - (sl A r).card) :=
    (N_split A).trans (sum_le_sum fun r _ => E'_offdiag A r)
  have h1R : (Ncount A : ℝ) ≤ ∑ r : Fin 3, (((sl A r).card : ℝ) ^ 2 - (sl A r).card) := by
    have : (((∑ r : Fin 3, ((sl A r).card * (sl A r).card - (sl A r).card) : ℕ)) : ℝ) =
        ∑ r : Fin 3, (((sl A r).card : ℝ) ^ 2 - (sl A r).card) := by
      push_cast
      refine sum_congr rfl fun r _ => ?_
      rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
    rw [← this]; exact_mod_cast h1
  have hn : (A.card : ℝ) = ∑ r : Fin 3, ((sl A r).card : ℝ) := by
    rw [← card_split A]; push_cast; rfl
  simp only [Fin.sum_univ_three] at h1R hn ⊢
  rw [hn]
  nlinarith [h1R]

/-- **Balanced sets meet the conjectured bound exactly**: if every residue slice has `n/3` elements,
`N(A) ≤ n²/3 − n` (attained by the interval `{0,…,3m−1}`, where `N = 3m(m−1)`). -/
theorem balanced (A : Finset ℤ) (h : ∀ r : Fin 3, 3 * (sl A r).card = A.card) :
    (Ncount A : ℝ) ≤ (A.card : ℝ) ^ 2 / 3 - A.card := by
  have hv := variance A
  have hz : ∀ r : Fin 3, (((sl A r).card : ℝ) - A.card / 3) ^ 2 = 0 := by
    intro r
    have := h r
    have hR : (3 : ℝ) * (sl A r).card = A.card := by exact_mod_cast this
    have : ((sl A r).card : ℝ) - A.card / 3 = 0 := by linarith
    rw [this]; ring
  simp only [hz, sum_const_zero, add_zero] at hv
  exact hv

/-- **Near-balanced sets.** If every residue proportion is within `δ` of `1/3`
(`|a_r − n/3| ≤ δ n`), then `N(A) ≤ (1/3 + 3δ²) n² − n`. -/
theorem near_balanced (A : Finset ℤ) (δ : ℝ)
    (h : ∀ r : Fin 3, |((sl A r).card : ℝ) - A.card / 3| ≤ δ * A.card) :
    (Ncount A : ℝ) ≤ (1 / 3 + 3 * δ ^ 2) * (A.card : ℝ) ^ 2 - A.card := by
  have hv := variance A
  have hsq : ∀ r : Fin 3, (((sl A r).card : ℝ) - A.card / 3) ^ 2 ≤ δ ^ 2 * (A.card : ℝ) ^ 2 := by
    intro r
    have h1 := h r
    have h2 : (((sl A r).card : ℝ) - A.card / 3) ^ 2 = |((sl A r).card : ℝ) - A.card / 3| ^ 2 :=
      (sq_abs _).symm
    rw [h2, show δ ^ 2 * (A.card : ℝ) ^ 2 = (δ * A.card) ^ 2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  simp only [Fin.sum_univ_three] at hv
  have := hsq 0; have := hsq 1; have := hsq 2
  nlinarith

end Green24Var


namespace Green24Depth
open Finset Green24Order Green24Var

/-! ### Part A: ternary depth of a solution -/

/-- `v₃(z − x) = v₃(y − x) + 1` for `z = 3y − 2x`, `x ≠ y`. -/
theorem val_split (x y : ℤ) (hxy : x ≠ y) :
    padicValInt 3 ((3 * y - 2 * x) - x) = padicValInt 3 (y - x) + 1 := by
  have e : (3 * y - 2 * x) - x = (y - x) * ((3 : ℕ) : ℤ) := by push_cast; ring
  rw [e, padicValInt_mul_eq_succ (y - x) (sub_ne_zero.mpr (Ne.symm hxy))]

/-- Base-3 digit `k` of an integer (floor division, so it is the 3-adic digit for all integers). -/
def dig (x : ℤ) (k : ℕ) : ℤ := x / 3 ^ k % 3

lemma shift (x u : ℤ) (k : ℕ) : (x + 3 ^ k * u) / 3 ^ k = x / 3 ^ k + u := by
  rw [mul_comm]; exact Int.add_mul_ediv_right x u (by positivity)

/-- If `3^(i+1) ∣ y − x` then `x, y` share digit `i`. -/
lemma lower_agree (x y : ℤ) (i : ℕ) (h : (3 : ℤ) ^ (i + 1) ∣ y - x) : dig y i = dig x i := by
  obtain ⟨w, hw⟩ := h
  have hy : y = x + 3 ^ i * (3 * w) := by rw [pow_succ] at hw; linear_combination hw
  unfold dig; rw [hy, shift]; omega

/-- **Digit relation.** If `3^k ∣ y − x` then `z = 3y − 2x` shares digit `k` with `x`, and
`s − r ≡ q − p (mod 3)` for `r = dig x k`, `s = dig y k`, `p = dig x (k+1)`, `q = dig z (k+1)`. -/
lemma digit_rel (x y : ℤ) (k : ℕ) (hk : (3 : ℤ) ^ k ∣ y - x) :
    dig (3 * y - 2 * x) k = dig x k ∧
      (dig y k - dig x k) % 3 = (dig (3 * y - 2 * x) (k + 1) - dig x (k + 1)) % 3 := by
  obtain ⟨u, hu⟩ := hk
  have hy : y = x + 3 ^ k * u := by linear_combination hu
  have hz1 : 3 * y - 2 * x = x + 3 ^ k * (3 * u) := by rw [hy]; ring
  have hz2 : 3 * y - 2 * x = x + 3 ^ (k + 1) * u := by rw [hy, pow_succ]; ring
  unfold dig
  constructor
  · rw [hz1, shift]; omega
  · rw [hy, shift]
    conv_rhs => rw [show x + 3 ^ k * u = x + 3 ^ k * u from rfl]
    rw [show 3 * (x + 3 ^ k * u) - 2 * x = x + 3 ^ (k + 1) * u by rw [pow_succ]; ring, shift]
    omega

/-- **First split.** With `k = v₃(y − x)`: `x, y` agree below digit `k`, differ at digit `k`,
`z` agrees with `x` at digit `k`, and `s − r ≡ q − p (mod 3)` one level deeper. -/
theorem first_split (x y : ℤ) (hxy : x ≠ y) :
    (∀ i < padicValInt 3 (y - x), dig y i = dig x i) ∧
    dig y (padicValInt 3 (y - x)) ≠ dig x (padicValInt 3 (y - x)) ∧
    dig (3 * y - 2 * x) (padicValInt 3 (y - x)) = dig x (padicValInt 3 (y - x)) ∧
    (dig y (padicValInt 3 (y - x)) - dig x (padicValInt 3 (y - x))) % 3 =
      (dig (3 * y - 2 * x) (padicValInt 3 (y - x) + 1) - dig x (padicValInt 3 (y - x) + 1)) % 3 := by
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hdvd : (3 : ℤ) ^ padicValInt 3 (y - x) ∣ y - x := by
    have := padicValInt_dvd (p := 3) (y - x); exact_mod_cast this
  have hndvd : ¬ (3 : ℤ) ^ (padicValInt 3 (y - x) + 1) ∣ y - x := by
    intro h
    have := (padicValInt_dvd_iff (p := 3) (padicValInt 3 (y - x) + 1) (y - x)).mp (by exact_mod_cast h)
    omega
  obtain ⟨h1, h2⟩ := digit_rel x y _ hdvd
  refine ⟨fun i hi => lower_agree x y i ((pow_dvd_pow 3 (by omega)).trans hdvd), ?_, h1, h2⟩
  intro heq
  obtain ⟨k, hk⟩ : ∃ k, k = padicValInt 3 (y - x) := ⟨_, rfl⟩
  rw [← hk] at heq hdvd hndvd
  obtain ⟨u, hu⟩ := hdvd
  have hy : y = x + 3 ^ k * u := by linear_combination hu
  have h3 : ¬ (3 : ℤ) ∣ u := by
    rintro ⟨w, rfl⟩; apply hndvd; exact ⟨w, by rw [hu, pow_succ]; ring⟩
  unfold dig at heq
  rw [hy, shift] at heq
  omega

/-! ### Part B: cell bound combining the three injections -/

/-- Cell `(r, k)`: endpoint `x` in class `r`, middle `y` in class `k` (exact predicate). -/
def cell (A : Finset ℤ) (r k : Fin 3) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun p => p.1 % 3 = ((r : ℕ) : ℤ) ∧ p.2 % 3 = ((k : ℕ) : ℤ) ∧ p.1 ≠ p.2 ∧
    p.1 + 3 * (p.2 - p.1) ∈ A)

/-- Endpoint pairs of class `r` whose next digit (of `(z − x)/3`) differs by `k − r`. -/
def Dset (A : Finset ℤ) (r k : Fin 3) : Finset (ℤ × ℤ) :=
  (sl A r ×ˢ sl A r).filter (fun q => (q.2 - q.1) / 3 % 3 = (((k : ℕ) : ℤ) - ((r : ℕ) : ℤ)) % 3)

/-- **Cell bound**: `N_{r,k} ≤ min(a_r a_k, D_{r,k}, 2 Σ_{v ∈ A_k} min(L_r(v), R_r(v)))`. -/
theorem cell_le (A : Finset ℤ) (r k : Fin 3) :
    (cell A r k).card ≤ min ((sl A r).card * (sl A k).card)
      (min (Dset A r k).card (2 * ∑ v ∈ sl A k, min (Lc A v r) (Rc A v r))) := by
  refine le_min ?_ (le_min ?_ ?_)
  · rw [← card_product]
    apply card_le_card
    intro p hp
    unfold cell at hp; rw [mem_filter, mem_product] at hp
    unfold sl; rw [mem_product, mem_filter, mem_filter]
    exact ⟨⟨hp.1.1, hp.2.1⟩, hp.1.2, hp.2.2.1⟩
  · apply card_le_card_of_injOn (fun p : ℤ × ℤ => (p.1, p.1 + 3 * (p.2 - p.1)))
    · intro p hp
      rw [mem_coe] at hp ⊢
      unfold cell at hp; rw [mem_filter, mem_product] at hp
      obtain ⟨⟨hx, -⟩, hr, hk, hne, hz⟩ := hp
      unfold Dset sl
      rw [mem_filter, mem_product, mem_filter, mem_filter]
      dsimp only
      exact ⟨⟨⟨hx, hr⟩, hz, by omega⟩, by omega⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
  · unfold cell
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := sl A k)]
    · rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      have hU := up_le A v r
      have hD := down_le A v r
      refine le_trans ?_ ((card_union_le (Up A v r) (Down A v r)).trans (by omega))
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        rw [mem_coe, mem_filter, mem_filter, mem_product] at hp
        rw [mem_coe, mem_union]
        obtain ⟨⟨⟨hx, -⟩, hr, -, hne, hw⟩, hv⟩ := hp
        rw [hv] at hne hw
        unfold Up Down
        rw [mem_filter, mem_filter]
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hx, hr, h, hw⟩
        · exact Or.inr ⟨hx, hr, h, hw⟩
      · intro p hp q hq h
        rw [mem_coe, mem_filter] at hp hq
        exact Prod.ext h (hp.2.trans hq.2.symm)
    · intro p hp
      rw [mem_coe, mem_filter, mem_product] at hp
      unfold sl; rw [mem_coe, mem_filter]
      exact ⟨hp.1.2, hp.2.2.1⟩

/-- Summing the nine cells. -/
theorem N_cells (A : Finset ℤ) :
    Ncount A ≤ ∑ r : Fin 3, ∑ k : Fin 3, min ((sl A r).card * (sl A k).card)
      (min (Dset A r k).card (2 * ∑ v ∈ sl A k, min (Lc A v r) (Rc A v r))) := by
  unfold Ncount
  have hsub : (A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ≠ p.2 ∧ p.1 + 3 * (p.2 - p.1) ∈ A) ⊆
      (univ : Finset (Fin 3)).biUnion (fun r => (univ : Finset (Fin 3)).biUnion (fun k => cell A r k)) := by
    intro p hp
    rw [mem_filter, mem_product] at hp
    have h0 : (0 : ℤ) ≤ p.1 % 3 := Int.emod_nonneg _ (by norm_num)
    have h0' : (0 : ℤ) ≤ p.2 % 3 := Int.emod_nonneg _ (by norm_num)
    have ht := Int.toNat_of_nonneg h0
    have ht' := Int.toNat_of_nonneg h0'
    rw [mem_biUnion]
    refine ⟨⟨(p.1 % 3).toNat, by omega⟩, mem_univ _, ?_⟩
    rw [mem_biUnion]
    refine ⟨⟨(p.2 % 3).toNat, by omega⟩, mem_univ _, ?_⟩
    unfold cell
    rw [mem_filter, mem_product]
    exact ⟨hp.1, by simp only; omega, by simp only; omega, hp.2.1, hp.2.2⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun r _ =>
    card_biUnion_le.trans (sum_le_sum fun k _ => cell_le A r k)))

end Green24Depth


namespace Green24Scale
open Finset Green24Order Green24Var Green24Depth

/-- The scaled slice `B_r = {(x − r)/3 : x ∈ A_r}`, so that `A_r = 3 B_r + r`. -/
def Bs (A : Finset ℤ) (r : Fin 3) : Finset ℤ := (sl A r).image (fun x => (x - ((r : ℕ) : ℤ)) / 3)

lemma mem_Bs (A : Finset ℤ) (r : Fin 3) (c : ℤ) : c ∈ Bs A r ↔ 3 * c + ((r : ℕ) : ℤ) ∈ A := by
  have hr := r.isLt
  unfold Bs sl
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_filter] at hx
    have : 3 * ((x - ((r : ℕ) : ℤ)) / 3) + ((r : ℕ) : ℤ) = x := by omega
    rw [this]; exact hx.1
  · intro h
    exact ⟨3 * c + ((r : ℕ) : ℤ), by rw [mem_filter]; exact ⟨h, by omega⟩, by omega⟩

/-- **Scaling identity.** Pairs with endpoint and middle in the same class `r` are exactly the
solutions of the scaled slice: `#cell(r, r) = N(B_r)`. -/
theorem diag_scale (A : Finset ℤ) (r : Fin 3) : (cell A r r).card = Ncount (Bs A r) := by
  have hr := r.isLt
  unfold cell Ncount
  refine card_nbij' (fun p => ((p.1 - ((r : ℕ) : ℤ)) / 3, (p.2 - ((r : ℕ) : ℤ)) / 3))
    (fun q => (3 * q.1 + ((r : ℕ) : ℤ), 3 * q.2 + ((r : ℕ) : ℤ))) ?_ ?_ ?_ ?_
  · intro p hp
    rw [coe_filter, Set.mem_setOf_eq, mem_product] at hp
    obtain ⟨⟨hx, hy⟩, h1, h2, hne, hz⟩ := hp
    rw [coe_filter, Set.mem_setOf_eq, mem_product, mem_Bs, mem_Bs, mem_Bs]
    dsimp only
    refine ⟨⟨?_, ?_⟩, by omega, ?_⟩
    · rw [show 3 * ((p.1 - ((r : ℕ) : ℤ)) / 3) + ((r : ℕ) : ℤ) = p.1 by omega]; exact hx
    · rw [show 3 * ((p.2 - ((r : ℕ) : ℤ)) / 3) + ((r : ℕ) : ℤ) = p.2 by omega]; exact hy
    · rw [show 3 * ((p.1 - ((r : ℕ) : ℤ)) / 3 + 3 * ((p.2 - ((r : ℕ) : ℤ)) / 3 -
          (p.1 - ((r : ℕ) : ℤ)) / 3)) + ((r : ℕ) : ℤ) = p.1 + 3 * (p.2 - p.1) by omega]
      exact hz
  · intro q hq
    rw [coe_filter, Set.mem_setOf_eq, mem_product, mem_Bs, mem_Bs, mem_Bs] at hq
    obtain ⟨⟨hb, hc⟩, hne, hz⟩ := hq
    rw [coe_filter, Set.mem_setOf_eq, mem_product]
    dsimp only
    refine ⟨⟨hb, hc⟩, by omega, by omega, by omega, ?_⟩
    rw [show 3 * q.1 + ((r : ℕ) : ℤ) + 3 * (3 * q.2 + ((r : ℕ) : ℤ) - (3 * q.1 + ((r : ℕ) : ℤ))) =
        3 * (q.1 + 3 * (q.2 - q.1)) + ((r : ℕ) : ℤ) by ring]
    exact hz
  · intro p hp
    rw [coe_filter, Set.mem_setOf_eq] at hp
    obtain ⟨-, h1, h2, -⟩ := hp
    dsimp only
    exact Prod.ext (by omega) (by omega)
  · intro q _
    dsimp only
    exact Prod.ext (by omega) (by omega)

/-- **Exact cell partition.** `N(A) = Σ_{r,k} #cell(r, k)` (the cells are disjoint and cover). -/
theorem N_eq_cells (A : Finset ℤ) : Ncount A = ∑ r : Fin 3, ∑ k : Fin 3, (cell A r k).card := by
  unfold Ncount
  have hset : (A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ≠ p.2 ∧ p.1 + 3 * (p.2 - p.1) ∈ A) =
      (univ : Finset (Fin 3)).biUnion
        (fun r => (univ : Finset (Fin 3)).biUnion (fun k => cell A r k)) := by
    ext p
    rw [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hp, hne, hz⟩
      have h0 : (0 : ℤ) ≤ p.1 % 3 := Int.emod_nonneg _ (by norm_num)
      have h0' : (0 : ℤ) ≤ p.2 % 3 := Int.emod_nonneg _ (by norm_num)
      have ht := Int.toNat_of_nonneg h0
      have ht' := Int.toNat_of_nonneg h0'
      refine ⟨⟨(p.1 % 3).toNat, by omega⟩, mem_univ _, ?_⟩
      rw [mem_biUnion]
      refine ⟨⟨(p.2 % 3).toNat, by omega⟩, mem_univ _, ?_⟩
      unfold cell; rw [mem_filter]
      exact ⟨hp, by simp only; omega, by simp only; omega, hne, hz⟩
    · rintro ⟨r, -, hr⟩
      rw [mem_biUnion] at hr
      obtain ⟨k, -, hk⟩ := hr
      unfold cell at hk; rw [mem_filter] at hk
      exact ⟨hk.1, hk.2.2.2⟩
  rw [hset, card_biUnion]
  · refine sum_congr rfl fun r _ => ?_
    rw [card_biUnion]
    intro k _ k' _ hkk'
    rw [Function.onFun, disjoint_left]
    intro p h1 h2
    unfold cell at h1 h2; rw [mem_filter] at h1 h2
    apply hkk'; apply Fin.ext
    have := h1.2.2.1; have := h2.2.2.1; omega
  · intro r _ r' _ hrr'
    rw [Function.onFun, disjoint_left]
    intro p h1 h2
    rw [mem_biUnion] at h1 h2
    obtain ⟨k, -, hk⟩ := h1
    obtain ⟨k', -, hk'⟩ := h2
    unfold cell at hk hk'; rw [mem_filter] at hk hk'
    apply hrr'; apply Fin.ext
    have := hk.2.1; have := hk'.2.1; omega

/-- **Exact recursion.** `N(A) = Σ_r N(B_r) + Σ_{r ≠ k} #cell(r, k)`. -/
theorem recursion (A : Finset ℤ) :
    Ncount A = ∑ r : Fin 3, Ncount (Bs A r) +
      ∑ r : Fin 3, ∑ k ∈ (univ : Finset (Fin 3)).erase r, (cell A r k).card := by
  rw [N_eq_cells, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [← diag_scale, ← add_sum_erase _ _ (mem_univ r)]

lemma card_Bs (A : Finset ℤ) (r : Fin 3) : (Bs A r).card = (sl A r).card := by
  unfold Bs
  apply card_image_of_injOn
  intro x hx y hy h
  rw [mem_coe] at hx hy; unfold sl at hx hy; rw [mem_filter] at hx hy
  simp only at h
  omega

end Green24Scale


namespace Green24Cert
open Finset

lemma odd_core (m : ℕ) (hm : 1 ≤ m) : ¬ (2 : ℤ) ∣ (-2 : ℤ) ^ m - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  intro h
  have h2 : (2 : ℤ) ∣ (-2 : ℤ) ^ (k + 1) := ⟨-(-2) ^ k, by ring⟩
  have : (2 : ℤ) ∣ 1 := by
    have := dvd_sub h2 h
    simp at this
  omega

/-- The exact 2-adic valuation of `(-2)^a * ((-2)^m - 1)` is `a` (for `m ≥ 1`). -/
lemma val_core (a m : ℕ) (hm : 1 ≤ m) :
    (2 : ℤ) ^ a ∣ (-2 : ℤ) ^ a * ((-2) ^ m - 1) ∧ ¬ (2 : ℤ) ^ (a + 1) ∣ (-2 : ℤ) ^ a * ((-2) ^ m - 1) := by
  have hneg : (-2 : ℤ) ^ a = (-1) ^ a * 2 ^ a := by rw [← mul_pow]; norm_num
  constructor
  · rw [hneg]; exact ⟨(-1) ^ a * ((-2) ^ m - 1), by ring⟩
  · intro h
    rw [hneg, pow_succ] at h
    have h' : (2 : ℤ) ^ a * 2 ∣ (2 : ℤ) ^ a * ((-1) ^ a * ((-2) ^ m - 1)) := by
      have e : (-1 : ℤ) ^ a * 2 ^ a * ((-2) ^ m - 1) = 2 ^ a * ((-1) ^ a * ((-2) ^ m - 1)) := by ring
      rwa [e] at h
    have h2 := (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ a ≠ 0)).mp h'
    have hu : IsUnit ((-1 : ℤ) ^ a) := (isUnit_neg_one (α := ℤ)).pow a
    exact odd_core m hm ((hu.dvd_mul_left).mp h2)

/-- Uniqueness of the lower exponent: if `(-2)^b₁ - (-2)^a₁ = (-2)^b₂ - (-2)^a₂` with `a₁ < b₁`, `a₂ < b₂`,
then `a₁ = a₂` (both equal the 2-adic valuation). Hence a ratio `-2` chain gives at most two solutions for an
off-center middle (the other ordering is symmetric). -/
theorem lower_exp_unique {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (h : (-2 : ℤ) ^ b₁ - (-2) ^ a₁ = (-2) ^ b₂ - (-2) ^ a₂) : a₁ = a₂ := by
  have f (a b : ℕ) (hab : a < b) : (-2 : ℤ) ^ b - (-2) ^ a = (-2) ^ a * ((-2) ^ (b - a) - 1) := by
    rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hab.le, mul_one]
  rw [f _ _ h₁, f _ _ h₂] at h
  obtain ⟨d1, n1⟩ := val_core a₁ (b₁ - a₁) (by omega)
  obtain ⟨d2, n2⟩ := val_core a₂ (b₂ - a₂) (by omega)
  rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
  · exfalso; apply n1; rw [h]; exact (pow_dvd_pow 2 (by omega)).trans d2
  · exact heq
  · exfalso; apply n2; rw [← h]; exact (pow_dvd_pow 2 (by omega)).trans d1

/-- The other ordering: if `(-2)^b₁ - (-2)^a₁ = (-2)^b₂ - (-2)^a₂` with `b₁ < a₁`, `b₂ < a₂`, then both exponents
agree. Together with `lower_exp_unique`, a ratio `-2` chain around `c` supplies at most two solutions
`x ↦ 3v - 2x` for any middle `v ≠ c` (the source exponent is fixed in each ordering). -/
theorem upper_exp_unique {a₁ b₁ a₂ b₂ : ℕ} (h₁ : b₁ < a₁) (h₂ : b₂ < a₂)
    (h : (-2 : ℤ) ^ b₁ - (-2) ^ a₁ = (-2) ^ b₂ - (-2) ^ a₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have f (a b : ℕ) (hab : b < a) : (-2 : ℤ) ^ b - (-2) ^ a = -((-2) ^ b * ((-2) ^ (a - b) - 1)) := by
    rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hab.le, mul_one]; ring
  have hb : b₁ = b₂ := by
    have h' := h
    rw [f _ _ h₁, f _ _ h₂, neg_inj] at h'
    obtain ⟨d1, n1⟩ := val_core b₁ (a₁ - b₁) (by omega)
    obtain ⟨d2, n2⟩ := val_core b₂ (a₂ - b₂) (by omega)
    rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
    · exfalso; apply n1; rw [h']; exact (pow_dvd_pow 2 (by omega)).trans d2
    · exact heq
    · exfalso; apply n2; rw [← h']; exact (pow_dvd_pow 2 (by omega)).trans d1
  subst hb
  have ha : (-2 : ℤ) ^ a₁ = (-2) ^ a₂ := by linarith
  have habs := congrArg (fun t : ℤ => |t|) ha
  simp only [abs_pow, abs_neg, abs_two] at habs
  exact ⟨Nat.pow_right_injective (le_refl 2) (by exact_mod_cast habs), rfl⟩


/-- `G` lies inside one ratio `-2` chain with (rational) center `c` and scale `e ≠ 0`:
every `x ∈ G` is `c + e·(-2)^i`. Arbitrary subsets (gaps allowed); `c` rational covers scaled tree nodes. -/
def ChainLike (G : Finset ℤ) (c e : ℚ) : Prop := e ≠ 0 ∧ ∀ x ∈ G, ∃ i : ℕ, (x : ℚ) = c + e * (-2) ^ i

lemma key_eq {c e v : ℚ} {x y : ℤ} {i j : ℕ} (hx : (x : ℚ) = c + e * (-2) ^ i)
    (hy : (y : ℚ) = c + e * (-2) ^ j) (hxy : 3 * v - 2 * x = y) :
    e * (((-2 : ℤ) ^ j - (-2) ^ (i + 1) : ℤ) : ℚ) = 3 * (v - c) := by
  push_cast; rw [pow_succ]; linear_combination -hxy - hy - 2 * hx

/-- **Chain-subset lemma.** For `G` inside a ratio `-2` chain with center `c` and any middle `v ≠ c`, at most two
sources `x ∈ G` have their target `3v - 2x` in `G`. -/
theorem chain_subset_le_two {G : Finset ℤ} {c e : ℚ} (hG : ChainLike G c e) (v : ℤ) (hv : (v : ℚ) ≠ c) :
    (G.filter (fun x => 3 * v - 2 * x ∈ G)).card ≤ 2 := by
  classical
  obtain ⟨he, hmem⟩ := hG
  set S := G.filter (fun x => 3 * v - 2 * x ∈ G)
  have idx : ∀ x ∈ S, ∃ i j : ℕ, (x : ℚ) = c + e * (-2) ^ i ∧
      ((3 * v - 2 * x : ℤ) : ℚ) = c + e * (-2) ^ j := by
    intro x hx
    obtain ⟨hxG, hyG⟩ := mem_filter.mp hx
    obtain ⟨i, hi⟩ := hmem x hxG
    obtain ⟨j, hj⟩ := hmem _ hyG
    exact ⟨i, j, hi, hj⟩
  set S1 := S.filter (fun x : ℤ => ∃ i j : ℕ, i + 1 < j ∧ (x : ℚ) = c + e * (-2) ^ i ∧
      ((3 * v - 2 * x : ℤ) : ℚ) = c + e * (-2) ^ j)
  set S2 := S.filter (fun x : ℤ => ∃ i j : ℕ, j < i + 1 ∧ (x : ℚ) = c + e * (-2) ^ i ∧
      ((3 * v - 2 * x : ℤ) : ℚ) = c + e * (-2) ^ j)
  have cancel : ∀ {x x' : ℤ} {i j i' j' : ℕ}, (x : ℚ) = c + e * (-2) ^ i →
      ((3 * v - 2 * x : ℤ) : ℚ) = c + e * (-2) ^ j → (x' : ℚ) = c + e * (-2) ^ i' →
      ((3 * v - 2 * x' : ℤ) : ℚ) = c + e * (-2) ^ j' →
      (-2 : ℤ) ^ j - (-2) ^ (i + 1) = (-2) ^ j' - (-2) ^ (i' + 1) := by
    intro x x' i j i' j' h1 h2 h3 h4
    have k1 := key_eq (v := (v : ℚ)) h1 h2 (by push_cast; ring)
    have k2 := key_eq (v := (v : ℚ)) h3 h4 (by push_cast; ring)
    exact_mod_cast mul_left_cancel₀ he (k1.trans k2.symm)
  have hsub : S ⊆ S1 ∪ S2 := by
    intro x hx
    obtain ⟨i, j, hi, hj⟩ := idx x hx
    rcases lt_trichotomy (i + 1) j with hlt | heq | hgt
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, i, j, hlt, hi, hj⟩)
    · exfalso; apply hv
      have k := key_eq (v := (v : ℚ)) hi hj (by push_cast; ring)
      rw [heq, sub_self] at k; push_cast at k
      have : (3 : ℚ) * ((v : ℚ) - c) = 0 := by rw [← k]; ring
      linarith [this]
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, i, j, hgt, hi, hj⟩)
  have h1 : S1.card ≤ 1 := by
    rw [card_le_one]
    intro x hx x' hx'
    obtain ⟨-, i, j, hlt, hi, hj⟩ := mem_filter.mp hx
    obtain ⟨-, i', j', hlt', hi', hj'⟩ := mem_filter.mp hx'
    have := lower_exp_unique hlt hlt' (cancel hi hj hi' hj')
    have hii : i = i' := by omega
    subst hii
    exact_mod_cast hi.trans hi'.symm
  have h2 : S2.card ≤ 1 := by
    rw [card_le_one]
    intro x hx x' hx'
    obtain ⟨-, i, j, hlt, hi, hj⟩ := mem_filter.mp hx
    obtain ⟨-, i', j', hlt', hi', hj'⟩ := mem_filter.mp hx'
    have := (upper_exp_unique hlt hlt' (cancel hi hj hi' hj')).1
    have hii : i = i' := by omega
    subst hii
    exact_mod_cast hi.trans hi'.symm
  calc S.card ≤ (S1 ∪ S2).card := card_le_card hsub
    _ ≤ S1.card + S2.card := card_union_le _ _
    _ ≤ 2 := by omega

/-- **Groups.** For any family of chain-like groups (no disjointness needed) whose centers differ from `v`,
the sources whose pair `(x, 3v-2x)` stays inside one group number at most `2 · #groups`. -/
theorem same_group_le {ι : Type*} (I : Finset ι) (G : ι → Finset ℤ) (c e : ι → ℚ)
    (hG : ∀ i ∈ I, ChainLike (G i) (c i) (e i)) (v : ℤ) (hv : ∀ i ∈ I, (v : ℚ) ≠ c i) (X : Finset ℤ) :
    (X.filter (fun x => ∃ i ∈ I, x ∈ G i ∧ 3 * v - 2 * x ∈ G i)).card ≤ 2 * I.card := by
  classical
  calc (X.filter (fun x => ∃ i ∈ I, x ∈ G i ∧ 3 * v - 2 * x ∈ G i)).card
      ≤ (I.biUnion (fun i => (G i).filter (fun x => 3 * v - 2 * x ∈ G i))).card := by
        apply card_le_card
        intro x hx
        obtain ⟨-, i, hi, hxG, hyG⟩ := mem_filter.mp hx
        exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hxG, hyG⟩⟩
    _ ≤ ∑ i ∈ I, ((G i).filter (fun x => 3 * v - 2 * x ∈ G i)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ I, 2 := sum_le_sum (fun i hi => chain_subset_le_two (hG i hi) v (hv i hi))
    _ = 2 * I.card := by rw [sum_const, smul_eq_mul, mul_comm]


lemma tgt_mod {x v ρ : ℤ} {J : ℕ} (h : x ≡ ρ [ZMOD 2 ^ J]) :
    3 * v - 2 * x ≡ 3 * v - 2 * ρ [ZMOD 2 ^ (J + 1)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by rw [pow_succ]; linear_combination (-2 : ℤ) * hk⟩

/-- Up-cap (sources left of `v`, residue `ρ` mod `2^J`, threshold `t`): sources within `t` inject into targets
within `2t` of the forced residue mod `2^(J+1)`, the others into targets beyond `2t`. -/
theorem up_cap (X A : Finset ℤ) (v ρ t : ℤ) (J : ℕ) (hX : ∀ x ∈ X, 3 * v - 2 * x ∈ A) :
    (X.filter (fun x => x < v ∧ x ≡ ρ [ZMOD 2 ^ J])).card ≤
      min (X.filter (fun x => (x < v ∧ x ≡ ρ [ZMOD 2 ^ J]) ∧ v - x ≤ t)).card
          (A.filter (fun z => v < z ∧ z - v ≤ 2 * t ∧ z ≡ 3 * v - 2 * ρ [ZMOD 2 ^ (J + 1)])).card +
      min (X.filter (fun x => (x < v ∧ x ≡ ρ [ZMOD 2 ^ J]) ∧ ¬ v - x ≤ t)).card
          (A.filter (fun z => v < z ∧ 2 * t < z - v ∧ z ≡ 3 * v - 2 * ρ [ZMOD 2 ^ (J + 1)])).card := by
  rw [← card_filter_add_card_filter_not (s := X.filter (fun x => x < v ∧ x ≡ ρ [ZMOD 2 ^ J]))
    (p := fun x => v - x ≤ t), filter_filter, filter_filter]
  apply add_le_add <;> apply le_min le_rfl <;>
  · apply card_le_card_of_injOn (fun x => 3 * v - 2 * x)
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨hxX, ⟨hlt, hρ⟩, ht⟩ := hx
      exact ⟨hX x hxX, by omega, by omega, tgt_mod hρ⟩
    · intro x _ y _ h; simp only at h; omega

/-- Down-cap: sources right of `v`, targets left of `v` at twice the distance. -/
theorem down_cap (X A : Finset ℤ) (v ρ t : ℤ) (J : ℕ) (hX : ∀ x ∈ X, 3 * v - 2 * x ∈ A) :
    (X.filter (fun x => v < x ∧ x ≡ ρ [ZMOD 2 ^ J])).card ≤
      min (X.filter (fun x => (v < x ∧ x ≡ ρ [ZMOD 2 ^ J]) ∧ x - v ≤ t)).card
          (A.filter (fun z => z < v ∧ v - z ≤ 2 * t ∧ z ≡ 3 * v - 2 * ρ [ZMOD 2 ^ (J + 1)])).card +
      min (X.filter (fun x => (v < x ∧ x ≡ ρ [ZMOD 2 ^ J]) ∧ ¬ x - v ≤ t)).card
          (A.filter (fun z => z < v ∧ 2 * t < v - z ∧ z ≡ 3 * v - 2 * ρ [ZMOD 2 ^ (J + 1)])).card := by
  rw [← card_filter_add_card_filter_not (s := X.filter (fun x => v < x ∧ x ≡ ρ [ZMOD 2 ^ J]))
    (p := fun x => x - v ≤ t), filter_filter, filter_filter]
  apply add_le_add <;> apply le_min le_rfl <;>
  · apply card_le_card_of_injOn (fun x => 3 * v - 2 * x)
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨hxX, ⟨hlt, hρ⟩, ht⟩ := hx
      exact ⟨hX x hxX, by omega, by omega, tgt_mod hρ⟩
    · intro x _ y _ h; simp only at h; omega

/-- Residue fibres: a finite set of integers splits by `x mod 2^J`. -/
lemma card_residue_split (Y : Finset ℤ) (J : ℕ) :
    Y.card = ∑ ρ ∈ Finset.Ico (0 : ℤ) (2 ^ J), (Y.filter (fun x => x ≡ ρ [ZMOD 2 ^ J])).card := by
  have hpos : (0 : ℤ) < 2 ^ J := by positivity
  rw [card_eq_sum_card_fiberwise (f := fun x => x % 2 ^ J) (t := Finset.Ico (0 : ℤ) (2 ^ J))]
  · apply sum_congr rfl
    intro ρ hρ
    rw [Finset.mem_Ico] at hρ
    congr 1; ext x
    simp only [mem_filter, Int.ModEq, Int.emod_eq_of_lt hρ.1 hρ.2]
  · intro x _
    simp only [coe_Ico, Set.mem_Ico]
    exact ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩


/-- The up-cap bound (right-hand side of `up_cap`). -/
def upB (X A : Finset ℤ) (v ρ t : ℤ) (J : ℕ) : ℕ :=
  min (X.filter (fun x => (x < v ∧ x ≡ ρ [ZMOD 2 ^ J]) ∧ v - x ≤ t)).card
      (A.filter (fun z => v < z ∧ z - v ≤ 2 * t ∧ z ≡ 3 * v - 2 * ρ [ZMOD 2 ^ (J + 1)])).card +
  min (X.filter (fun x => (x < v ∧ x ≡ ρ [ZMOD 2 ^ J]) ∧ ¬ v - x ≤ t)).card
      (A.filter (fun z => v < z ∧ 2 * t < z - v ∧ z ≡ 3 * v - 2 * ρ [ZMOD 2 ^ (J + 1)])).card

/-- The down-cap bound (right-hand side of `down_cap`). -/
def downB (X A : Finset ℤ) (v ρ t : ℤ) (J : ℕ) : ℕ :=
  min (X.filter (fun x => (v < x ∧ x ≡ ρ [ZMOD 2 ^ J]) ∧ x - v ≤ t)).card
      (A.filter (fun z => z < v ∧ v - z ≤ 2 * t ∧ z ≡ 3 * v - 2 * ρ [ZMOD 2 ^ (J + 1)])).card +
  min (X.filter (fun x => (v < x ∧ x ≡ ρ [ZMOD 2 ^ J]) ∧ ¬ x - v ≤ t)).card
      (A.filter (fun z => z < v ∧ 2 * t < v - z ∧ z ≡ 3 * v - 2 * ρ [ZMOD 2 ^ (J + 1)])).card

lemma upB_mono {X X' : Finset ℤ} (Y : Finset ℤ) (v ρ t : ℤ) (J : ℕ) (h : X' ⊆ X) :
    upB X' Y v ρ t J ≤ upB X Y v ρ t J := by
  unfold upB
  exact add_le_add (min_le_min_right _ (card_le_card (filter_subset_filter _ h)))
    (min_le_min_right _ (card_le_card (filter_subset_filter _ h)))

lemma downB_mono {X X' : Finset ℤ} (Y : Finset ℤ) (v ρ t : ℤ) (J : ℕ) (h : X' ⊆ X) :
    downB X' Y v ρ t J ≤ downB X Y v ρ t J := by
  unfold downB
  exact add_le_add (min_le_min_right _ (card_le_card (filter_subset_filter _ h)))
    (min_le_min_right _ (card_le_card (filter_subset_filter _ h)))

/-- **Structural cap.** For ANY source set `X` and target set `Y` (no knowledge of which pairs are solutions):
the sources `x ∈ X` with `3v - 2x ∈ Y`, `x ≠ v`, are bounded by residue/threshold caps computed from `X` and `Y`. -/
theorem struct_cap (X Y : Finset ℤ) (v : ℤ) (J : ℕ) (t t' : ℤ → ℤ) :
    (X.filter (fun x => x ≠ v ∧ 3 * v - 2 * x ∈ Y)).card ≤
      ∑ ρ ∈ Finset.Ico (0 : ℤ) (2 ^ J), (upB X Y v ρ (t ρ) J + downB X Y v ρ (t' ρ) J) := by
  set X' := X.filter (fun x => x ≠ v ∧ 3 * v - 2 * x ∈ Y)
  have hX' : ∀ x ∈ X', 3 * v - 2 * x ∈ Y := fun x hx => (mem_filter.mp hx).2.2
  have hsub : X' ⊆ X := filter_subset _ _
  have hR : X'.card = (X'.filter (fun x => x < v)).card + (X'.filter (fun x => v < x)).card := by
    rw [← card_filter_add_card_filter_not (s := X') (p := fun x => x < v)]
    congr 2; ext x
    simp only [X', mem_filter, not_lt]
    constructor
    · rintro ⟨⟨hx, hne, hy⟩, hle⟩; exact ⟨⟨hx, hne, hy⟩, lt_of_le_of_ne hle (Ne.symm hne)⟩
    · rintro ⟨h, hlt⟩; exact ⟨h, hlt.le⟩
  clear_value X'
  rw [hR, card_residue_split (X'.filter (fun x => x < v)) J,
    card_residue_split (X'.filter (fun x => v < x)) J, ← sum_add_distrib]
  apply sum_le_sum
  intro ρ _
  rw [filter_filter, filter_filter]
  exact add_le_add ((up_cap X' Y v ρ (t ρ) J hX').trans (upB_mono Y v ρ (t ρ) J hsub))
    ((down_cap X' Y v ρ (t' ρ) J hX').trans (downB_mono Y v ρ (t' ρ) J hsub))

/-- **Per-middle structural certificate (T9 in math form).** Solutions through `v` are at most
`2·#groups` (chain lemma, same-group pairs) + caps of the ungrouped sources against all of `A` + for each group,
caps of its sources against targets OUTSIDE the group. Every term is computed from `A`, the groups and `v`
only; no solution is tested. -/
theorem per_middle_struct {ι : Type*} (A : Finset ℤ) (I : Finset ι) (G : ι → Finset ℤ) (c e : ι → ℚ)
    (hG : ∀ i ∈ I, ChainLike (G i) (c i) (e i)) (v : ℤ) (hv : ∀ i ∈ I, (v : ℚ) ≠ c i)
    (J : ℕ) (t t' : ℤ → ℤ) (u u' : ι → ℤ → ℤ) :
    (A.filter (fun x => x ≠ v ∧ 3 * v - 2 * x ∈ A)).card ≤ 2 * I.card +
      ∑ ρ ∈ Finset.Ico (0 : ℤ) (2 ^ J),
        (upB (A.filter (fun x => ∀ i ∈ I, x ∉ G i)) A v ρ (t ρ) J +
         downB (A.filter (fun x => ∀ i ∈ I, x ∉ G i)) A v ρ (t' ρ) J) +
      ∑ i ∈ I, ∑ ρ ∈ Finset.Ico (0 : ℤ) (2 ^ J),
        (upB (A ∩ G i) (A \ G i) v ρ (u i ρ) J + downB (A ∩ G i) (A \ G i) v ρ (u' i ρ) J) := by
  classical
  set P := A.filter (fun x => x ≠ v ∧ 3 * v - 2 * x ∈ A)
  set Sm := P.filter (fun x => ∃ i ∈ I, x ∈ G i ∧ 3 * v - 2 * x ∈ G i)
  set X0 := A.filter (fun x => ∀ i ∈ I, x ∉ G i)
  set P0 := X0.filter (fun x => x ≠ v ∧ 3 * v - 2 * x ∈ A)
  have hcover : P ⊆ Sm ∪ P0 ∪ I.biUnion (fun i => (A ∩ G i).filter (fun x => x ≠ v ∧ 3 * v - 2 * x ∈ A \ G i)) := by
    intro x hx
    have hx' := mem_filter.mp hx
    by_cases hs : ∃ i ∈ I, x ∈ G i ∧ 3 * v - 2 * x ∈ G i
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, hs⟩))
    · by_cases hg : ∃ i ∈ I, x ∈ G i
      · obtain ⟨i, hi, hxi⟩ := hg
        apply mem_union_right
        refine mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_inter.mpr ⟨hx'.1, hxi⟩, hx'.2.1, ?_⟩⟩
        exact mem_sdiff.mpr ⟨hx'.2.2, fun hz => hs ⟨i, hi, hxi, hz⟩⟩
      · push_neg at hg
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hx'.1, hg⟩, hx'.2⟩))
  have hSm : Sm.card ≤ 2 * I.card := same_group_le I G c e hG v hv P
  have hP0 : P0.card ≤ _ := struct_cap X0 A v J t t'
  have hPi : ∀ i ∈ I, ((A ∩ G i).filter (fun x => x ≠ v ∧ 3 * v - 2 * x ∈ A \ G i)).card ≤
      ∑ ρ ∈ Finset.Ico (0 : ℤ) (2 ^ J),
        (upB (A ∩ G i) (A \ G i) v ρ (u i ρ) J + downB (A ∩ G i) (A \ G i) v ρ (u' i ρ) J) :=
    fun i _ => struct_cap (A ∩ G i) (A \ G i) v J (u i) (u' i)
  calc P.card ≤ (Sm ∪ P0 ∪ I.biUnion _).card := card_le_card hcover
    _ ≤ (Sm ∪ P0).card + (I.biUnion _).card := card_union_le _ _
    _ ≤ Sm.card + P0.card + ∑ i ∈ I, _ := add_le_add (card_union_le _ _) card_biUnion_le
    _ ≤ _ := by
        have := sum_le_sum hPi
        omega

/-- **Step 1 of the tree assembly: arbitrary source set.** Same bound as `per_middle_struct`, with sources
restricted to any `X` (e.g. the other residue classes at a scaling-tree node) and targets in `A`. -/
theorem per_middle_struct_src {ι : Type*} (X A : Finset ℤ) (I : Finset ι) (G : ι → Finset ℤ) (c e : ι → ℚ)
    (hG : ∀ i ∈ I, ChainLike (G i) (c i) (e i)) (v : ℤ) (hv : ∀ i ∈ I, (v : ℚ) ≠ c i)
    (J : ℕ) (t t' : ℤ → ℤ) (u u' : ι → ℤ → ℤ) :
    (X.filter (fun x => x ≠ v ∧ 3 * v - 2 * x ∈ A)).card ≤ 2 * I.card +
      ∑ ρ ∈ Finset.Ico (0 : ℤ) (2 ^ J),
        (upB (X.filter (fun x => ∀ i ∈ I, x ∉ G i)) A v ρ (t ρ) J +
         downB (X.filter (fun x => ∀ i ∈ I, x ∉ G i)) A v ρ (t' ρ) J) +
      ∑ i ∈ I, ∑ ρ ∈ Finset.Ico (0 : ℤ) (2 ^ J),
        (upB (X ∩ G i) (A \ G i) v ρ (u i ρ) J + downB (X ∩ G i) (A \ G i) v ρ (u' i ρ) J) := by
  classical
  set P := X.filter (fun x => x ≠ v ∧ 3 * v - 2 * x ∈ A)
  set Sm := P.filter (fun x => ∃ i ∈ I, x ∈ G i ∧ 3 * v - 2 * x ∈ G i)
  set X0 := X.filter (fun x => ∀ i ∈ I, x ∉ G i)
  set P0 := X0.filter (fun x => x ≠ v ∧ 3 * v - 2 * x ∈ A)
  have hcover : P ⊆ Sm ∪ P0 ∪ I.biUnion (fun i => (X ∩ G i).filter (fun x => x ≠ v ∧ 3 * v - 2 * x ∈ A \ G i)) := by
    intro x hx
    have hx' := mem_filter.mp hx
    by_cases hs : ∃ i ∈ I, x ∈ G i ∧ 3 * v - 2 * x ∈ G i
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, hs⟩))
    · by_cases hg : ∃ i ∈ I, x ∈ G i
      · obtain ⟨i, hi, hxi⟩ := hg
        apply mem_union_right
        refine mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_inter.mpr ⟨hx'.1, hxi⟩, hx'.2.1, ?_⟩⟩
        exact mem_sdiff.mpr ⟨hx'.2.2, fun hz => hs ⟨i, hi, hxi, hz⟩⟩
      · push_neg at hg
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hx'.1, hg⟩, hx'.2⟩))
  have hSm : Sm.card ≤ 2 * I.card := same_group_le I G c e hG v hv P
  have hP0 : P0.card ≤ _ := struct_cap X0 A v J t t'
  have hPi : ∀ i ∈ I, ((X ∩ G i).filter (fun x => x ≠ v ∧ 3 * v - 2 * x ∈ A \ G i)).card ≤
      ∑ ρ ∈ Finset.Ico (0 : ℤ) (2 ^ J),
        (upB (X ∩ G i) (A \ G i) v ρ (u i ρ) J + downB (X ∩ G i) (A \ G i) v ρ (u' i ρ) J) :=
    fun i _ => struct_cap (X ∩ G i) (A \ G i) v J (u i) (u' i)
  calc P.card ≤ (Sm ∪ P0 ∪ I.biUnion _).card := card_le_card hcover
    _ ≤ (Sm ∪ P0).card + (I.biUnion _).card := card_union_le _ _
    _ ≤ Sm.card + P0.card + ∑ i ∈ I, _ := add_le_add (card_union_le _ _) card_biUnion_le
    _ ≤ _ := by
        have := sum_le_sum hPi
        omega

end Green24Cert

namespace Green24Tree
open Finset Green24Order Green24Var Green24Depth Green24Scale

lemma cell_card (A : Finset ℤ) (r k : Fin 3) :
    (cell A r k).card = ∑ v ∈ A, if v % 3 = ((k : ℕ) : ℤ) then
      (A.filter (fun x => x % 3 = ((r : ℕ) : ℤ) ∧ x ≠ v ∧ 3 * v - 2 * x ∈ A)).card else 0 := by
  unfold cell
  rw [card_filter, sum_product_right]
  apply sum_congr rfl
  intro v _
  by_cases hk : v % 3 = ((k : ℕ) : ℤ)
  · rw [if_pos hk, card_filter]
    apply sum_congr rfl
    intro x _
    have e : x + 3 * (v - x) = 3 * v - 2 * x := by ring
    simp only [e, hk, and_true, true_and]
  · rw [if_neg hk]
    apply sum_eq_zero
    intro x _
    simp [hk]

lemma inner_le (v : ℤ) (r : Fin 3) (cv : ℕ) :
    ∑ k ∈ (univ : Finset (Fin 3)).erase r, (if v % 3 = ((k : ℕ) : ℤ) then cv else 0) ≤
      (if v % 3 = ((r : ℕ) : ℤ) then 0 else cv) := by
  by_cases hr : v % 3 = ((r : ℕ) : ℤ)
  · rw [if_pos hr]
    apply le_of_eq
    apply sum_eq_zero
    intro k hk
    have hkr : k ≠ r := ne_of_mem_erase hk
    have : v % 3 ≠ ((k : ℕ) : ℤ) := by
      rw [hr]; intro h; exact hkr (Fin.ext (by exact_mod_cast h.symm))
    rw [if_neg this]
  · rw [if_neg hr]
    calc ∑ k ∈ (univ : Finset (Fin 3)).erase r, (if v % 3 = ((k : ℕ) : ℤ) then cv else 0)
        ≤ ∑ k : Fin 3, (if v % 3 = ((k : ℕ) : ℤ) then cv else 0) :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = ((univ : Finset (Fin 3)).filter (fun k : Fin 3 => v % 3 = ((k : ℕ) : ℤ))).card * cv := by
          rw [← sum_filter, sum_const, smul_eq_mul]
      _ ≤ 1 * cv := by
          apply Nat.mul_le_mul_right
          rw [card_le_one]
          intro a ha b hb
          simp only [mem_filter] at ha hb
          have hab : ((a : ℕ) : ℤ) = ((b : ℕ) : ℤ) := ha.2.symm.trans hb.2
          exact Fin.ext (by exact_mod_cast hab)
      _ = cv := one_mul _

/-- **Step 2 (one tree level).** `N(A) ≤ Σ_r N(B_r) + Σ_v Σ_{r ≠ class v} #{x ∈ A_r : x ≠ v, 3v - 2x ∈ A}`:
the checked scaling recursion with its cross cells rewritten as per-middle cross-class counts. -/
theorem tree_step (A : Finset ℤ) :
    Ncount A ≤ ∑ r : Fin 3, Ncount (Bs A r) + ∑ v ∈ A, ∑ r : Fin 3, (if v % 3 = ((r : ℕ) : ℤ) then 0 else
      (A.filter (fun x => x % 3 = ((r : ℕ) : ℤ) ∧ x ≠ v ∧ 3 * v - 2 * x ∈ A)).card) := by
  rw [recursion A]
  refine Nat.add_le_add_left ?_ _
  simp_rw [cell_card]
  calc ∑ r : Fin 3, ∑ k ∈ (univ : Finset (Fin 3)).erase r, ∑ v ∈ A, _
      = ∑ r : Fin 3, ∑ v ∈ A, ∑ k ∈ (univ : Finset (Fin 3)).erase r, (if v % 3 = ((k : ℕ) : ℤ) then
          (A.filter (fun x => x % 3 = ((r : ℕ) : ℤ) ∧ x ≠ v ∧ 3 * v - 2 * x ∈ A)).card else 0) := by
        apply sum_congr rfl; intro r _; rw [sum_comm]
    _ ≤ ∑ r : Fin 3, ∑ v ∈ A, (if v % 3 = ((r : ℕ) : ℤ) then 0 else
          (A.filter (fun x => x % 3 = ((r : ℕ) : ℤ) ∧ x ≠ v ∧ 3 * v - 2 * x ∈ A)).card) :=
        sum_le_sum (fun r _ => sum_le_sum (fun v _ => inner_le v r _))
    _ = _ := sum_comm

/-- The cross-class structural certificate at one node, for middle `v` and endpoint class `r`. -/
noncomputable def crossCert (A : Finset ℤ) (r : Fin 3) (I : Finset ℕ) (G : ℕ → Finset ℤ) (v : ℤ) (J : ℕ)
    (t t' : ℤ → ℤ) (u u' : ℕ → ℤ → ℤ) : ℕ :=
  2 * I.card +
    ∑ ρ ∈ Finset.Ico (0 : ℤ) (2 ^ J),
      (Green24Cert.upB ((A.filter (fun x => x % 3 = ((r : ℕ) : ℤ))).filter (fun x => ∀ i ∈ I, x ∉ G i)) A v ρ (t ρ) J +
       Green24Cert.downB ((A.filter (fun x => x % 3 = ((r : ℕ) : ℤ))).filter (fun x => ∀ i ∈ I, x ∉ G i)) A v ρ (t' ρ) J) +
    ∑ i ∈ I, ∑ ρ ∈ Finset.Ico (0 : ℤ) (2 ^ J),
      (Green24Cert.upB (A.filter (fun x => x % 3 = ((r : ℕ) : ℤ)) ∩ G i) (A \ G i) v ρ (u i ρ) J +
       Green24Cert.downB (A.filter (fun x => x % 3 = ((r : ℕ) : ℤ)) ∩ G i) (A \ G i) v ρ (u' i ρ) J)

/-- **One tree level, structural form (the math of `T9`'s node step).** `N(A) ≤ Σ_r N(B_r) +` the cross-class
structural certificates, for any per-(middle, class) choice of chain-like groups with centers `≠ v`. -/
theorem tree_step_struct (A : Finset ℤ) (I : ℤ → Fin 3 → Finset ℕ) (G : ℕ → Finset ℤ) (c e : ℕ → ℚ)
    (hG : ∀ v r, ∀ i ∈ I v r, Green24Cert.ChainLike (G i) (c i) (e i))
    (hv : ∀ v r, ∀ i ∈ I v r, (v : ℚ) ≠ c i) (J : ℕ) (t t' : ℤ → Fin 3 → ℤ → ℤ) (u u' : ℤ → Fin 3 → ℕ → ℤ → ℤ) :
    Ncount A ≤ ∑ r : Fin 3, Ncount (Bs A r) + ∑ v ∈ A, ∑ r : Fin 3, (if v % 3 = ((r : ℕ) : ℤ) then 0 else
      crossCert A r (I v r) G v J (t v r) (t' v r) (u v r) (u' v r)) := by
  refine (tree_step A).trans (Nat.add_le_add_left (sum_le_sum (fun v _ => sum_le_sum (fun r _ => ?_))) _)
  split_ifs
  · exact le_rfl
  · have h := Green24Cert.per_middle_struct_src (A.filter (fun x => x % 3 = ((r : ℕ) : ℤ))) A (I v r) G c e
      (hG v r) v (hv v r) J (t v r) (t' v r) (u v r) (u' v r)
    rw [filter_filter] at h
    exact h

/-- Translation-invariant spread, the second induction coordinate. -/
def mu (A : Finset ℤ) : ℕ := ∑ x ∈ A, ∑ y ∈ A, (x - y).natAbs

lemma Ncount_small (A : Finset ℤ) (h : A.card ≤ 1) : Ncount A = 0 := by
  unfold Ncount
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p hp ⟨hne, _⟩
  rw [mem_product] at hp
  exact hne (card_le_one.mp h p.1 hp.1 p.2 hp.2)

lemma mu_pos (A : Finset ℤ) (h : 2 ≤ A.card) : 0 < mu A := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h
  have h1 : 0 < (x - y).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hxy)
  unfold mu
  calc 0 < (x - y).natAbs := h1
    _ ≤ ∑ y' ∈ A, (x - y').natAbs := single_le_sum (f := fun y' => (x - y').natAbs) (fun _ _ => Nat.zero_le _) hy
    _ ≤ ∑ x' ∈ A, ∑ y' ∈ A, (x' - y').natAbs :=
        single_le_sum (f := fun x' => ∑ y' ∈ A, (x' - y').natAbs) (fun _ _ => Nat.zero_le _) hx

lemma mu_Bs_single (A : Finset ℤ) (r : Fin 3) (hsl : sl A r = A) : 3 * mu (Bs A r) = mu A := by
  have hcls : ∀ x ∈ A, x % 3 = ((r : ℕ) : ℤ) := by
    intro x hx; rw [← hsl] at hx; unfold sl at hx; exact (mem_filter.mp hx).2
  have hinj : Set.InjOn (fun x : ℤ => (x - ((r : ℕ) : ℤ)) / 3) A := by
    intro x hx y hy h
    have := hcls x hx; have := hcls y hy
    simp only at h; omega
  unfold mu Bs
  rw [hsl, sum_image hinj, mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_image hinj, mul_sum]
  apply sum_congr rfl
  intro y hy
  have hx3 := hcls x hx; have hy3 := hcls y hy
  have e : x - y = 3 * ((x - ((r : ℕ) : ℤ)) / 3 - (y - ((r : ℕ) : ℤ)) / 3) := by omega
  rw [e, Int.natAbs_mul]; rfl

/-- **Step 3: tree induction.** If `X` bounds the cross term at every node (as `tree_step_struct` provides) and
`g ≥ 0` is a supersolution of the node inequality, then `N ≤ g` everywhere. -/
theorem N_le_supersolution (X g : Finset ℤ → ℝ) (hpos : ∀ A, 0 ≤ g A)
    (hstep : ∀ A, (Ncount A : ℝ) ≤ ∑ r : Fin 3, (Ncount (Bs A r) : ℝ) + X A)
    (hsup : ∀ A, ∑ r : Fin 3, g (Bs A r) + X A ≤ g A) : ∀ A, (Ncount A : ℝ) ≤ g A := by
  suffices H : ∀ n m : ℕ, ∀ A : Finset ℤ, A.card = n → mu A = m → (Ncount A : ℝ) ≤ g A from
    fun A => H _ _ A rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      intro A hn hm
      by_cases h1 : A.card ≤ 1
      · rw [Ncount_small A h1]; simpa using hpos A
      · have key : ∀ r : Fin 3, (Ncount (Bs A r) : ℝ) ≤ g (Bs A r) := by
          intro r
          have hle : (sl A r).card ≤ A.card := card_le_card (filter_subset _ _)
          by_cases hc : (Bs A r).card < A.card
          · exact ihn _ (hn ▸ hc) _ (Bs A r) rfl rfl
          · have hB := card_Bs A r
            have heq : (sl A r).card = A.card := by omega
            have hsl : sl A r = A := eq_of_subset_of_card_le (filter_subset _ _) heq.symm.le
            have h3 := mu_Bs_single A r hsl
            have hp := mu_pos A (by omega)
            exact ihm _ (by omega) (Bs A r) (by rw [card_Bs, heq, hn]) rfl
        calc (Ncount A : ℝ) ≤ ∑ r : Fin 3, (Ncount (Bs A r) : ℝ) + X A := hstep A
          _ ≤ ∑ r : Fin 3, g (Bs A r) + X A := by gcongr with r; exact key r
          _ ≤ g A := hsup A

end Green24Tree


namespace Green24Gamma
open Finset Filter

/-- The pinned count equals our `Ncount` (same predicate, pattern-matching lambda vs projections). -/
lemma pinned_eq (A : Finset ℤ) :
    ((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card = Green24Order.Ncount A := by
  unfold Green24Order.Ncount
  congr 1

/-- **`max013AffineTranslates n ≤ n²/2`** (natural division), from the checked rank cap. -/
theorem max013_le (n : ℕ) : Green24.max013AffineTranslates n ≤ n ^ 2 / 2 := by
  unfold Green24.max013AffineTranslates
  apply csSup_le
  · exact ⟨_, ⟨(Finset.range n).image Int.ofNat, by
      rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range], rfl⟩⟩
  · rintro k ⟨A, hA, rfl⟩
    rw [pinned_eq]
    have := (Green24Order.rank_cap A).2
    rw [hA] at this
    omega

/-- **`γ ≤ 1/2`** for the pinned `Green24.variants.gamma` (the known weaker cap, not the open `H1`). -/
theorem gamma_le_half : Green24.variants.gamma ≤ 1 / 2 := by
  unfold Green24.variants.gamma
  apply limsup_le_of_le
  · exact isCoboundedUnder_le_of_le atTop (x := 0) (fun n => by positivity)
  · refine Eventually.of_forall fun n => ?_
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; norm_num
    · have h := max013_le n
      have h2 : 2 * Green24.max013AffineTranslates n ≤ n ^ 2 := by omega
      have h2R : 2 * (Green24.max013AffineTranslates n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h2
      have hnR : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      rw [div_le_iff₀ hnR]
      linarith

end Green24Gamma


namespace Green24Bridge
open Finset Filter

/-- A uniform finite bound transports to `max013AffineTranslates`. -/
lemma max013_le_of_uniform (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ A : Finset ℤ, (Green24Order.Ncount A : ℝ) ≤ (A.card : ℝ) ^ 2 / 3 + C * A.card) (n : ℕ) :
    (Green24.max013AffineTranslates n : ℝ) ≤ (n : ℝ) ^ 2 / 3 + C * n := by
  have hle : Green24.max013AffineTranslates n ≤ ⌊(n : ℝ) ^ 2 / 3 + C * n⌋₊ := by
    unfold Green24.max013AffineTranslates
    apply csSup_le
    · exact ⟨_, ⟨(Finset.range n).image Int.ofNat, by
        rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range], rfl⟩⟩
    · rintro k ⟨A, hA, rfl⟩
      rw [Green24Gamma.pinned_eq]
      apply Nat.le_floor
      have := h A
      rw [hA] at this
      exact this
  calc (Green24.max013AffineTranslates n : ℝ) ≤ (⌊(n : ℝ) ^ 2 / 3 + C * n⌋₊ : ℝ) := by exact_mod_cast hle
    _ ≤ _ := Nat.floor_le (by positivity)

/-- **Bridge.** If `N(A) ≤ |A|²/3 + C|A|` for every finite `A ⊆ ℤ`, then the pinned
`Green24.variants.gamma ≤ 1/3` (i.e. the open step `Green24.variants.conjecture.R1.H1`). -/
theorem gamma_le_third_of_uniform (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ A : Finset ℤ, (Green24Order.Ncount A : ℝ) ≤ (A.card : ℝ) ^ 2 / 3 + C * A.card) :
    Green24.variants.gamma ≤ 1 / 3 := by
  unfold Green24.variants.gamma
  have hcob : IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ => (Green24.max013AffineTranslates n : ℝ) / ((n : ℝ) ^ 2)) :=
    isCoboundedUnder_le_of_le atTop (x := 0) (fun n => by positivity)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  apply limsup_le_of_le hcob
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  filter_upwards [eventually_ge_atTop (M + 1)] with n hn
  have hnR : (M : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have h1 := max013_le_of_uniform C hC h n
  have hCn : C ≤ ε * n := by
    have := (div_lt_iff₀ hε).mp hM
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Green24Bridge


namespace Green24TreeBridge
open Finset Green24Order Green24Scale Green24Tree

/-- **Pinned reduction of H1 to a tree supersolution of the structural certificate.** Fix a 2-adic depth `J`.
Suppose `g ≥ 0` satisfies `g A ≤ |A|²/3 + C|A|` and, for every `A`, some choice of chain-like groups (centers
`≠ v`) and thresholds makes `Σ_r g(B_r) + Σ_v Σ_{r ≠ v mod 3} crossCert ≤ g A`. Then the pinned
`Green24.variants.gamma ≤ 1/3`. -/
theorem gamma_le_third_of_tree_supersolution (C : ℝ) (hC : 0 ≤ C) (J : ℕ) (g : Finset ℤ → ℝ)
    (hpos : ∀ A, 0 ≤ g A) (hbound : ∀ A : Finset ℤ, g A ≤ (A.card : ℝ) ^ 2 / 3 + C * A.card)
    (hsup : ∀ A : Finset ℤ, ∃ (I : ℤ → Fin 3 → Finset ℕ) (G : ℕ → Finset ℤ) (c e : ℕ → ℚ)
      (t t' : ℤ → Fin 3 → ℤ → ℤ) (u u' : ℤ → Fin 3 → ℕ → ℤ → ℤ),
      (∀ v r, ∀ i ∈ I v r, Green24Cert.ChainLike (G i) (c i) (e i)) ∧ (∀ v r, ∀ i ∈ I v r, (v : ℚ) ≠ c i) ∧
      ∑ r : Fin 3, g (Bs A r) + ((∑ v ∈ A, ∑ r : Fin 3, (if v % 3 = ((r : ℕ) : ℤ) then 0 else
        crossCert A r (I v r) G v J (t v r) (t' v r) (u v r) (u' v r)) : ℕ) : ℝ) ≤ g A) :
    Green24.variants.gamma ≤ 1 / 3 := by
  classical
  let X : Finset ℤ → ℝ := fun A => g A - ∑ r : Fin 3, g (Bs A r)
  have hstep : ∀ A, (Ncount A : ℝ) ≤ ∑ r : Fin 3, (Ncount (Bs A r) : ℝ) + X A := by
    intro A
    obtain ⟨I, G, c, e, t, t', u, u', hG, hv, hs⟩ := hsup A
    have h := tree_step_struct A I G c e hG hv J t t' u u'
    have h' : (Ncount A : ℝ) ≤ ∑ r : Fin 3, (Ncount (Bs A r) : ℝ) +
        ((∑ v ∈ A, ∑ r : Fin 3, (if v % 3 = ((r : ℕ) : ℤ) then 0 else
          crossCert A r (I v r) G v J (t v r) (t' v r) (u v r) (u' v r)) : ℕ) : ℝ) := by
      exact_mod_cast h
    simp only [X]; linarith
  have hsup' : ∀ A, ∑ r : Fin 3, g (Bs A r) + X A ≤ g A := by intro A; simp only [X]; linarith
  have hN := N_le_supersolution X g hpos hstep hsup'
  exact Green24Bridge.gamma_le_third_of_uniform C hC (fun A => (hN A).trans (hbound A))

end Green24TreeBridge

/-! ## Auxiliary NODE inequality and its checked counterexample (auxiliary route only) -/
namespace Green24Node
open Finset Green24Order Green24Var Green24Depth Green24Scale Green24Tree

/-- Solutions through the middle `v`. -/
def S (A : Finset ℤ) (v : ℤ) : ℕ := (A.filter (fun x => x ≠ v ∧ 3 * v - 2 * x ∈ A)).card

/-- The slack term: the largest number of solutions through a single middle. -/
def M (A : Finset ℤ) : ℕ := A.sup (S A)

/-- The exact cross-class term of the checked scaling recursion. -/
def X (A : Finset ℤ) : ℕ := ∑ r : Fin 3, ∑ k ∈ (univ : Finset (Fin 3)).erase r, (cell A r k).card

/-- **The per-node inequality (auxiliary; REFUTED below).** `3·X(A) + Σ_r M(B_r) ≤ (|A|² - Σ_r |B_r|²) + M(A)`;
equivalently `Σ_{r≠k} (3 N_{r,k} - a_r a_k) ≤ M(A) - Σ_r M(B_r)`. -/
def NodeIneq (A : Finset ℤ) : Prop :=
  3 * (X A : ℝ) + ∑ r : Fin 3, (M (Bs A r) : ℝ) ≤
    ((A.card : ℝ) ^ 2 - ∑ r : Fin 3, ((Bs A r).card : ℝ) ^ 2) + M A

/-- The `R = 48` member of the counterexample family `{0} ∪ I ∪ (-2 I) ∪ (4 I)`, `I = {x ≡ 1 mod 3, |x| ≤ 12}`. -/
def A48 : Finset ℤ := {-44, -32, -20, -14, -11, -8, -5, -2, 0, 1, 4, 7, 10, 16, 22, 28, 40}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem A48_X : X A48 = 12 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem A48_M : M A48 = 12 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem A48_B : (Bs A48 0).card = 1 ∧ (Bs A48 1).card = 16 ∧ (Bs A48 2).card = 0 ∧
    M (Bs A48 0) = 0 ∧ M (Bs A48 1) = 10 ∧ M (Bs A48 2) = 0 ∧ A48.card = 17 := by decide

/-- **NODE is false** (the `R = 48` member of the family): `3·12 + (0 + 10 + 0) = 46 > (17² - (1 + 256 + 0)) + 12 = 44`. -/
theorem not_node_A48 : ¬ NodeIneq A48 := by
  unfold NodeIneq
  obtain ⟨h0, h1, h2, m0, m1, m2, hc⟩ := A48_B
  rw [Fin.sum_univ_three, Fin.sum_univ_three, A48_X, A48_M, h0, h1, h2, m0, m1, m2, hc]
  norm_num

/-- Hence the per-node inequality NODE does not hold for all finite sets; the potential `(n² - n + M)/3` is not a
supersolution of the recursion, and `gamma_le_third_of_node` has a false hypothesis. -/
theorem node_not_universal : ¬ ∀ A : Finset ℤ, NodeIneq A := fun h => not_node_A48 (h A48)

end Green24Node

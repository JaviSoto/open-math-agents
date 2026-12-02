import OMAStatements.S_mo_48357
import Mathlib

/-!
With `n = N²`, `M = xN` and `a = ⌊N/x⌋ = ⌊n/M⌋`, the right side is
`∑_{k=a+1}^{N} ⌊n/k⌋ + N - (n - M a)`, since `xN·{N/x} = M(n/M - a) = n - M a`.
Count the lattice points `{(k, j) : N ≤ k ≤ M, 1 ≤ j ≤ N, k j ≤ n}` in two ways. By rows (fixed
`k ≥ N`, so `n/k ≤ N`) there are `∑_{k=N}^{M} ⌊n/k⌋`. By columns: for `j ≤ a` every
`k ∈ [N, M]` works (`k j ≤ M a ≤ n`), giving `a(M - N + 1)`; for `a < j ≤ N` the condition is
`k ≤ ⌊n/j⌋`, and `N ≤ ⌊n/j⌋ < M`, giving `∑_{j=a+1}^{N} (⌊n/j⌋ - N + 1)`. Comparing the two
counts gives the identity.
-/

namespace OMA.S_mo_48357.Aux

open Finset

theorem count_k (j n N M : ℕ) (hj : 0 < j) :
    ((Icc N M).filter (fun k => k * j ≤ n)).card = min M (n / j) + 1 - N := by
  have : (Icc N M).filter (fun k => k * j ≤ n) = Icc N (min M (n / j)) := by
    ext k
    simp only [mem_filter, mem_Icc, le_min_iff, Nat.le_div_iff_mul_le hj]
    tauto
  rw [this, Nat.card_Icc]

theorem count_j (k n B : ℕ) (hk : 0 < k) :
    ((Icc 1 B).filter (fun j => k * j ≤ n)).card = min B (n / k) := by
  have : (Icc 1 B).filter (fun j => k * j ≤ n) = Icc 1 (min B (n / k)) := by
    ext j
    simp only [mem_filter, mem_Icc, le_min_iff, Nat.le_div_iff_mul_le hk, mul_comm k j]
    tauto
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

theorem nat_id (N M : ℕ) (hN : 0 < N) (hNM : N ≤ M) :
    (∑ k ∈ Icc N M, N ^ 2 / k) + N ^ 2 =
      (∑ k ∈ Icc (N ^ 2 / M + 1) N, N ^ 2 / k) + N + M * (N ^ 2 / M) := by
  set n := N ^ 2 with hn
  set a := n / M with ha
  have hM : 0 < M := lt_of_lt_of_le hN hNM
  have hnN : n / N = N := by rw [hn, pow_two, Nat.mul_div_cancel _ hN]
  have haN : a ≤ N := by
    rw [ha]
    calc n / M ≤ n / N := Nat.div_le_div_left hNM hN
      _ = N := hnN
  -- double counting of `{(k, j) : N ≤ k ≤ M, 1 ≤ j ≤ N, k * j ≤ n}`
  have hrow : ∀ k ∈ Icc N M, (∑ j ∈ Icc 1 N, if k * j ≤ n then 1 else 0) = n / k := by
    intro k hk
    rw [mem_Icc] at hk
    have hk0 : 0 < k := lt_of_lt_of_le hN hk.1
    rw [sum_boole, Nat.cast_id, count_j k n N hk0]
    have : n / k ≤ N := by
      calc n / k ≤ n / N := Nat.div_le_div_left hk.1 hN
        _ = N := hnN
    omega
  have hcol : ∀ j ∈ Icc 1 N,
      (∑ k ∈ Icc N M, if k * j ≤ n then 1 else 0) = min M (n / j) + 1 - N := by
    intro j hj
    rw [mem_Icc] at hj
    rw [sum_boole, Nat.cast_id, count_k j n N M (by omega)]
  have hD : (∑ k ∈ Icc N M, n / k) =
      ∑ j ∈ Icc 1 N, (min M (n / j) + 1 - N) := by
    rw [← sum_congr rfl hrow, sum_comm, sum_congr rfl hcol]
  have hsplit : Icc 1 N = Ioc 0 N := by ext j; simp only [mem_Icc, mem_Ioc]; omega
  have hsplit2 : Icc (a + 1) N = Ioc a N := by ext j; simp only [mem_Icc, mem_Ioc]; omega
  rw [hD, hsplit, ← sum_Ioc_consecutive _ (Nat.zero_le a) haN, hsplit2]
  have hlow : ∀ j ∈ Ioc 0 a, min M (n / j) + 1 - N = M + 1 - N := by
    intro j hj
    rw [mem_Ioc] at hj
    have : M ≤ n / j := by
      rw [Nat.le_div_iff_mul_le hj.1]
      have := (Nat.le_div_iff_mul_le hM).1 hj.2
      linarith [mul_comm j M]
    rw [min_eq_left this]
  have hhigh : ∀ j ∈ Ioc a N, min M (n / j) + 1 - N + N = n / j + 1 := by
    intro j hj
    rw [mem_Ioc] at hj
    have h1 : n / j ≤ M := by
      have hlt : n < (a + 1) * M := by
        rw [ha]
        have := Nat.lt_div_mul_add (a := n) hM
        linarith [this]
      have : n / j < M := by
        rw [Nat.div_lt_iff_lt_mul (Nat.lt_of_le_of_lt (Nat.zero_le _) hj.1)]
        calc n < (a + 1) * M := hlt
          _ ≤ j * M := Nat.mul_le_mul_right _ (by omega)
          _ = M * j := mul_comm _ _
      omega
    have h2 : N ≤ n / j := by
      calc N = n / N := hnN.symm
        _ ≤ n / j := Nat.div_le_div_left hj.2 (Nat.lt_of_le_of_lt (Nat.zero_le _) hj.1)
    rw [min_eq_right h1]
    omega
  rw [sum_congr rfl hlow, sum_const, Nat.card_Ioc, smul_eq_mul]
  have hH : (∑ j ∈ Ioc a N, (min M (n / j) + 1 - N)) + (N - a) * N =
      (∑ j ∈ Ioc a N, n / j) + (N - a) := by
    have := sum_congr rfl hhigh
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, Nat.card_Ioc,
      smul_eq_mul, smul_eq_mul] at this
    linarith [this]
  have hN2 : n = N * N := by rw [hn, pow_two]
  zify [haN, hNM, show N ≤ M + 1 by omega] at hH ⊢
  push_cast [hN2] at hH ⊢
  linear_combination hH

end OMA.S_mo_48357.Aux

open OMA.S_mo_48357.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_48357.main := by
  intro N hN x hx M hxM
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNM : N ≤ M := by
    have : (N : ℝ) ≤ M := by rw [← hxM]; nlinarith
    exact_mod_cast this
  have hM : 0 < M := lt_of_lt_of_le hN hNM
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hx0 : x ≠ 0 := by linarith
  have hdiv : (N : ℝ) / x = ((N ^ 2 : ℕ) : ℝ) / (M : ℝ) := by
    rw [← hxM]; push_cast; field_simp
  have hfl : ⌊(N : ℝ) / x⌋₊ = N ^ 2 / M := by
    rw [hdiv, Nat.floor_div_eq_div]
  set a := N ^ 2 / M with ha
  have hfr : Int.fract ((N : ℝ) / x) = (N : ℝ) / x - a := by
    rw [Int.fract_eq_iff]
    refine ⟨?_, ?_, a, by push_cast; ring⟩
    · rw [hdiv, sub_nonneg]; exact Nat.cast_div_le
    · rw [hdiv, sub_lt_iff_lt_add, div_lt_iff₀ hMr]
      have : N ^ 2 < (a + 1) * M := by
        have := Nat.lt_div_mul_add (a := N ^ 2) hM
        rw [ha]; linarith [this]
      have : ((N ^ 2 : ℕ) : ℝ) < ((a : ℝ) + 1) * M := by exact_mod_cast this
      linarith
  rw [hfl, hfr]
  have key := nat_id N M hN hNM
  have keyr : ((∑ k ∈ Finset.Icc N M, N ^ 2 / k : ℕ) : ℝ) + ((N ^ 2 : ℕ) : ℝ) =
      ((∑ k ∈ Finset.Icc (a + 1) N, N ^ 2 / k : ℕ) : ℝ) + N + (M : ℝ) * a := by
    exact_mod_cast key
  push_cast at keyr ⊢
  have e : x * N * ((N : ℝ) / x - a) = (N : ℝ) ^ 2 - M * a := by
    rw [← hxM]; field_simp
  rw [e]
  linarith

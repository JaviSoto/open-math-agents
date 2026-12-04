import OMAStatements.S_mo_297061
import Mathlib

open OMA.S_mo_297061

/-!
(1) Computable f gives a computable graph test by composition; conversely f a is the least n with f a == n, found by `Nat.rfind`. (2) bitIndices y = [x] iff y = 2^x (sum of 2^i over bit indices). (3) With x = 2^n, (2^x).size = 2^n + 1 while c·(size x)^k = c(n+1)^k ≤ c·2^k·n^k, which is eventually below 2^n since n^k/2^n → 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_297061.main := by
  refine ⟨fun f => ⟨fun hf => ?_, fun hg => ?_⟩, fun x y => ?_, fun c k => ?_⟩
  · exact (Primrec.beq.to_comp).comp (hf.comp Computable.fst) Computable.snd
  · have hp : Partrec₂ (fun (a : ℕ) (n : ℕ) => (Part.some (f a == n) : Part Bool)) :=
      (hg.comp (Computable.pair Computable.fst Computable.snd)).partrec
    refine Partrec.of_eq_tot (Partrec.rfind hp) (fun a => ?_)
    refine Nat.mem_rfind.mpr ⟨by simp, fun {m} hm => ?_⟩
    have hne : f a ≠ m := (Nat.ne_of_lt hm).symm
    simp [hne]
  · simp only [oneBitGraph, beq_iff_eq]
    constructor
    · intro h
      have := Nat.sum_map_two_pow_bitIndices y
      rw [h] at this
      simpa using this
    · rintro rfl
      exact Nat.bitIndices_two_pow x
  · -- exponential beats polynomial
    have hlim := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
    have hpos : (0 : ℝ) < 1 / ((c : ℝ) * 2 ^ k + 1) := by positivity
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists_forall_of_atTop
    set n := N + 1 with hn
    have h1 := hN n (by omega)
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hnpos : (0 : ℝ) < n := by positivity
    refine ⟨2 ^ n, ?_⟩
    rw [Nat.size_pow, Nat.size_pow]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [div_lt_div_iff₀ h2n (by positivity), one_mul] at h1
    have hle : ((n : ℝ) + 1) ^ k ≤ 2 ^ k * (n : ℝ) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) k
    have hc : (0 : ℝ) ≤ c := by positivity
    have hA : (c : ℝ) * ((n : ℝ) + 1) ^ k ≤ (c : ℝ) * (2 ^ k * (n : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left hle hc
    have hB : (c : ℝ) * (2 ^ k * (n : ℝ) ^ k) + (n : ℝ) ^ k < 2 ^ n := by
      have : (n : ℝ) ^ k * ((c : ℝ) * 2 ^ k + 1) = (c : ℝ) * (2 ^ k * (n : ℝ) ^ k) + (n : ℝ) ^ k := by
        ring
      linarith
    have hC : (0 : ℝ) ≤ (n : ℝ) ^ k := pow_nonneg hnpos.le k
    have key : (c : ℝ) * ((n : ℝ) + 1) ^ k < 2 ^ n + 1 := by linarith
    exact_mod_cast key

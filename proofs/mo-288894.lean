import OMAStatements.S_mo_288894
import Mathlib

open OMA.S_mo_288894

/-!
At most 2^d naturals have at most d binary digits, so k distinct primes cost at least (k - 2^d)(d + 1) output bits. The constraints force bits ≤ C·D·B·k while the unbounded rate forces k > 2^(2CDB+2); taking d = 2CDB + 1 gives a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_288894.main := by
  -- few naturals have few binary digits
  have count : ∀ (S : Finset ℕ) (d : ℕ), (S.filter (fun a => digits a ≤ d)).card ≤ 2 ^ d := by
    intro S d
    calc (S.filter (fun a => digits a ≤ d)).card ≤ (Finset.range (2 ^ d)).card := by
          apply Finset.card_le_card
          intro a ha
          rw [Finset.mem_filter] at ha
          have hd : Nat.log 2 a + 1 ≤ d := ha.2
          rw [Finset.mem_range]
          rcases Nat.eq_zero_or_pos a with rfl | hpos
          · positivity
          · exact Nat.lt_pow_of_log_lt (by norm_num) (by omega)
      _ = 2 ^ d := Finset.card_range _
  have lower : ∀ (S : Finset ℕ) (d : ℕ), (S.card - 2 ^ d) * (d + 1) ≤ ∑ a ∈ S, digits a := by
    intro S d
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun a => digits a ≤ d)
    have hc := count S d
    have hneg : S.card - 2 ^ d ≤ (S.filter (fun a => ¬ digits a ≤ d)).card := by omega
    calc (S.card - 2 ^ d) * (d + 1) ≤ (S.filter (fun a => ¬ digits a ≤ d)).card * (d + 1) :=
          Nat.mul_le_mul_right _ hneg
      _ ≤ ∑ a ∈ S.filter (fun a => ¬ digits a ≤ d), digits a := by
          have := Finset.card_nsmul_le_sum (S.filter (fun a => ¬ digits a ≤ d)) digits (d + 1)
            (fun a ha => by simp only [Finset.mem_filter] at ha; omega)
          simpa [smul_eq_mul] using this
      _ ≤ ∑ a ∈ S, digits a :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have upper : ∀ out : List ℕ, ∑ a ∈ primes out, digits a ≤ bits out := by
    intro out
    calc ∑ a ∈ primes out, digits a ≤ ∑ a ∈ out.toFinset, digits a :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ ∑ a ∈ out.toFinset, out.count a • digits a := by
          apply Finset.sum_le_sum
          intro a ha
          have : 1 ≤ out.count a := List.count_pos_iff.mpr (List.mem_toFinset.mp ha)
          simpa [smul_eq_mul] using Nat.mul_le_mul_right (digits a) this
      _ = bits out := by rw [bits, Finset.sum_list_map_count]
  intro rate hrate ⟨C, D, B, N, h⟩
  obtain ⟨n, hn, hK⟩ := hrate (D * B * 2 ^ (2 * (C * D * B) + 2)) N
  obtain ⟨out, h1, h2, h3⟩ := h n hn
  set M := C * D * B with hM
  set k := (primes out).card with hk
  set P := 2 ^ (2 * M + 1) with hP
  have hrk : rate n ≤ D * B * k := by
    calc rate n ≤ D * out.length := h2
      _ ≤ D * (B * k) := Nat.mul_le_mul_left _ h3
      _ = D * B * k := by ring
  have hkP : 2 * P < k := by
    have e : 2 ^ (2 * M + 2) = 2 * P := by rw [hP, pow_succ]; ring
    rw [e] at hK
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hK hrk)
  have hbits : bits out ≤ M * k := by
    calc bits out ≤ C * rate n := h1
      _ ≤ C * (D * B * k) := Nat.mul_le_mul_left _ hrk
      _ = M * k := by rw [hM]; ring
  have hlow := lower (primes out) (2 * M + 1)
  have hup := upper out
  rw [← hk, ← hP] at hlow
  have hx : k ≤ 2 * (k - P) := by omega
  have hchain : (k - P) * (2 * M + 1 + 1) ≤ M * k := le_trans hlow (le_trans hup hbits)
  have hkpos : 0 < k := by omega
  nlinarith

import OMAStatements.S_mo_357900
import Mathlib

/-!
x² maps to g² = 1. Since ord(g) = 2 divides ord(x), ord(x²) = ord(x)/gcd(ord(x), 2) = ord(x)/2. The lifts of g are x·k with k in the central kernel, and (x·k)² = x²·k², so the possible orders are exactly 2·ord(x²k²).
-/

theorem OMA.solution : type_of% @OMA.S_mo_357900.main := by
  intro H G _ _ _ π _ hcen g hg x hx
  have hg2 : g ^ 2 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have part2 : ∀ y : H, π y = g → orderOf y = 2 * orderOf (y ^ 2) := by
    intro y hy
    have hdvd : 2 ∣ orderOf y := by
      rw [← hg, ← hy]; exact orderOf_map_dvd π y
    have hpos : 0 < orderOf y := orderOf_pos y
    rw [orderOf_pow' y two_ne_zero, Nat.gcd_eq_right hdvd, Nat.mul_div_cancel' hdvd]
  have hsq : ∀ (y : H) (k : π.ker), (y * k) ^ 2 = y ^ 2 * (k : H) ^ 2 := by
    intro y k
    have hk := Subgroup.mem_center_iff.mp (hcen k.2) y
    rw [sq, sq, sq, mul_assoc, ← mul_assoc (k : H), ← hk, mul_assoc, mul_assoc]
  refine ⟨by rw [MonoidHom.mem_ker, map_pow, hx, hg2], part2 x hx, ?_⟩
  ext n
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hk : x⁻¹ * y ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hx, hy, inv_mul_cancel]
    refine ⟨⟨x⁻¹ * y, hk⟩, ?_⟩
    have := hsq x ⟨x⁻¹ * y, hk⟩
    simp only [mul_inv_cancel_left] at this
    rw [← this, part2 y hy]
  · rintro ⟨k, rfl⟩
    refine ⟨x * k, by rw [map_mul, hx, MonoidHom.mem_ker.mp k.2, mul_one], ?_⟩
    rw [part2 (x * k) (by rw [map_mul, hx, MonoidHom.mem_ker.mp k.2, mul_one]), hsq]

import OMAStatements.S_mo_393568
import Mathlib

open Finset

/-!
Discrete maximum principle for radius ratios. Let `w₀` maximize `ρ = r_Q / r_P` with value `L`.
`angle a b c = arccos(1 - 2·(b/(a+b))·(c/(a+c)))` is scale-invariant and monotone in `b` and `c`
(strictly in `b`). At an interior vertex `v` with `ρ v = L`, we have `r_Q v = L r_P v` and
`r_Q ≤ L r_P` elsewhere, so each corner angle of `Q` is at most the corresponding angle of `P`.
Both angle sums equal `2π`, so no corner can be strict: every first neighbour also has `ρ = L`.
Propagating `ρ = L` along the given path from `w₀` reaches a boundary vertex where `ρ = L`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_393568.main := by
  intro V _ _ corners B hpath P Q
  classical
  obtain ⟨w0, -, hw0⟩ := Finset.exists_max_image Finset.univ
    (fun v => Q.radius v / P.radius v) Finset.univ_nonempty
  set L := Q.radius w0 / P.radius w0 with hL
  have hmax : ∀ v, Q.radius v / P.radius v ≤ L := fun v => hw0 v (Finset.mem_univ v)
  have hLpos : 0 < L := div_pos (Q.pos w0) (P.pos w0)
  have hQle : ∀ v, Q.radius v ≤ L * P.radius v := fun v =>
    (div_le_iff₀ (P.pos v)).mp (hmax v)
  have hfrac : ∀ a b b' : ℝ, 0 < a → 0 < b → b ≤ b' →
      b / (a + b) ≤ b' / (a + b') ∧ (b < b' → b / (a + b) < b' / (a + b')) := by
    intro a b b' ha hb hbb
    refine ⟨?_, fun h => ?_⟩
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hfr01 : ∀ a b : ℝ, 0 < a → 0 < b → 0 < b / (a + b) ∧ b / (a + b) < 1 :=
    fun a b ha hb => ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have hmem : ∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t < 1 → 1 - 2 * s * t ∈ Set.Icc (-1 : ℝ) 1 :=
    fun s t hs hs1 ht ht1 => ⟨by nlinarith [mul_lt_mul'' hs1 ht1 hs.le ht.le], by nlinarith [mul_pos hs ht]⟩
  have hang : ∀ a b c b' c' : ℝ, 0 < a → 0 < b → 0 < c → b ≤ b' → c ≤ c' →
      OMA.S_mo_393568.angle a b c ≤ OMA.S_mo_393568.angle a b' c' ∧
      (b < b' → OMA.S_mo_393568.angle a b c < OMA.S_mo_393568.angle a b' c') := by
    intro a b c b' c' ha hb hc hbb hcc
    have hb' : 0 < b' := lt_of_lt_of_le hb hbb
    have hc' : 0 < c' := lt_of_lt_of_le hc hcc
    obtain ⟨u1, u2⟩ := hfrac a b b' ha hb hbb
    obtain ⟨v1, -⟩ := hfrac a c c' ha hc hcc
    obtain ⟨p1, p2⟩ := hfr01 a b ha hb
    obtain ⟨q1, q2⟩ := hfr01 a c ha hc
    obtain ⟨p1', p2'⟩ := hfr01 a b' ha hb'
    obtain ⟨q1', q2'⟩ := hfr01 a c' ha hc'
    unfold OMA.S_mo_393568.angle
    refine ⟨Real.strictAntiOn_arccos.antitoneOn (hmem _ _ p1' p2' q1' q2') (hmem _ _ p1 p2 q1 q2) ?_,
      fun hlt => Real.strictAntiOn_arccos (hmem _ _ p1' p2' q1' q2') (hmem _ _ p1 p2 q1 q2) ?_⟩
    · nlinarith [mul_le_mul u1 v1 q1.le p1'.le]
    · have h2 := u2 hlt
      nlinarith [mul_lt_mul_of_pos_right h2 q1, mul_le_mul_of_nonneg_left v1 p1'.le]
  have hsc : ∀ a b c : ℝ, OMA.S_mo_393568.angle (L * a) (L * b) (L * c) =
      OMA.S_mo_393568.angle a b c := by
    intro a b c
    unfold OMA.S_mo_393568.angle
    rw [← mul_add, ← mul_add, mul_div_mul_left _ _ hLpos.ne', mul_div_mul_left _ _ hLpos.ne']
  have key : ∀ v, v ∉ B → Q.radius v / P.radius v = L →
      ∀ t ∈ corners v, Q.radius t.1 / P.radius t.1 = L := by
    intro v hv hρv t ht
    by_contra hne
    have hQv : Q.radius v = L * P.radius v := (div_eq_iff (P.pos v).ne').mp hρv
    have hlt1 : Q.radius t.1 < L * P.radius t.1 :=
      lt_of_le_of_ne (hQle _) (fun h => hne ((div_eq_iff (P.pos _).ne').mpr h))
    have hterm : ∀ s ∈ corners v,
        OMA.S_mo_393568.angle (Q.radius v) (Q.radius s.1) (Q.radius s.2) ≤
        OMA.S_mo_393568.angle (P.radius v) (P.radius s.1) (P.radius s.2) := by
      intro s _
      rw [← hsc (P.radius v) (P.radius s.1) (P.radius s.2), hQv]
      exact (hang _ _ _ _ _ (mul_pos hLpos (P.pos v)) (Q.pos _) (Q.pos _) (hQle _) (hQle _)).1
    have hstrict : OMA.S_mo_393568.angle (Q.radius v) (Q.radius t.1) (Q.radius t.2) <
        OMA.S_mo_393568.angle (P.radius v) (P.radius t.1) (P.radius t.2) := by
      rw [← hsc (P.radius v) (P.radius t.1) (P.radius t.2), hQv]
      exact (hang _ _ _ _ _ (mul_pos hLpos (P.pos v)) (Q.pos _) (Q.pos _) (hQle _) (hQle _)).2 hlt1
    have := Finset.sum_lt_sum hterm ⟨t, ht, hstrict⟩
    rw [Q.flat v hv, P.flat v hv] at this
    exact lt_irrefl _ this
  obtain ⟨w, hwB, hrel⟩ := hpath w0
  have hprop : ∀ y, Relation.ReflTransGen (fun x y => ∃ z, (y, z) ∈ corners x) w0 y →
      (∃ b ∈ B, Q.radius b / P.radius b = L) ∨ Q.radius y / P.radius y = L := by
    intro y hy
    induction hy with
    | refl => exact Or.inr rfl
    | @tail x y' _ hxy ih =>
      rcases ih with h | h
      · exact Or.inl h
      · by_cases hxB : x ∈ B
        · exact Or.inl ⟨x, hxB, h⟩
        · obtain ⟨z, hz⟩ := hxy
          exact Or.inr (key x hxB h _ hz)
  rcases hprop w hrel with ⟨b, hb, hbL⟩ | h
  · exact ⟨b, hb, fun v => hbL ▸ hmax v⟩
  · exact ⟨w, hwB, fun v => h ▸ hmax v⟩

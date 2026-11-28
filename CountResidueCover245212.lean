import CountResidueBound245212

/-! Verify only ordered exponent pairs whose product can enter the interval. -/
namespace OMA.CountResidueCover245212
open Finset OMA.CountResidueBound245212

def short (rows : List Row) (lo hi : ℕ) : Prop :=
  ∀ b ∈ Ico 1 hi, ∀ c ∈ Icc b (hi/(b+1)),
    lo ≤ (b+1)*(c+1) → (b+1)*(c+1) < hi →
      (rows.any fun r => decide (r.1=b ∧ r.2.1=c))=true

instance (rows : List Row) (lo hi : ℕ) : Decidable (short rows lo hi) := by
  unfold short; infer_instance

theorem covers_of_short {rows : List Row} {lo hi : ℕ} (h : short rows lo hi) :
    covers rows lo hi := by
  intro b hb c _ bc lower upper
  have bound : c ≤ hi/(b+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos b)).mpr (by
    calc c*(b+1) = (b+1)*c := Nat.mul_comm _ _
         _ ≤ (b+1)*(c+1) := Nat.mul_le_mul_left _ (by omega)
         _ ≤ hi := upper.le)
  exact h b hb c (mem_Icc.mpr ⟨bc,bound⟩) lower upper

end OMA.CountResidueCover245212

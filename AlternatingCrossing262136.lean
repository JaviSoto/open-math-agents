import AlternatingSeparated262136

/-! With index-based signs, an overlapping collision can be cancelled
down to two disjoint pieces. -/
namespace OMA.AlternatingCrossing262136

open OMA.S_oeis_a262136 (Adm2 T)
open AlternatingProgression262136 (block block_size progression progression_block)

private theorem split {u v m j k s : ℕ} (js : j<s) (sk : s≤k) :
    T u v m 0 j k = T u v m 0 j (s-1) + T u v m 0 s k := by
  change progression u v m 0 j k = progression u v m 0 j (s-1) + progression u v m 0 s k
  have prev : j ≤ s-1 := Nat.le_sub_of_add_le js
  rw [progression_block (js.le.trans sk) (by decide),
    progression_block prev (by decide), progression_block sk (by decide)]
  simp only [Nat.zero_mul,Nat.sub_zero]
  have total : (s-1+1-j)+(k+1-s)=k+1-j := by omega
  have start : j+(s-1+1-j)=s := by omega
  rw [← total,AlternatingMidpoint262136.block_add,start]

/-- A crossing pair with index-based signs has even uncovered pieces;
the later half-length exceeds the earlier by a positive multiple of
the effective step u/gcd(u,m). -/
theorem crossing {u v m j k s t : ℕ} (u1 : 1 < u) (vu : v < u) (cop : u.Coprime v)
    (mp : 0 < m) (ja : Adm2 u v j k) (sa : Adm2 u v s t)
    (js : j < s) (sk : s ≤ k) (kt : k < t)
    (hit : Int.fract (T u v m 0 j k) = Int.fract (T u v m 0 s t)) :
    ∃ a b : ℕ, s-j=2*a ∧ t-k=2*b ∧ a<b ∧ u/u.gcd m ∣ b-a := by
  obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp hit
  rw [split js sk,split (show s<k+1 by omega) (show k+1≤t by omega)] at hz
  have tails : Int.fract (T u v m 0 j (s-1)) = Int.fract (T u v m 0 (k+1) t) := by
    apply Int.fract_eq_fract.mpr
    refine ⟨z,?_⟩
    rw [Nat.add_sub_cancel] at hz
    linarith only [hz]
  have jtail : Adm2 u v j (s-1) :=
    ⟨ja.1,by omega,fun large unit=>ja.2.2 (by omega) unit⟩
  have ktail : Adm2 u v (k+1) t := ⟨by have := sa.1; omega,by omega,fun _ _=>by omega⟩
  obtain ⟨a,b,aj,bk,ab,bd⟩ := AlternatingSeparated262136.original
    u1 vu cop mp (by decide : 0≤1) jtail ktail (by omega) tails
  exact ⟨a,b,by omega,by omega,ab,bd⟩

#print axioms crossing

private theorem indexed_block {u v m j k : ℕ} (jk : j ≤ k) :
    T u v m 0 j k = block u v m j (k+1-j) j := by
  change progression u v m 0 j k = _
  rw [progression_block jk (by decide),Nat.zero_mul,Nat.sub_zero]

private theorem abs_bound {u v m j h e d : ℕ} (vu : v < u) (mp : 0 < m)
    (jp : 0 < j) (hp : 0 < h) (d0 : 0 < d) (den : d ≤ u*j-v) :
    |block u v m j h e| ≤ (d:ℚ)⁻¹ := by
  have low : 0 < u*j-v := d0.trans_le den
  apply (block_size vu mp jp hp).2.1.trans
  have dd : (0:ℚ) < d := by exact_mod_cast d0
  have base : (0:ℚ) < (u*j-v:ℕ) := by exact_mod_cast low
  apply (inv_le_inv₀ (pow_pos base _) dd).mpr
  exact_mod_cast den.trans (Nat.le_self_pow mp.ne' _)

/-- The two uncovered tails in a strict nesting obey the same even
length and effective step restrictions as a disjoint collision. -/
theorem nested {u v m j k s t : ℕ} (u1 : 1 < u) (vu : v < u) (cop : u.Coprime v)
    (mp : 0 < m) (ja : Adm2 u v j k) (sa : Adm2 u v s t)
    (js : j < s) (tk : t < k)
    (hit : Int.fract (T u v m 0 j k) = Int.fract (T u v m 0 s t)) :
    ∃ a b : ℕ, s-j=2*a ∧ k-t=2*b ∧ a<b ∧ u/u.gcd m ∣ b-a := by
  have st := sa.2.1
  obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp hit
  rw [split js (st.trans tk.le),split (show s<t+1 by omega) (show t+1≤k by omega),
    Nat.add_sub_cancel] at hz
  let a := block u v m j (s-j) j
  let b := block u v m (t+1) (k-t) (t+1)
  have tail : a+b=(z:ℚ) := by
    rw [indexed_block (show j ≤ s-1 by omega),indexed_block (show t+1 ≤ k by omega)] at hz
    rw [show s-1+1-j=s-j by omega, show k+1-(t+1)=k-t by omega] at hz
    change a+(T u v m 0 s t+b)-T u v m 0 s t=(z:ℚ) at hz
    linarith only [hz]
  have jden : 2≤u*j-v := by
    by_contra! tiny
    have jp := ja.1
    have uj := Nat.le_mul_of_pos_right u jp
    have j1 : j=1 := by
      by_contra! large
      have two := Nat.mul_le_mul_left u (by omega : 2 ≤ j)
      rw [Nat.mul_two] at two
      omega
    have unit : u-v=1 := by
      have eq : u*j-v=1 := by omega
      simpa [j1] using eq
    have := ja.2.2 (by omega) unit
    omega
  have tden : 3≤u*(t+1)-v := by
    have mono := Nat.mul_lt_mul_of_pos_left (show j<t+1 by omega) (show 0<u by omega)
    omega
  have a_cap : |a| ≤ (2:ℚ)⁻¹ := abs_bound vu mp ja.1 (by omega) (by decide) jden
  have b_cap : |b| ≤ (3:ℚ)⁻¹ := abs_bound vu mp (by omega) (by omega) (by decide) tden
  have small : |(z:ℚ)|<1 := by
    rw [←tail]
    norm_num at a_cap b_cap
    linarith only [abs_add_le a b,a_cap,b_cap]
  have zz : z=0 := by have bound := abs_lt.mp small; norm_cast at bound; omega
  have eq : a=-b := by rw [zz,Int.cast_zero] at tail; exact eq_neg_of_add_eq_zero_left tail
  have mag := congrArg abs eq
  change |block u v m j (s-j) j| = |(-(block u v m (t+1) (k-t) (t+1)))| at mag
  rw [abs_neg,AlternatingMidpoint262136.normal_sign vu mp ja.1 (by omega),
    AlternatingMidpoint262136.normal_sign vu mp (by omega) (by omega)] at mag
  exact AlternatingSeparated262136.lengths u1 vu cop mp ja.1 (by omega) (by omega) (by omega) mag

#print axioms nested

end OMA.AlternatingCrossing262136

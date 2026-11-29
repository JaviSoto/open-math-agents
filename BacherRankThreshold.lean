import BacherExactOriginal
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! The least recurring prime-factor rank of increments with a prescribed
Bacher quotient. The finite set below uses the original Bernoulli numbers. -/
namespace OMA.BacherRankThreshold
open Nat Finset ArithmeticFunction OMA.BacherExactOriginal
open scoped ArithmeticFunction.Omega
open private OMA.BacherExactOriginal.local_test OMA.BacherExactOriginal.raw_value
  from BacherExactOriginal

def rows (m L : ℕ) : Finset ℕ :=
  (range L).filter fun r => r % 2 = 1 ∧ (r.gcd L).gcd (raw r) = m

private theorem member {d m L : ℕ} (hL : 0<L) (ev : 2∣L) (ml : m∣L)
    (closed : ∀ p, p.Prime → p∣L → p-1∣L) (od : Odd d) (hit : value d=m) :
    d%L ∈ rows m L := by
  have h := Nat.mod_modEq d L
  have md : (d%L)%2 = d%2 := h.of_dvd ev
  have parity : (d%L)%2 = 1 := md.trans (Nat.odd_iff.mp od)
  have eqn := BacherExactRange.clipped_period raw (OMA.BacherExactOriginal.local_test closed)
    (Nat.odd_iff.mpr parity) od h
  rw [OMA.BacherExactOriginal.raw_value] at hit
  exact mem_filter.mpr ⟨mem_range.mpr (mod_lt _ hL),parity,eqn.trans (by
    rw [BacherExactRange.clipped,Nat.gcd_right_comm,hit,Nat.gcd_eq_left ml])⟩

/-- Below the first recurring rank, every possible increment is an actual
divisor of the finite modulus, including when the value never occurs. -/
theorem below {d m L b : ℕ} (hL : 0<L) (ev : 2∣L) (ml : m∣L)
    (closed : ∀ p, p.Prime → p∣L → p-1∣L)
    (bound : ∀ r ∈ rows m L, b ≤ Ω (r.gcd L))
    (od : Odd d) (hit : value d=m) (low : Ω d ≤ b) : d ∣ L := by
  have hb := bound _ (member hL ev ml closed od hit)
  rw [(mod_modEq d L).gcd_eq] at hb
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left d L
  have ht := Nat.gcd_pos_of_pos_right d hL
  have up : u≠0 := by rintro rfl; simp at hu; exact od.pos.ne' hu
  have split : Ω d = Ω (d.gcd L) + Ω u := by
    conv_lhs => rw [hu]
    exact cardFactors_mul ht.ne' up
  have one : u=1 := (cardFactors_eq_zero_iff_eq_zero_or_one.mp (by omega)).resolve_left up
  rw [one,mul_one] at hu
  exact hu ▸ (Nat.gcd_dvd_right d L)

/-- The complete eventual description on the first recurring rank. Rays
are indexed by distinct residues r, so are disjoint. -/
theorem boundary {m L b : ℕ} (hL : 0<L) (ev : 2∣L) (ml : m∣L)
    (closed : ∀ p, p.Prime → p∣L → p-1∣L)
    (bound : ∀ r ∈ rows m L, b ≤ Ω (r.gcd L)) :
    ∃ D : ℕ, ∀ d>D, (Odd d ∧ value d=m ∧ Ω d=b+1) ↔
      ∃ r ∈ rows m L, Ω (r.gcd L)=b ∧
        ∃ q : ℕ, q.Prime ∧ q ≡ r/(r.gcd L) [MOD L/(r.gcd L)] ∧ d=(r.gcd L)*q := by
  classical
  have rays : ∀ r ∈ rows m L, ∃ B : ℕ, ∀ q : ℕ, q.Prime → B<q →
      q ≡ r/(r.gcd L) [MOD L/(r.gcd L)] →
      Odd (r.gcd L*q) ∧ r.gcd L*q ≡ r [MOD L] ∧ value (r.gcd L*q)=m := by
    intro r hr
    obtain ⟨_,parity,hit⟩ := mem_filter.mp hr
    obtain ⟨B,H⟩ := prime_ray (L:=L) (Nat.odd_iff.mpr parity) closed
    exact ⟨B, fun q pq hq eqn => by simpa only [←hit] using H q pq hq eqn⟩
  choose B hB using rays
  let cut (r : ℕ) := if hr : r∈rows m L then r.gcd L * B r hr else 0
  refine ⟨max L ((rows m L).sup cut),?_⟩
  intro d hd
  constructor
  · rintro ⟨od,hit,size⟩
    let r := d%L
    have hr : r∈rows m L := member hL ev ml closed od hit
    let t := r.gcd L
    have tp : 0<t := Nat.gcd_pos_of_pos_right _ hL
    have tr : t∣r := Nat.gcd_dvd_left .. 
    have tl : t∣L := Nat.gcd_dvd_right ..
    have congr : r ≡ d [MOD L] := mod_modEq d L
    have td : t∣d := by
      change r.gcd L ∣ d
      rw [congr.gcd_eq]
      exact Nat.gcd_dvd_left .. 
    let q := d/t
    have prod : t*q=d := Nat.mul_div_cancel' td
    have small : t<d := lt_of_le_of_lt (Nat.le_of_dvd hL tl) (by omega)
    have qp : 1<q := by
      by_contra! le
      have := Nat.mul_le_mul_left t le
      omega
    have add : Ω d = Ω t + Ω q := by rw [←prod]; exact cardFactors_mul tp.ne' (by omega)
    have nonzero : 0<Ω q := cardFactors_pos_iff_one_lt.mpr qp
    have bt : b≤Ω t := bound r hr
    have modq : t*q ≡ t*(r/t) [MOD t*(L/t)] := by
      rw [prod,Nat.mul_div_cancel' tr,Nat.mul_div_cancel' tl]; exact congr.symm
    have rank_t : Ω t=b := by omega
    exact ⟨r,hr,rank_t,q,cardFactors_eq_one_iff_prime.mp (by omega),
      Nat.ModEq.mul_left_cancel' tp.ne' modq,prod.symm⟩
  · rintro ⟨r,hr,bt,q,pq,eqn,rfl⟩
    have ht := Nat.gcd_pos_of_pos_right r hL
    have cut_le : r.gcd L * B r hr ≤ (rows m L).sup cut := by
      simpa [cut,hr] using (Finset.le_sup (f:=cut) hr)
    have large : B r hr<q := by
      by_contra! small
      have := Nat.mul_le_mul_left (r.gcd L) small
      omega
    obtain ⟨od,_,hit⟩ := hB r hr q pq large eqn
    exact ⟨od,hit,by rw [cardFactors_mul ht.ne' pq.ne_zero,bt,cardFactors_apply_prime pq]⟩

/-- Every passing residue gives arbitrarily large increments at the claimed
rank, whether or not its rank is minimal among the passing residues. -/
theorem recurring {m L r : ℕ} (hL : 0<L)
    (closed : ∀ p, p.Prime → p∣L → p-1∣L) (hr : r∈rows m L) (D : ℕ) :
    ∃ d>D, Odd d ∧ value d=m ∧ Ω d=Ω (r.gcd L)+1 := by
  obtain ⟨_,parity,eqn⟩ := mem_filter.mp hr
  have ht := Nat.gcd_pos_of_pos_right r hL
  obtain ⟨B,hB⟩ := prime_ray (L:=L) (Nat.odd_iff.mpr parity) closed
  have lm := Nat.div_pos (Nat.le_of_dvd hL (Nat.gcd_dvd_right r L)) ht
  obtain ⟨q,hq,pq,modq⟩ := Nat.forall_exists_prime_gt_and_modEq (max B D)
    lm.ne' (Nat.coprime_div_gcd_div_gcd ht)
  obtain ⟨od,_,hit⟩ := hB q pq (by omega) modq
  refine ⟨r.gcd L*q,lt_of_lt_of_le (by omega : D<q) (Nat.le_mul_of_pos_left q ht),od,
    hit.trans eqn,?_⟩
  rw [cardFactors_mul ht.ne' pq.ne_zero,cardFactors_apply_prime pq]

#print axioms below
#print axioms boundary
#print axioms recurring
end OMA.BacherRankThreshold

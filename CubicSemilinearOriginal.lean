import CubicSemilinearBoxes
import CubicSplice284759
import HalfCubicKorselt284759

/-! Fixed-support exponent sets for the original cubic power sums. -/
namespace OMA.CubicSemilinearOriginal
open Nat Finset OMA.SemilinearBoxes

/-- Coordinates start at zero; the actual exponents are `a i + 1`. -/
def number (P : Finset ℕ) (a : P → ℕ) := ∏ i : P, i.val ^ (a i + 1)

private theorem box_criterion (P : Finset ℕ) (prime : ∀ p ∈ P, Nat.Prime p)
    (test : ℕ → Prop) (lift : ∀ (h : ℕ), 0 < h →
      (∃ n, 0 < n ∧ test n ∧ n ≡ h [MOD 4]) →
      (∀ p k : ℕ, p.Prime → p^(k+1) ∣ h →
        ∃ n, 0 < n ∧ p^(k+1) ∣ n ∧ n ≡ h [MOD 2*(p-1)] ∧ test n) → test h) :
    BoxUnion (fun a => test (number P a)) := by
  classical
  by_cases empty : P = ∅
  · subst P
    by_cases yes : test 1
    · refine ⟨{fun _ => (0,0)},fun a => ?_⟩
      simp [number,yes]
    · refine ⟨∅,fun a => ?_⟩
      simp [number,yes]
  let M := 4 * ∏ i : P, (i.val-1)
  have prime' (i:P) := prime i i.prop
  have mp : 0 < M := Nat.mul_pos (by decide) (prod_pos fun i _ => by have := (prime' i).two_le; omega)
  let _ : NeZero M := ⟨mp.ne'⟩
  let tag (i:P) (z:ℕ) := (i.val : ZMod M)^(z+1)
  refine of_splicing tag (fun i => ?_) _ ?_
  · obtain ⟨t,d,hd,h⟩ := periodic_pow (i.val : ZMod M)
    exact ⟨t,d,hd,fun n hn => by simp only [tag,show n+d+1=n+1+d by omega]; exact h (n+1) (by omega)⟩
  intro a witness
  have pos (b : P → ℕ) : 0 < number P b := prod_pos fun i _ => pow_pos (prime' i).pos _
  have agree {b} (hh : ∀ i, tag i (b i)=tag i (a i)) : number P b ≡ number P a [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [number,Nat.cast_prod,Nat.cast_pow]
    exact prod_congr rfl (fun i _ => hh i)
  apply lift _ (pos a)
  · obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨b,hb,hc,_⟩ := witness ⟨v,hv⟩
    exact ⟨_,pos b,hb,(agree hc).of_dvd (dvd_mul_right 4 _)⟩
  · intro p k pp pk
    have pn := (dvd_pow_self p (Nat.succ_ne_zero k)).trans pk
    obtain ⟨i,_,hi⟩ := (pp.prime.dvd_finsetProd_iff _).mp pn
    have eq : p=i.val := (Nat.prime_dvd_prime_iff_eq pp (prime' i)).mp (pp.dvd_of_dvd_pow hi)
    subst p
    obtain ⟨b,hb,hc,le⟩ := witness i
    let rest := ∏ j ∈ univ.erase i, j.val ^ (a j + 1)
    have hr : ¬ i.val ∣ rest := by
      intro h
      obtain ⟨j,hj,div⟩ := (pp.prime.dvd_finsetProd_iff _).mp h
      exact (Finset.ne_of_mem_erase hj) (Subtype.ext
        ((Nat.prime_dvd_prime_iff_eq pp (prime' j)).mp (pp.dvd_of_dvd_pow div)).symm)
    have parts : number P a = i.val^(a i+1) * rest :=
      (mul_prod_erase (univ : Finset P) (fun j => j.val^(a j+1)) (mem_univ i)).symm
    have cop := (pp.coprime_iff_not_dvd.mpr hr).pow_left (k+1)
    have small : i.val^(k+1) ∣ i.val^(a i+1) := cop.dvd_of_dvd_mul_right (parts ▸ pk)
    have large : i.val^(k+1) ∣ number P b := small.trans ((pow_dvd_pow _ (by omega : a i+1 ≤ b i+1)).trans
      (dvd_prod_of_mem (fun j : P => j.val^(b j+1)) (mem_univ i)))
    have factor : i.val-1 ∣ ∏ j : P, (j.val-1) := dvd_prod_of_mem _ (mem_univ i)
    have mod' : 2*(i.val-1) ∣ M := Nat.mul_dvd_mul (by decide : 2∣4) factor
    exact ⟨_,pos b,large,(agree hc).of_dvd mod',hb⟩

/-- Meštrović's full-exponent cubic test on any exact finite prime support. -/
theorem full (P : Finset ℕ) (prime : ∀ p ∈ P, Nat.Prime p) :
    BoxUnion (fun a => let n := number P a; n^3 ∣ ∑ j ∈ Icc 1 (n-1), j^(n-2)) := by
  apply box_criterion P prime (fun n => n^3 ∣ ∑ j ∈ Icc 1 (n-1), j^(n-2))
  intro h hp congr witness
  obtain ⟨n,np,hit,mod4⟩ := congr
  have on := ((OMA.CubicBernoulliAll284759.original_all np).mp hit).1
  have oh : Odd h := by
    rw [Nat.odd_iff] at on ⊢
    exact (show h%2=n%2 from (mod4.of_dvd (by decide : 2∣4)).symm).trans on
  apply OMA.CubicSplice284759.splice hp oh
  intro p k pp pk
  obtain ⟨b,bp,dv,hc,bh⟩ := witness p k pp pk
  exact ⟨b,bp,dv,hc.of_dvd (dvd_mul_left ..),bh⟩

open private OMA.QuarticIff284760.not_regular_den from QuarticIff284760

private theorem room {p k m : ℕ} (hp : 5 ≤ p) (big : 11 ≤ m) (le : p^(k+1) ≤ m) :
    k+1 < (m-3)/2 := by
  cases k with
  | zero => omega
  | succ k =>
    have grow (j : ℕ) : 2*j+9 ≤ p^(j+2) := by
      induction j with
      | zero => norm_num; nlinarith
      | succ j ih =>
        rw [show j+1+2=j+2+1 by omega,pow_succ]
        have := Nat.mul_le_mul ih hp
        omega
    have g := grow k
    change p^(k+2) ≤ m at le
    omega

/-- Splicing for the half-exponent cubic test, with twice the local period. -/
theorem half_splice {h : ℕ} (res : h%4=3)
    (witness : ∀ p k : ℕ, p.Prime → p^(k+1) ∣ h →
      ∃ n, 0 < n ∧ p^(k+1) ∣ n ∧ n ≡ h [MOD 2*(p-1)] ∧ n%4=3 ∧
        n^3 ∣ ∑ j ∈ Icc 1 (n-1), j^((n-1)/2)) :
    h^3 ∣ ∑ j ∈ Icc 1 (h-1), j^((h-1)/2) := by
  by_cases bh : 11 ≤ h
  swap
  · have small : h=3 ∨ h=7 := by omega
    have prime : h.Prime := by rcases small with rfl|rfl <;> decide
    obtain ⟨n,_,div,hc,resn,hit⟩ := witness h 0 prime (by simp)
    have hn : h ∣ n := by simpa using div
    have ko : h-1 ∣ n-1 := by
      apply Nat.modEq_zero_iff_dvd.mp
      have sub := Nat.ModEq.sub_right (by omega : 1≤n) prime.one_le (hc.of_mul_left 2)
      exact sub.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
    exact (OMA.HalfCubicKorselt284759.prime_divisor resn prime hn ko hit).2
  apply (OMA.CubicBernoulliAll284759.half_all res).mpr
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p a pp pk
  cases a with
  | zero => simp
  | succ k =>
    obtain ⟨n,np,pkn,hc,nres,hit⟩ := witness p k pp pk
    have bn : 11≤n := by
      by_contra! bad
      have cases : n=3 ∨ n=7 := by omega
      rcases cases with rfl|rfl <;> revert hit <;> decide +kernel
    have num := (OMA.CubicBernoulliAll284759.half_all nres).mp hit
    let e := (n-3)/2
    let t := (h-3)/2
    have nf : 2*e+3=n := by dsimp [e];omega
    have hf : 2*t+3=h := by dsimp [t];omega
    have en : Even e := ⟨e/2,by dsimp [e];omega⟩
    have et : Even t := ⟨t/2,by dsimp [t];omega⟩
    have pn := (dvd_pow_self p (Nat.succ_ne_zero k)).trans pkn
    have ph := (dvd_pow_self p (Nat.succ_ne_zero k)).trans pk
    let _ : Fact p.Prime := ⟨pp⟩
    have reg := OMA.QuarticIff284760.not_regular_den (by omega : 0<e) en (pn.trans num)
    have no2 : p≠2 := by rintro rfl; omega
    have no3 : p≠3 := by rintro rfl; exact reg en.two_dvd
    have large : 5≤p := by
      have := pp.two_le
      by_contra! small
      have pe : p=4 := by omega
      exact (by decide : ¬ Nat.Prime 4) (pe ▸ pp)
    have unit {z f : ℕ} (zp : p∣z) (zf : 2*f+3=z) : ¬p∣f := by
      intro df
      have div3 := (Nat.dvd_add_right (dvd_mul_of_dvd_right df 2)).mp (zf ▸ zp)
      have := Nat.le_of_dvd (by decide : 0<3) div3
      omega
    have unitSucc {z f : ℕ} (zp : p∣z) (zf : 2*f+3=z) : ¬p∣f+1 := by
      intro df
      have z1 : 2*(f+1)+1=z := by omega
      exact pp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right df 2)).mp (z1 ▸ zp))
    have congr' {m : ℕ} (c : n ≡ h [MOD m]) : 2*e ≡ 2*t [MOD m] := by
      have sub := Nat.ModEq.sub_right (by omega : 3≤n) (by omega : 3≤h) c
      simpa only [← nf, ← hf, Nat.add_sub_cancel] using sub
    have agree : e ≡ t [MOD p-1] := Nat.ModEq.mul_left_cancel' (by decide : 2≠0) (congr' hc)
    have w := pow_dvd_pow p (Nat.le_succ k)
    have same : n ≡ h [MOD p^k] := (Nat.modEq_zero_iff_dvd.mpr (w.trans pkn)).trans
      (Nat.modEq_zero_iff_dvd.mpr (w.trans pk)).symm
    have odd := pp.odd_of_ne_two no2
    have cop := (Nat.coprime_two_right.mpr odd).pow_left k
    have total : e ≡ t [MOD (p^(k+1)).totient] := by
      rw [Nat.totient_prime_pow_succ pp]
      exact (Nat.modEq_and_modEq_iff_modEq_mul
        (((Nat.coprime_self_sub_right pp.one_le).mpr (by simp)).pow_left k)).mp
        ⟨(congr' same).cancel_left_of_coprime cop,agree⟩
    exact OMA.PrimePowerMestrovic.transfer pp (by omega) (by omega)
      (by omega) (by omega) (room large bn (Nat.le_of_dvd np pkn))
      (room large bh (Nat.le_of_dvd (by omega) pk)) en et (unit pn nf) (unitSucc pn nf)
      (unitSucc ph hf) (fun d => reg (Nat.modEq_zero_iff_dvd.mp (agree.trans (Nat.modEq_zero_iff_dvd.mpr d))))
      total (pkn.trans num)

/-- Meštrović's half-exponent cubic test on any exact finite prime support. -/
theorem half (P : Finset ℕ) (prime : ∀ p ∈ P, Nat.Prime p) :
    BoxUnion (fun a => let n := number P a; n%4=3 ∧ n^3 ∣ ∑ j ∈ Icc 1 (n-1), j^((n-1)/2)) := by
  apply box_criterion P prime (fun n => n%4=3 ∧ n^3 ∣ ∑ j ∈ Icc 1 (n-1), j^((n-1)/2))
  intro h _ congr witness
  obtain ⟨n,_,⟨nr,_⟩,hc⟩ := congr
  have res : h%4=3 := (show h%4=n%4 from hc.symm).trans nr
  exact ⟨res,half_splice res witness⟩

#print axioms full
#print axioms half

/-- For any infinite fixed-support set of the indicated shape, multiplication by a
fixed positive power of just one of its primes preserves a whole progression. -/
theorem number_ray (P : Finset ℕ) (test : ℕ → Prop)
    (boxes : BoxUnion (fun a => test (number P a)))
    (infinite : Set.Infinite {a : P → ℕ | test (number P a)}) :
    ∃ a : P → ℕ, ∃ p ∈ P, ∃ d : ℕ, 0 < d ∧
      ∀ k : ℕ, test (number P a * p^(d*k)) := by
  classical
  obtain ⟨a,i,d,hd,law⟩ := infinite_ray boxes infinite
  refine ⟨a,i.val,i.prop,d,hd,?_⟩
  intro k
  have eq : number P (fun j => if j=i then a j+d*k else a j) = number P a * i.val^(d*k) := by
    unfold number
    rw [← mul_prod_erase (univ : Finset P) _ (mem_univ i),
      ← mul_prod_erase (univ : Finset P) (fun j => j.val^(a j+1)) (mem_univ i)]
    simp only [ite_true]
    have rest : (∏ j ∈ univ.erase i, j.val^((if j=i then a j+d*k else a j)+1)) =
        ∏ j ∈ univ.erase i, j.val^(a j+1) :=
      prod_congr rfl (fun j hj => by simp [Finset.ne_of_mem_erase hj])
    rw [rest,show a i+d*k+1=a i+1+d*k by omega,pow_add]
    ac_rfl
  exact eq ▸ law k

#print axioms number_ray

end OMA.CubicSemilinearOriginal

import CubicBernoulliCriterion284759
import PowerSumRegular284760

/-! Transfer a Bernoulli numerator condition on every prime in the support
of n to an integer divisibility of the original Meštrović power sums. -/
namespace OMA.WholeSupportMestrovic
open Nat Finset OMA.CubicBernoulliLocal284759
open private OMA.PowerSumRegular284760.reflect3 OMA.PowerSumRegular284760.ico_range
  from PowerSumRegular284760

def radical (n : ℕ) := ∏ p ∈ n.primeFactors, p

private theorem prime_rad {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (pn : p ∣ n) :
    p ∣ radical n :=
  Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp,pn,hn⟩)

theorem even_sum {n b : ℕ} (on : Odd n) (eb : Even b) (bpos : 0 < b)
    (unit : n.Coprime (b+3)) (hit : radical n ∣ (bernoulli (b+2)).num.natAbs) :
    n * radical n ∣ ∑ i ∈ range n, i^(b+2) := by
  let r := radical n
  let s := ∑ i ∈ range n, i^(b+2)
  let B := bernoulli (b+2)
  have rn : r ∣ n := Nat.prod_primeFactors_dvd n
  have rp := Nat.pos_of_dvd_of_pos rn on.pos
  have np := on.pos
  have nz : (n:ℚ) ≠ 0 := by exact_mod_cast np.ne'
  have rz : (r:ℚ) ≠ 0 := by exact_mod_cast rp.ne'
  have base : r.Coprime (B/(r:ℚ)).den :=
    (OMA.CubicBernoulliCriterion284759.denominator rp B).mp hit
  have result : (n*r).Coprime ((s:ℚ)/((n*r:ℕ):ℚ)).den := by
    apply Nat.coprime_of_dvd
    intro p hp pn bad
    have pn' : p∣n := (hp.dvd_mul.mp pn).elim id (fun a => a.trans rn)
    have pr : p∣r := prime_rad np.ne' hp pn'
    let : Fact p.Prime := ⟨hp⟩
    have hB : B/(r:ℚ) ∈ localRing p := Rat.padicValuation_le_one_iff.mpr
      (fun d => Nat.not_coprime_of_dvd_of_dvd hp.one_lt pr d base)
    have big : 3≤p := by
      have two := hp.two_le
      by_contra! sm
      have : p=2 := by omega
      exact (Nat.not_even_iff_odd.mpr on) (Nat.even_iff.mpr (by simpa [this] using (Nat.dvd_iff_mod_eq_zero.mp pn')))
    have err := OMA.CubicBernoulliLocal284759.error big np pn' eb bpos
      (fun d => Nat.not_coprime_of_dvd_of_dvd hp.one_lt pn' d unit)
    obtain ⟨a,ha⟩ := rn
    have cast : (n:ℚ)=(r:ℚ)*a := by exact_mod_cast ha
    have ident : (s:ℚ)/((n*r:ℕ):ℚ) =
        a*((s:ℚ)/(n:ℚ)^2-B/n)+B/r := by
      push_cast
      field_simp
      rw [cast]
      ring
    have hs : (s:ℚ)/((n*r:ℕ):ℚ) ∈ localRing p := by
      rw [ident]
      apply (localRing p).add_mem _ hB
      apply (localRing p).mul_mem (natCast_mem _ a)
      convert err using 1
      simp [s,B]
    exact Rat.padicValuation_le_one_iff.mp hs bad
  change n*r ∣ s
  simpa only [Rat.num_natCast, Int.natAbs_natCast] using
    (OMA.CubicBernoulliCriterion284759.denominator (mul_pos np rp) (s:ℚ)).mpr result

private theorem odd_transfer {n e r : ℕ} (on : Odd n) (oe : Odd e) (big : 3≤e)
    (rn : r∣n) (hit : n*r ∣ ∑ i ∈ range n, i^(e-1)) :
    n^2*r ∣ ∑ i ∈ Icc 1 (n-1), i^e := by
  have ico : Icc 1 (n-1) = Ico 1 n := by ext i; simp; omega
  rw [ico]
  rw [← OMA.PowerSumRegular284760.ico_range (f:=fun i:ℕ=>i^(e-1)) on.pos
    (zero_pow (by omega : e-1≠0))] at hit
  have eq := OMA.PowerSumRegular284760.reflect3 on oe big
  have congr : (2*(∑ i ∈ Ico 1 n, i^e)) ≡
      (n*e*(∑ i ∈ Ico 1 n, i^(e-1))) [MOD n^3] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact eq
  have dn : n^2*r ∣ n^3 := by
    rw [show n^3=n^2*n from pow_succ n 2]
    exact Nat.mul_dvd_mul_left (n^2) rn
  have rhs : n^2*r ∣ n*e*(∑ i ∈ Ico 1 n, i^(e-1)) := by
    obtain ⟨u,hu⟩ := hit
    exact ⟨e*u,by rw [hu]; ring⟩
  have dz := (congr.of_dvd dn).trans (Nat.modEq_zero_iff_dvd.mpr rhs)
  have cp := Nat.coprime_two_right.mpr on
  have cr := Nat.Coprime.of_dvd_left rn cp
  exact (cp.pow_left 2 |>.mul_left cr).dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp dz)

theorem cubic {n : ℕ} (on : Odd n) (big : 7≤n)
    (hit : radical n ∣ (bernoulli (n-3)).num.natAbs) :
    n^2 * radical n ∣ ∑ i ∈ Icc 1 (n-1), i^(n-2) := by
  have ⟨a,ha⟩ := on
  have e : Odd (n-2) := ⟨a-1,by omega⟩
  apply odd_transfer on e (by omega) (Nat.prod_primeFactors_dvd _)
  have ev : Even (n-5) := ⟨a-2,by omega⟩
  have form : n-5+2=n-3 := by omega
  have plus : n-5+3=n-2 := by omega
  have cp : n.Coprime (n-5+3) := plus ▸ (Nat.coprime_self_sub_right (by omega)).mpr
    (Nat.coprime_two_right.mpr on)
  simpa only [radical,form,show n-2-1=n-3 by omega] using even_sum on ev (by omega) cp (form ▸ hit)

theorem half_even {n : ℕ} (res : n%4=1) (big : 9≤n)
    (hit : radical n ∣ (bernoulli ((n-1)/2)).num.natAbs) :
    n * radical n ∣ ∑ i ∈ Icc 1 (n-1), i^((n-1)/2) := by
  have on : Odd n := ⟨n/2,by omega⟩
  let b := (n-1)/2-2
  have form : b+2=(n-1)/2 := by dsimp [b]; omega
  have bp : 0<b := by dsimp [b]; omega
  have ev : Even b := ⟨n/4-1,by dsimp [b]; omega⟩
  have cp : n.Coprime (b+3) := by
    apply Nat.coprime_of_dvd
    intro p hp pn pd
    have dd := Nat.dvd_sub (dvd_mul_of_dvd_right pd 2) pn
    have diff : 2*(b+3)-n=1 := by dsimp [b]; omega
    exact hp.not_dvd_one (diff ▸ dd)
  have h := even_sum on ev bp cp (form ▸ hit)
  rw [form] at h
  rw [show Icc 1 (n-1)=Ico 1 n by ext i;simp;omega,
    OMA.PowerSumRegular284760.ico_range (f:=fun i:ℕ=>i^((n-1)/2)) on.pos (zero_pow (by omega))]
  exact h

theorem half_odd {n : ℕ} (res : n%4=3) (big : 11≤n)
    (hit : radical n ∣ (bernoulli ((n-3)/2)).num.natAbs) :
    n^2 * radical n ∣ ∑ i ∈ Icc 1 (n-1), i^((n-1)/2) := by
  have on : Odd n := ⟨n/2,by omega⟩
  let e := (n-1)/2
  let b := e-3
  have oe : Odd e := ⟨n/4,by dsimp [e]; omega⟩
  have bp : 0<b := by dsimp [b,e]; omega
  have ev : Even b := ⟨n/4-1,by dsimp [b,e]; omega⟩
  have form : b+2=(n-3)/2 := by dsimp [b,e]; omega
  have cp : n.Coprime (b+3) := by
    apply Nat.coprime_of_dvd
    intro p hp pn pd
    have dd := Nat.dvd_sub pn (dvd_mul_of_dvd_right pd 2)
    have diff : n-2*(b+3)=1 := by dsimp [b,e]; omega
    exact hp.not_dvd_one (diff ▸ dd)
  apply odd_transfer on oe (by dsimp [e]; omega) (Nat.prod_primeFactors_dvd _)
  simpa only [radical, show e-1=b+2 by dsimp [b,e]; omega] using even_sum on ev bp cp (form ▸ hit)

#print axioms cubic
#print axioms half_even
#print axioms half_odd
end OMA.WholeSupportMestrovic

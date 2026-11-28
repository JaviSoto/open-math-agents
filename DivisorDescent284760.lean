import PrimePowerMestrovicOriginal

/-! A congruence transferring quartic divisibility to an arbitrary divisor. -/
namespace OMA.DivisorDescent284760
open Nat Finset

private theorem room {p a : ℕ} (large : 7 ≤ p) (positive : 0 < a) :
    2 * a + 4 ≤ p^a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases az : a=0
    · subst a; simpa using (show 6≤p by omega)
    have bound := ih (by omega)
    rw [pow_succ]
    have step := Nat.mul_le_mul bound large
    omega

/-- The order used in the transfer is twice the multiplicity in the smaller
divisor. Therefore even a divisor with repeated factors can sometimes be used. -/
theorem descend_using
    (changeIndex : ∀ {p v e t : ℕ}, p.Prime → 7≤p → 0<v → 2<e → 2<t →
      v<e → v<t → Even e → Even t → ¬p∣e → ¬p∣e+1 → ¬p∣t+1 → ¬p-1∣t →
      e≡t [MOD (p^v).totient] → p^v∣(bernoulli e).num.natAbs → p^v∣(bernoulli t).num.natAbs)
    {n h : ℕ} (hh : 1<h) (hn : h∣n) (nn : 1<n)
    (compat : ∀ p : ℕ, p.Prime → p∣h → n≡h [MOD (p^(2*h.factorization p)).totient])
    (bad : n^4∣∑i∈Ico 1 n,i^(n-2)) : h^4∣∑i∈Ico 1 h,i^(h-2) := by
  obtain ⟨on,num⟩ := (OMA.QuarticAll284760.all_iff (by omega)).mp bad
  have oh := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr on).of_dvd_right hn)
  have order := Nat.le_of_dvd on.pos hn
  apply (OMA.QuarticAll284760.all_iff (by omega)).mpr
  refine ⟨oh,?_⟩
  by_cases numzero : (bernoulli (h-3)).num.natAbs=0
  · rw [numzero]; exact dvd_zero _
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ (by omega)) numzero).mp
  intro p hp
  simp only [Nat.factorization_pow,Finsupp.nsmul_apply,smul_eq_mul]
  by_cases az : h.factorization p=0
  · simp [az]
  have ph := (hp.dvd_iff_one_le_factorization (by omega : h≠0)).mpr (by omega)
  have pn := ph.trans hn
  have nr : ¬p-1∣n-3 := fun r => OMA.PowerSum284760.local_obstruction on hp pn r
    ((pow_dvd_pow n (by decide : 2≤4)).trans bad)
  have large : 7≤p := by
    by_contra! small
    have op := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr on).of_dvd_right pn)
    obtain ⟨j,hj⟩ := op
    obtain ⟨k,hk⟩ := on
    have := hp.two_le
    have cases : p=3 ∨ p=5 := by omega
    rcases cases with rfl|rfl
    · omega
    · have other := OMA.DoubleBernoulli284760.not_two hp (by decide) (show Odd n from ⟨k,hk⟩) pn bad
      omega
  have ap : 0<h.factorization p := by omega
  have pd := (hp.pow_dvd_iff_le_factorization (by omega : h≠0)).mpr (le_rfl : h.factorization p≤_)
  have big := (room large ap).trans (Nat.le_of_dvd (by omega : 0<h) pd)
  have ev (x : ℕ) (ox : Odd x) (xl : 3≤x) : Even (x-3) := by
    obtain ⟨j,hj⟩ := ox
    exact ⟨j-1,by omega⟩
  have nondiv (x j : ℕ) (px : p∣x) (pos : 0<j) (lt : j<p) (bound : j≤x) : ¬p∣x-j := by
    intro d
    have z : p∣j := (Nat.dvd_add_left d).mp (by rwa [Nat.add_sub_of_le bound])
    exact (not_le.mpr lt) (Nat.le_of_dvd pos z)
  have eqn := Nat.ModEq.sub_right (by omega : 3≤n) (by omega : 3≤h) (compat p hp ph)
  have smallmod : p-1∣(p^(2*h.factorization p)).totient := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2*h.factorization p≠0)
    rw [hj,Nat.totient_prime_pow_succ hp]
    exact dvd_mul_left ..
  have nt : ¬p-1∣h-3 := by
    intro d
    apply nr
    exact Nat.modEq_zero_iff_dvd.mp ((eqn.of_dvd smallmod).trans (Nat.modEq_zero_iff_dvd.mpr d))
  have sq : p^(2*h.factorization p)∣(bernoulli (n-3)).num.natAbs := by
    rw [mul_comm 2, pow_mul]
    exact (pow_dvd_pow_of_dvd (pd.trans hn) 2).trans num
  apply (hp.pow_dvd_iff_le_factorization numzero).mp
  apply changeIndex hp large (by omega) (by omega) (by omega) (by omega) (by omega)
    (ev n on (by omega)) (ev h oh (by omega)) (nondiv n 3 pn (by decide) (by omega) (by omega)) _ _ nt eqn sq
  · rw [show n-3+1=n-2 by omega]
    exact nondiv n 2 pn (by decide) (by omega) (by omega)
  · rw [show h-3+1=h-2 by omega]
    exact nondiv h 2 ph (by decide) (by omega) (by omega)

/-- An original quartic solution transfers to every divisor whose local
Bernoulli index compat to order twice the corresponding prime exponent. -/
theorem descend {n h : ℕ} (hh : 1<h) (hn : h∣n) (nn : 1<n)
    (compat : ∀ p : ℕ, p.Prime → p∣h → n≡h [MOD (p^(2*h.factorization p)).totient])
    (bad : n^4∣∑i∈Ico 1 n,i^(n-2)) : h^4∣∑i∈Ico 1 h,i^(h-2) :=
  descend_using (fun hp big => OMA.PrimePowerMestrovic.transfer hp (by omega)) hh hn nn compat bad

/-- With squarefree smaller divisor, only the congruences modulo p−1 remain. -/
theorem squarefree {n h : ℕ} (hh : 1<h) (hn : h∣n) (nn : 1<n) (hsq : Squarefree h)
    (compat : ∀ p : ℕ, p.Prime → p∣h → n≡h [MOD p-1])
    (bad : n^4∣∑i∈Ico 1 n,i^(n-2)) : h^4∣∑i∈Ico 1 h,i^(h-2) := by
  apply descend hh hn nn _ bad
  intro p hp ph
  rw [Nat.factorization_eq_one_of_squarefree hsq hp ph, Nat.mul_one, Nat.totient_prime_pow_succ hp, pow_one]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_self_sub_right hp.one_le).mpr (by simp))).mp
  exact ⟨(Nat.modEq_zero_iff_dvd.mpr (ph.trans hn)).trans (Nat.modEq_zero_iff_dvd.mpr ph).symm,compat p hp ph⟩

#print axioms descend
#print axioms squarefree

/-- A period for the obstruction at the original integer h. -/
def period (h : ℕ) : ℕ :=
  Nat.lcm h (h.primeFactors.lcm fun p => (p^(2*h.factorization p)).totient)

/-- Every failed quartic input excludes a full explicit congruence class. -/
theorem progression {n h : ℕ} (hh : 1<h) (nn : 1<n) (same : n≡h [MOD period h])
    (failed : ¬h^4∣∑i∈Ico 1 h,i^(h-2)) : ¬n^4∣∑i∈Ico 1 n,i^(n-2) := by
  have divides := same.of_dvd (Nat.dvd_lcm_left h _)
  have hn := Nat.modEq_zero_iff_dvd.mp (divides.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl h)))
  apply mt (descend hh hn nn _) failed
  intro p hp ph
  have localPeriod : (p^(2*h.factorization p)).totient ∣
      h.primeFactors.lcm (fun q => (q^(2*h.factorization q)).totient) :=
    Finset.dvd_lcm (hp.mem_primeFactors ph (by omega))
  exact same.of_dvd (localPeriod.trans (Nat.dvd_lcm_right h _))

#print axioms progression
end OMA.DivisorDescent284760

import Mathlib

namespace OMA.PrimeCompleteWindows

open Finset

/-- The same predicate as in the two official A398139/A398140 statements. -/
def PC (N : ℕ) : Prop := ∀ p q : ℕ, p.Prime → q.Prime → q < p → p ∣ N → q ∣ N

/-- Two initial segments of the ordered primes are comparable. -/
theorem nested {a b : ℕ} (ha : 0<a) (hb : 0<b) (A : PC a) (B : PC b) :
    a.primeFactors ⊆ b.primeFactors ∨ b.primeFactors ⊆ a.primeFactors := by
  by_contra! h
  obtain ⟨p,hpa,hpb⟩ := Finset.not_subset.mp h.1
  obtain ⟨q,hqb,hqa⟩ := Finset.not_subset.mp h.2
  rw [Nat.mem_primeFactors_of_ne_zero ha.ne'] at hpa hqa
  rw [Nat.mem_primeFactors_of_ne_zero hb.ne'] at hqb hpb
  rcases lt_trichotomy p q with hpq|hpq|hpq
  · exact hpb ⟨hpa.1,B q p hqb.1 hpa.1 hpq hqb.2⟩
  · exact hpb (hpq ▸ hqb)
  · exact hqa ⟨hqb.1,A p q hpa.1 hqb.1 hpq hpa.2⟩

private def rootPart (S : Finset ℕ) (d n : ℕ) :=
  ∏ p ∈ S, p^(n.factorization p / d)

private def digit {d : ℕ} (hd : 0<d) (n p : ℕ) : Fin d :=
  ⟨n.factorization p % d, Nat.mod_lt _ hd⟩

private theorem decode {S : Finset ℕ} {d n : ℕ} (hd : 0<d) (hn : n≠0)
    (hs : n.primeFactors⊆S) :
    n = rootPart S d n ^ d * ∏ p : S, (p:ℕ)^((digit hd n p : Fin d):ℕ) := by
  calc
    n = _ := Nat.prod_primeFactors_pow_factorization hn
    _ = ∏ p ∈ S, p ^ n.factorization p := by
      refine prod_subset hs fun p _ hp => ?_
      have hh : n.factorization p=0 := Finsupp.notMem_support_iff.mp hp
      simp [hh]
    _ = _ := by
      rw [rootPart,←Finset.prod_pow,
        Finset.prod_coe_sort S (fun p : ℕ => p ^ ((digit hd n p : Fin d):ℕ)),←prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      dsimp [digit]
      rw [← pow_mul, ← pow_add, Nat.div_add_mod']

private theorem code_cost {d B w : ℕ} (hd : 0<d) (hw : 0<w) (hB : w≤B^d) :
    d^w.primeFactors.card ≤ d^(d^d)*B := by
  let S := w.primeFactors
  let low := S.filter (· < d^d)
  let high := S.filter (fun p => ¬ p < d^d)
  have lowBound : low.card ≤ d^d := by
    simpa using Finset.card_le_card (show low⊆range (d^d) from
      fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  have expBound : (d^high.card)^d ≤ B^d := by
    calc
      (d^high.card)^d = ∏ _p ∈ high, d^d := by simp [←pow_mul,Nat.mul_comm]
      _ ≤ ∏ p ∈ high, p := Finset.prod_le_prod' fun p hp => Nat.le_of_not_lt (mem_filter.mp hp).2
      _ ≤ w := Nat.le_of_dvd hw <| dvd_trans
        (Finset.prod_dvd_prod_of_subset high S id (filter_subset _ _)) w.prod_primeFactors_dvd
      _ ≤ B^d := hB
  have highBound : d^high.card ≤ B := (Nat.pow_le_pow_iff_left hd.ne').mp expBound
  have split : low.card + high.card = S.card := card_filter_add_card_filter_not ..
  change d^S.card ≤ _
  rw [←split,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hd lowBound) highBound

/-- Every positive prime-complete integer in the given finite set is at most B^d.
All of them together admit at most (B+1)·B·d^(d^d) possibilities, regardless of rank. -/
theorem count {A : Finset ℕ} {d B : ℕ} (hd : 0<d)
    (valid : ∀ n∈A, 0<n ∧ n≤B^d ∧ PC n) :
    A.card ≤ (B+1)*(d^(d^d)*B) := by
  classical
  by_cases nonempty : A.Nonempty
  · obtain ⟨w,hw,hmax⟩ := A.exists_max_image (fun n => n.primeFactors.card) nonempty
    obtain ⟨hpos,hsize,hpc⟩ := valid w hw
    let S := w.primeFactors
    have hs (n : A) : (n:ℕ).primeFactors ⊆ S := by
      have hn := valid n n.property
      rcases nested hn.1 hpos hn.2.2 hpc with h|h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hmax n n.property)).ge
    have bound (n : A) : rootPart S d n ≤ B := by
      obtain ⟨hn,hBn,_⟩ := valid n n.property
      apply (Nat.pow_le_pow_iff_left hd.ne').mp
      have dec := decode hd hn.ne' (hs n)
      have zpos : 0 < ∏ p : S, (p:ℕ)^((digit hd n p : Fin d):ℕ) :=
        Finset.prod_pos fun p _ => pow_pos (Nat.pos_of_mem_primeFactors p.property) _
      nlinarith
    let code (n : A) : Fin (B+1) × (S → Fin d) :=
      (⟨rootPart S d n, Nat.lt_succ_of_le (bound n)⟩, fun p => digit hd n p)
    have inj : Function.Injective code := by
      intro n m h
      have h₁ : rootPart S d n = rootPart S d m := congrArg (fun z => z.1.val) h
      have h₂ : (fun p : S => digit hd n p.val) = (fun p : S => digit hd m p.val) :=
        congrArg Prod.snd h
      apply Subtype.ext
      rw [decode hd (valid n n.property).1.ne' (hs n),
          decode hd (valid m m.property).1.ne' (hs m),h₁]
      congr 1
      apply Finset.prod_congr rfl
      intro p _
      rw [show digit hd (n:ℕ) p.val = digit hd (m:ℕ) p.val from congrFun h₂ p]
    have num := Fintype.card_le_of_injective code inj
    simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun] at num
    exact num.trans (Nat.mul_le_mul_left _ (code_cost hd hpos hsize))
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

private theorem interval_count {A : Finset ℕ} {d B : ℕ} (hd : 0<d)
    (f : ℕ → ℕ) (mono : StrictMono f) (v : ∀ m∈A, 0<f m ∧ f m≤B^d ∧ PC (f m)) :
    A.card ≤ (B+1)*(d^(d^d)*B) := by
  have image_bound := count (A := A.image f) hd (by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hn
    exact v m hm)
  simpa only [Finset.card_image_of_injective _ mono.injective] using image_bound

/-- A398139: the number of starts m with m+2 ≤ B^t grows at most quadratically in B,
for every fixed positive t. No maximum prime or prime-support size is assumed. -/
theorem three {A : Finset ℕ} {t B : ℕ} (ht : 0<t)
    (valid : ∀ m ∈ A, 0 < m ∧ m+2 ≤ B^t ∧ PC (m*(m+1)*(m+2))) :
    A.card ≤ (B+1)*((t*3)^((t*3)^(t*3))*B) := by
  apply interval_count (d := t*3) (by omega) (fun m => m*(m+1)*(m+2))
  · apply strictMono_nat_of_lt_succ
    intro n
    nlinarith [sq_nonneg n]
  · intro m hm
    obtain ⟨pos,limit,pc⟩ := valid m hm
    refine ⟨by positivity,?_,pc⟩
    calc
      _ ≤ (B^t)*(B^t)*(B^t) := by gcongr <;> omega
      _ = B^(t*3) := by rw [pow_mul]; ring

/-- A398140, with the same encoder and no additional prime hypotheses. -/
theorem four {A : Finset ℕ} {t B : ℕ} (ht : 0<t)
    (valid : ∀ m ∈ A, 0 < m ∧ m+3 ≤ B^t ∧ PC (m*(m+1)*(m+2)*(m+3))) :
    A.card ≤ (B+1)*((t*4)^((t*4)^(t*4))*B) := by
  apply interval_count (d := t*4) (by omega) (fun m => m*(m+1)*(m+2)*(m+3))
  · apply strictMono_nat_of_lt_succ
    intro n
    nlinarith [sq_nonneg n]
  · intro m hm
    obtain ⟨pos,limit,pc⟩ := valid m hm
    refine ⟨by positivity,?_,pc⟩
    calc
      _ ≤ (B^t)*(B^t)*(B^t)*(B^t) := by gcongr <;> omega
      _ = B^(t*4) := by rw [pow_mul]; ring

end OMA.PrimeCompleteWindows

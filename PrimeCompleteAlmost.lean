import PrimeCompleteWindows

namespace OMA.PrimeCompleteWindows

open Finset

/-- At most three prime factors, counted with multiplicity; padding with 1 includes 1 itself. -/
def AlmostThree (u : ℕ) : Prop :=
  ∃ a b c : ℕ, (a=1 ∨ a.Prime) ∧ (b=1 ∨ b.Prime) ∧ (c=1 ∨ c.Prime) ∧ u=a*b*c

theorem primorial_dvd_of_prime {p N : ℕ} (hn : 0 < N) (pc : PC N) (hp : p.Prime)
    (dv : p∣N) : primorial p ∣ N := by
  apply dvd_trans _ N.prod_primeFactors_dvd
  apply Finset.prod_dvd_prod_of_subset p.primesLE N.primeFactors id
  intro q hq
  obtain ⟨bound,prime⟩ := Nat.mem_primesLE.mp hq
  refine (Nat.mem_primeFactors_of_ne_zero hn.ne').mpr ⟨prime,?_⟩
  rcases eq_or_lt_of_le bound with rfl|lt
  · exact dv
  · exact pc p q hp prime lt dv

theorem double_primorial_large (a : ℕ) (ha : 0<a) :
    primorial a * a ≤ primorial (2*a) := by
  obtain ⟨p,hp,ap,p2⟩ := Nat.exists_prime_lt_and_le_two_mul a ha.ne'
  let S := (Ico (a+1) (a+a+1)).filter Nat.Prime
  have hin : p ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hp⟩
  have pos : 0 < ∏ i ∈ S, i := prod_pos fun i hi => (mem_filter.mp hi).2.pos
  have bound : p ≤ ∏ i ∈ S, i := Nat.le_of_dvd pos (dvd_prod_of_mem id hin)
  rw [two_mul,primorial_add]
  exact Nat.mul_le_mul_left _ (ap.le.trans bound)

private theorem primorial_twelve {m : ℕ} (hm : 128 ≤ m) : (m+3)^12 < primorial m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m<8192
    · calc
        (m+3)^12 ≤ 8195^12 := Nat.pow_le_pow_left (by omega) _
        _ < primorial 128 := by decide +kernel
        _ ≤ primorial m := primorial_mono hm
    · let a := m/2
      have ha : 4096 ≤ a := by dsimp [a]; omega
      have prev := ih a (by dsimp [a]; omega) (by omega)
      have le : m+3 ≤ 2*(a+3) := by dsimp [a]; omega
      calc
        (m+3)^12 ≤ (2*(a+3))^12 := Nat.pow_le_pow_left le _
        _ = (a+3)^12*4096 := by ring
        _ < primorial a * 4096 := by omega
        _ ≤ primorial a * a := Nat.mul_le_mul_left _ ha
        _ ≤ primorial (2*a) := double_primorial_large a (by omega)
        _ ≤ primorial m := primorial_mono (by dsimp [a]; omega)

private theorem finite_cut : ∀ p : Fin 128, p.val.Prime → 53 < p.val →
    (p.val^3+3)^4 < primorial p.val := by decide +kernel

/-- A prime dividing a prime-complete N ≤ (p³+3)⁴ cannot exceed 53. -/
theorem prime_cut {p N : ℕ} (hn : 0 < N) (pc : PC N) (hp : p.Prime)
    (dv : p∣N) (size : N ≤ (p^3+3)^4) : p ≤ 53 := by
  by_contra! h
  have bound := (Nat.le_of_dvd hn (primorial_dvd_of_prime hn pc hp dv)).trans size
  by_cases small : p<128
  · exact (finite_cut ⟨p,small⟩ hp h).not_ge bound
  · have e : p^3+3 ≤ (p+3)^3 := by nlinarith [sq_nonneg p]
    have z := Nat.pow_le_pow_left e 4
    rw [←pow_mul] at z
    exact (primorial_twelve (by omega : 128≤p)).not_ge (bound.trans z)

private def atom (a : ℕ) := a=1 ∨ a.Prime

private theorem order_factors {u : ℕ} (h : AlmostThree u) :
    ∃ a b c : ℕ, atom a ∧ atom b ∧ atom c ∧ a≤c ∧ b≤c ∧ u=a*b*c := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := h
  by_cases ac : a≤c
  · by_cases bc : b≤c
    · exact ⟨a,b,c,ha,hb,hc,ac,bc,rfl⟩
    · exact ⟨a,c,b,ha,hc,hb,by omega,by omega,by ring⟩
  · by_cases ab : a≤b
    · exact ⟨a,c,b,ha,hc,hb,ab,by omega,by ring⟩
    · exact ⟨b,c,a,hb,hc,ha,by omega,by omega,by ring⟩

private def bases : List ℕ := [1,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]

private theorem in_bases {a : ℕ} (pa : atom a) (la : a≤53) : a∈bases := by
  have test : ∀ v : Fin 54, v.val=1 ∨ v.val.Prime → v.val∈bases := by decide +kernel
  exact test ⟨a,by omega⟩ pa

/-- A fixed list of witnesses (missing prime, larger dividing prime). They are used only
after a small-prime primorial test. The two finite checks below establish coverage. -/
private def gaps : List (ℕ × ℕ) := [
  (13,19),(11,13),(17,19),(11,23),(19,31),(13,29),(17,47),(13,17),(11,29),
  (17,37),(13,43),(13,269),(17,787),(17,23),(17,29),(11,31),(7,37),(13,37),
  (19,43),(17,61),(17,157),(19,179),(19,347),(13,383),(13,541),(11,19),
  (19,29),(7,31),(11,37),(11,41),(29,41),(11,53),(13,59),(19,59),(13,61),
  (19,67),(11,71),(17,73),(23,73),(17,79),(13,83),(17,89),(13,97),(13,101),
  (11,127),(19,137),(17,167),(23,191),(17,197),(23,347),(19,439),(19,443)]

private def gap (N : ℕ) (w : ℕ × ℕ) : Bool := N%w.2==0 && !(N%w.1==0)

private theorem no_gap {N : ℕ} (pc : PC N) : gaps.any (gap N) = false := by
  have prime : ∀ w∈gaps, Nat.Prime w.1 ∧ Nat.Prime w.2 ∧ w.1<w.2 := by decide +kernel
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨w,hw,yes⟩ := List.any_eq_true.mp h
  obtain ⟨hq,hp,lt⟩ := prime w hw
  simp only [gap,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',beq_eq_false_iff_ne] at yes
  exact yes.2 (Nat.mod_eq_zero_of_dvd (pc _ _ hp hq lt (Nat.dvd_of_mod_eq_zero yes.1)))

private def verify (k bound : ℕ) (f : ℕ → ℕ) : Bool :=
  bases.all fun c => bases.all fun a => bases.all fun b =>
    decide (c<a ∨ c<b) || (List.range k).all fun i =>
      let m := a*b*c-i
      decide (m≤bound) || !(f m % primorial c == 0) || gaps.any (gap (f m))

private theorem verified_three : verify 3 440 (fun m => m*(m+1)*(m+2)) = true := by decide +kernel
private theorem verified_four : verify 4 63 (fun m => m*(m+1)*(m+2)*(m+3)) = true := by decide +kernel

private theorem transfer {k bound m i : ℕ} (f : ℕ → ℕ) (pc : PC (f m)) (pos : 0 < f m)
    (size : f m ≤ (m+3)^4) (part : m+i ∣ f m) (hi : i<k)
    (factor : AlmostThree (m+i)) (cert : verify k bound f = true) : m ≤ bound := by
  obtain ⟨a,b,c,pa,pb,pc',ac,bc,eq⟩ := order_factors factor
  have low : m ≤ c^3 := by nlinarith [Nat.mul_le_mul (Nat.mul_le_mul ac bc) (le_refl c)]
  have dvd : c ∣ f m := dvd_trans (by rw [eq]; exact dvd_mul_left _ _) part
  have cap : c≤53 := by
    rcases pc' with one|prime
    · omega
    · exact prime_cut pos pc prime dvd (size.trans (Nat.pow_le_pow_left (by omega) _))
  have pr : primorial c ∣ f m := by
    rcases pc' with rfl|prime
    · simp
    · exact primorial_dvd_of_prime pos pc prime dvd
  obtain z := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert c
    (in_bases pc' cap)) a (in_bases pa (ac.trans cap))) b (in_bases pb (bc.trans cap))
  simp only [show ¬(c<a ∨ c<b) from by omega,decide_false,Bool.false_or] at z
  have hit := List.all_eq_true.mp z i (List.mem_range.mpr hi)
  have start : a*b*c-i=m := by omega
  simpa [start,Nat.mod_eq_zero_of_dvd pr,no_gap pc] using hit

theorem three_almost {m i : ℕ} (hm : 0 < m) (hi : i<3) (pc : PC (m*(m+1)*(m+2)))
    (factor : AlmostThree (m+i)) : m ≤ 440 := by
  apply transfer (m := m) (fun z => z*(z+1)*(z+2)) pc (by positivity)
    (by nlinarith [sq_nonneg m]) _ hi factor verified_three
  interval_cases i
  · exact ⟨(m+1)*(m+2),by ring⟩
  · exact ⟨m*(m+2),by ring⟩
  · exact ⟨m*(m+1),by ring⟩

theorem four_almost {m i : ℕ} (hm : 0 < m) (hi : i<4) (pc : PC (m*(m+1)*(m+2)*(m+3)))
    (factor : AlmostThree (m+i)) : m ≤ 63 := by
  apply transfer (m := m) (fun z => z*(z+1)*(z+2)*(z+3)) pc (by positivity)
    (by nlinarith [sq_nonneg m]) _ hi factor verified_four
  interval_cases i
  · exact ⟨(m+1)*(m+2)*(m+3),by ring⟩
  · exact ⟨m*(m+2)*(m+3),by ring⟩
  · exact ⟨m*(m+1)*(m+3),by ring⟩
  · exact ⟨m*(m+1)*(m+2),by ring⟩

end OMA.PrimeCompleteWindows

import BacherLocalHeight

/-! A prime-power test on the diagonal using only p terms, rather than p^a. -/
namespace OMA.BacherShortSum
open Nat Finset OMA.CubicBernoulliLocal284759 OMA.BacherExactOriginal
open private OMA.CubicBernoulliLocal284759.odd_prime_scaled from CubicBernoulliLocal284759
open private OMA.BacherExactOriginal.raw_value from BacherExactOriginal

private theorem scaled_factorial {p t : ℕ} [hp : Fact p.Prime] (big : 3≤p) (ht : 2≤t) :
    (p:ℚ)^(t-1) / ((t+1).factorial:ℕ) ∈ localRing p := by
  let s := padicValNat p (t+1).factorial
  have lt := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (by omega : t+1≠0)
  have sBound : s≤t-1 := by
    change (p-1)*s<t+1 at lt
    have := Nat.mul_le_mul_right s (show 2≤p-1 by omega)
    omega
  obtain ⟨u,hu⟩ := (show p^s∣(t+1).factorial from pow_padicValNat_dvd)
  have unit : ¬p∣u := by
    rintro ⟨v,hv⟩
    apply pow_succ_padicValNat_not_dvd (p:=p) (Nat.factorial_ne_zero (t+1))
    exact ⟨v,by change (t+1).factorial=p^(s+1)*v; rw [hu,hv]; ring⟩
  have upos : 0<u := by by_contra! h; rw [show u=0 by omega,mul_zero] at hu; exact Nat.factorial_ne_zero _ hu
  have cast : ((t+1).factorial:ℚ) = (p:ℚ)^s*u := by exact_mod_cast hu
  have split := Nat.sub_add_cancel sBound
  have eq : (p:ℚ)^(t-1) / ((t+1).factorial:ℕ) = (p:ℚ)^(t-1-s)*(u:ℚ)⁻¹ := by
    rw [cast,←split,pow_add]
    have pz : (p:ℚ)≠0 := by exact_mod_cast hp.out.ne_zero
    have uz : (u:ℚ)≠0 := by exact_mod_cast upos.ne'
    field_simp
    simp
  rw [eq]
  exact (localRing p).mul_mem ((localRing p).pow_mem (natCast_mem _ _) _) (inverse_mem unit)

private theorem falling_choose (b j : ℕ) :
    (b+3).choose (j+3)*(j+3).factorial =
       (b+3)*(b+2)*(b+1)*b.descFactorial j := by
  rw [mul_comm _ (j+3).factorial, ←Nat.descFactorial_eq_factorial_mul_choose]
  simp only [show b+3=b+2+1 by omega,show j+3=j+2+1 by omega,
    Nat.succ_descFactorial_succ]
  ring

/-- The full p-adic content of N-1 forces the complete one-block power
sum divided by p to agree with B_N modulo p^a. -/
theorem error {p a b : ℕ} [hp : Fact p.Prime] (big : 3≤p) (bp : 0<b)
    (ev : Even b) (diag : p^a∣b+1) :
    ((∑i∈range p,(i:ℚ)^(b+2))/(p:ℚ)^(a+1) - bernoulli (b+2)/(p:ℚ)^a) ∈ localRing p := by
  let F (i : ℕ) := bernoulli i*((b+3).choose i:ℚ)*(p:ℚ)^(b+3-i) /
    ((b+3)*(p:ℚ)^(a+1))
  obtain ⟨v,hv⟩ := diag
  have vb : (b:ℚ)+1 = (p:ℚ)^a*v := by exact_mod_cast hv
  have pz : (p:ℚ)≠0 := by exact_mod_cast hp.out.ne_zero
  have bz : (b:ℚ)+3≠0 := by positivity
  have early : (∑i∈range (b+1),F i) ∈ localRing p := by
    apply (localRing p).sum_mem
    intro i hi
    have ib := mem_range.mp hi
    let j := b-i
    have jd : b+3-i = j+3 := by dsimp [j]; omega
    have idx : (b+3).choose i = (b+3).choose (j+3) :=
      Nat.choose_symm_of_eq_add (by dsimp [j]; omega)
    have bin : (((b+3).choose i : ℕ) : ℚ)*((j+3).factorial:ℕ) =
        (b+3:ℚ)*(b+2)*(b+1)*(b.descFactorial j:ℕ) := by
      rw [idx]; exact_mod_cast falling_choose b j
    have facp : ((j+3).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have ident : F i = ((p:ℚ)*bernoulli i)*(v:ℚ)*(b+2)*(b.descFactorial j:ℕ)*
        ((p:ℚ)^(j+1)/((j+3).factorial:ℕ)) := by
      dsimp only [F]
      rw [jd]
      field_simp [pz,facp,bz]
      rw [vb] at bin
      linear_combination (norm := ring_nf) (bernoulli i*(p:ℚ)^(j+3))*bin
    rw [ident]
    refine (localRing p).mul_mem ((localRing p).mul_mem ((localRing p).mul_mem
      ((localRing p).mul_mem (OMA.CubicBernoulliLocal284759.odd_prime_scaled big i)
      (natCast_mem _ v)) ?_) (natCast_mem _ _)) ?_
    · exact_mod_cast natCast_mem (localRing p) (b+2)
    · exact scaled_factorial (t:=j+2) big (by omega)
  have odd : Odd (b+1) := by obtain ⟨i,hi⟩ := ev; exact ⟨i,by omega⟩
  have zero : F (b+1)=0 := by simp [F,bernoulli_eq_zero_of_odd odd (by omega)]
  have last : F (b+2)=bernoulli (b+2)/(p:ℚ)^a := by
    dsimp only [F]; rw [Nat.choose_succ_self_right,show b+3-(b+2)=1 by omega,pow_one]
    push_cast; field_simp [pz,bz]; ring
  have all : (∑i∈range (b+3),F i) = (∑i∈range p,(i:ℚ)^(b+2))/(p:ℚ)^(a+1) := by
    have faul := sum_range_pow p (b+2)
    rw [←Finset.sum_div] at faul
    push_cast at faul
    dsimp only [F]; rw [←Finset.sum_div]
    field_simp [pz,bz] at faul ⊢
    linear_combination -faul
  rw [sum_range_succ,sum_range_succ,zero,add_zero,last] at all
  rwa [←all,add_sub_cancel_right]

/-- At an original Bacher index N=b+2 with p^a dividing N-1, a single
complete row of only p residues tests divisibility of Q(N) by p^a. -/
theorem original {p a b : ℕ} (pp : p.Prime) (big : 3≤p) (ha : 0<a)
    (bp : 0<b) (ev : Even b) (diag : p^a∣b+1) :
    p^(a+1)∣∑i∈range p,i^(b+2) ↔ p^a∣value (b+1) := by
  let : Fact p.Prime := ⟨pp⟩
  let S : ℕ := ∑i∈range p,i^(b+2)
  let B := bernoulli (b+2)
  have loc (e : ℕ) (pos : 0<e) (q : ℚ) :
      p^e∣q.num.natAbs ↔ q/(p:ℚ)^e ∈ localRing p := by
    rw [OMA.CubicBernoulliCriterion284759.denominator (pow_pos pp.pos _) q,
      Nat.coprime_pow_left_iff pos, pp.coprime_iff_not_dvd]
    push_cast
    exact Rat.padicValuation_le_one_iff.symm
  have left : p^(a+1)∣S ↔ (S:ℚ)/(p:ℚ)^(a+1) ∈ localRing p := by
    simpa only [Rat.num_natCast,Int.natAbs_natCast] using loc (a+1) (by omega) (S:ℚ)
  have diff : (S:ℚ)/(p:ℚ)^(a+1) - B/(p:ℚ)^a ∈ localRing p := by
    dsimp [S,B];push_cast;exact error big bp ev diag
  rw [OMA.BacherExactOriginal.raw_value, Nat.dvd_gcd_iff, and_iff_right diag]
  change p^(a+1)∣S ↔ p^a∣B.num.natAbs
  rw [left,loc a ha]
  constructor
  · intro h; simpa only [sub_sub_cancel] using (localRing p).sub_mem h diff
  · intro h; simpa only [sub_add_cancel] using (localRing p).add_mem diff h

#print axioms original

end OMA.BacherShortSum

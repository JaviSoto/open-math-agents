import PrimeCompleteWindows

namespace OMA.PrimeCompleteWindows.Saturation

open Finset

private theorem product_congruence (Q : Finset ℕ) (primes : ∀ p ∈ Q, Nat.Prime p)
    {a b : ℕ} (h : ∀ p ∈ Q, a ≡ b [MOD p]) : a ≡ b [MOD ∏ p ∈ Q,p] := by
  induction Q using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert p S hp ih =>
    have cop : p.Coprime (∏ q ∈ S,q) := Nat.Coprime.prod_right (fun q hq =>
      (Nat.coprime_primes (primes p (mem_insert_self ..))
        (primes q (mem_insert_of_mem hq))).mpr (by rintro rfl; exact hp hq))
    rw [prod_insert hp,← Nat.modEq_and_modEq_iff_modEq_mul cop]
    exact ⟨h p (mem_insert_self ..), ih (fun q hq => primes q (mem_insert_of_mem hq))
      (fun q hq => h q (mem_insert_of_mem hq))⟩

/-- A single exponent record governs every prime. There is one independent
window position per prime and one quotient for the positive integer counted. -/
theorem count {k X : ℕ} {E : Type*} [Fintype E]
    (Q A : Finset ℕ) (primes : ∀ p ∈ Q, Nat.Prime p)
    (bounded : ∀ a ∈ A, a ≤ X)
    (residue : E → (p : Q) → Fin k → ℕ)
    (window : ∀ a ∈ A, ∃ e : E, ∀ p : Q,
      ∃ i : Fin k, a % (p:ℕ) = residue e p i) :
    A.card ≤ (X/(∏ p ∈ Q,p)+1)*Fintype.card E*k^Q.card := by
  classical
  let M := ∏ p ∈ Q,p
  choose e he using fun a : A => window a a.property
  choose i hi using he
  let code (a : A) : (Fin (X/M+1) × E) × (Q → Fin k) :=
    ((⟨a.val/M,Nat.lt_succ_of_le (Nat.div_le_div_right (bounded a a.property))⟩,e a),i a)
  have inj : Function.Injective code := by
    intro a b eq
    have quot : a.val/M=b.val/M := congrArg (fun t => t.1.1.val) eq
    have exps : e a=e b := congrArg (fun t => t.1.2) eq
    have pos : i a=i b := congrArg Prod.snd eq
    have rem : a.val%M=b.val%M := product_congruence Q primes fun p hp => by
      change a.val%p=b.val%p
      rw [hi a ⟨p,hp⟩,hi b ⟨p,hp⟩,exps,pos]
    apply Subtype.ext
    calc a.val = a.val%M + M*(a.val/M) := (Nat.mod_add_div ..).symm
         _ = b.val%M + M*(b.val/M) := by rw [quot,rem]
         _ = b.val := Nat.mod_add_div ..
  simpa [M,Fintype.card_fun] using Fintype.card_le_of_injective code inj

/-- Apply the code to the original window and an arbitrary quotient of products
of powers of the fixed bases. The witnesses m, u and v have no height bound. -/
theorem windows {k s L X : ℕ} (Q A : Finset ℕ) (base : Fin s → ℕ)
    (primes : ∀ p ∈ Q, Nat.Prime p) (unit : ∀ p ∈ Q, ∀ h, ¬ p ∣ base h)
    (period : ∀ p ∈ Q, p-1 ∣ L) (hL : 0 < L) (bounded : ∀ a ∈ A, a ≤ X)
    (wins : ∀ a ∈ A, ∃ (m : ℕ) (i : Fin k) (u v : Fin s → ℕ),
      a*(∏ h,base h ^ u h) = (m+i.val)*(∏ h,base h ^ v h) ∧
      ∀ p ∈ Q, p ∣ ∏ t ∈ range k,(m+t)) :
    A.card ≤ (X/(∏ p ∈ Q,p)+1)*(k*(L^s*L^s))*k^Q.card := by
  classical
  let E := Fin k × (Fin s → Fin L) × (Fin s → Fin L)
  let uv (p : Q) (w : Fin s → Fin L) : ZMod p.val :=
    ∏ h,(base h : ZMod p.val)^(w h).val
  let res (e : E) (p : Q) (j : Fin k) : ℕ :=
    ((((e.1.val : ℕ):ZMod p.val)-j.val)*uv p e.2.2*(uv p e.2.1)⁻¹).val
  have reduced (p : Q) (w : Fin s → ℕ) :
      ((∏ h,base h^w h : ℕ):ZMod p.val)=uv p (fun h => ⟨w h%L,Nat.mod_lt _ hL⟩) := by
    let _ : Fact p.val.Prime := ⟨primes p p.property⟩
    push_cast
    apply prod_congr rfl
    intro h _
    apply pow_eq_pow_mod
    obtain ⟨u,hu⟩ := period p p.property
    rw [hu,pow_mul,ZMod.pow_card_sub_one_eq_one (a := (base h:ZMod p.val))
      (fun z => unit p p.property h ((ZMod.natCast_eq_zero_iff ..).mp z)),one_pow]
  have box := count (k:=k) Q A primes bounded res (by
    intro a ha
    obtain ⟨m,i,u,v,rel,covers⟩ := wins a ha
    let reduce (w : Fin s → ℕ) (h : Fin s) : Fin L := ⟨w h%L,Nat.mod_lt _ hL⟩
    refine ⟨(i,reduce u,reduce v),?_⟩
    intro p
    let _ : Fact p.val.Prime := ⟨primes p p.property⟩
    obtain ⟨j,hj,hzero⟩ := ((primes p p.property).prime.dvd_finsetProd_iff
      (S := range k) (fun t : ℕ => m+t)).mp (covers p p.property)
    refine ⟨⟨j,mem_range.mp hj⟩,?_⟩
    have eq := congrArg (fun n : ℕ => (n:ZMod p.val)) rel
    simp only [Nat.cast_mul,Nat.cast_add,reduced] at eq
    have zero := (ZMod.natCast_eq_zero_iff ..).mpr hzero
    push_cast at zero
    have off : (m:ZMod p.val)+i.val=i.val-j := by linear_combination zero
    rw [off] at eq
    have non : uv p (reduce u) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun h _ => pow_ne_zero _ (fun z => unit p p.property h ((ZMod.natCast_eq_zero_iff ..).mp z)))
    rw [←ZMod.val_natCast]
    apply congrArg ZMod.val
    change (a:ZMod p.val)=_ * (uv p (reduce u))⁻¹
    exact (eq_mul_inv_iff_mul_eq₀ non).mpr eq)
  simpa [E,Fintype.card_fun] using box

end OMA.PrimeCompleteWindows.Saturation

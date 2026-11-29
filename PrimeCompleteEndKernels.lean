import PrimeCompleteAlmost

namespace OMA.PrimeCompleteWindows.EndKernels

private theorem square_sign {q : ℕ} [Fact q.Prime] (u : ℤ) :
    legendreSym q (u^2)=0 ∨ legendreSym q (u^2)=1 := by
  by_cases h : (u:ZMod q)=0
  · left
    apply (legendreSym.eq_zero_iff q _).2
    simp [h]
  · exact Or.inr (legendreSym.sq_one' q h)

private theorem signed {q : ℕ} [Fact q.Prime] (a u c : ℤ)
    (eq : (c:ZMod q)=(a:ZMod q)*(u:ZMod q)^2) :
    legendreSym q c=0 ∨ legendreSym q c=legendreSym q a := by
  have congr : legendreSym q c = legendreSym q (a*u^2) := by
    change quadraticChar (ZMod q) (c:ZMod q) = quadraticChar (ZMod q) ((a*u^2:ℤ):ZMod q)
    simp [eq]
  rw [congr,legendreSym.mul]
  rcases square_sign (q:=q) u with h|h <;> simp [h]

/-- A prime with either of these sign patterns cannot divide the quadruple
whose two endpoints have the indicated squarefree classes. -/
theorem absent {q m A B u v : ℕ} [hq : Fact q.Prime] (a : m=A*u^2) (b : m+3=B*v^2)
    (signs : (legendreSym q 3=1 ∧ legendreSym q (B:ℤ) = -1 ∧ legendreSym q (-(A:ℤ)) = -1) ∨
      (legendreSym q 3 = -1 ∧ legendreSym q 2 = -1 ∧ legendreSym q (B:ℤ)=1 ∧ legendreSym q (-(A:ℤ))=1)) :
    ¬q∣m*(m+1)*(m+2)*(m+3) := by
  intro hd
  have ca : (m:ZMod q)=(A:ZMod q)*(u:ZMod q)^2 := by exact_mod_cast congrArg (fun x : ℕ => (x:ZMod q)) a
  have cb : (m:ZMod q)+3=(B:ZMod q)*(v:ZMod q)^2 := by exact_mod_cast congrArg (fun x : ℕ => (x:ZMod q)) b
  have leftRow (t : ℕ) (h : q∣m+t) : legendreSym q (t:ℤ)=0 ∨ legendreSym q (t:ℤ)=legendreSym q (-(A:ℤ)) := by
    apply signed (-(A:ℤ)) u t
    have z := (ZMod.natCast_eq_zero_iff _ _).2 h
    push_cast at z ⊢
    linear_combination z-ca
  have rightRow (t s : ℕ) (ts : t+s=3) (h : q∣m+t) :
      legendreSym q (s:ℤ)=0 ∨ legendreSym q (s:ℤ)=legendreSym q (B:ℤ) := by
    apply signed (B:ℤ) v s
    have z := (ZMod.natCast_eq_zero_iff _ _).2 h
    have three := congrArg (fun x : ℕ => (x:ZMod q)) ts
    push_cast at z three ⊢
    linear_combination cb+three-z
  rcases hq.out.dvd_mul.mp hd with abc|h3
  · rcases hq.out.dvd_mul.mp abc with ab|h2
    · rcases hq.out.dvd_mul.mp ab with h0|h1
      · have := rightRow 0 3 rfl (by simpa using h0)
        norm_num at this
        rcases signs with ⟨_,_,_⟩|⟨_,_,_,_⟩ <;> omega
      · have h := leftRow 1 h1
        have hh := rightRow 1 2 rfl h1
        norm_num at h hh
        rcases signs with ⟨_,_,_⟩|⟨_,_,_,_⟩ <;> omega
    · have h := leftRow 2 h2
      have hh := rightRow 2 1 rfl h2
      norm_num at h hh
      rcases signs with ⟨_,_,_⟩|⟨_,_,_,_⟩ <;> omega
  · have h := leftRow 3 h3
    norm_num at h
    rcases signs with ⟨_,_,_⟩|⟨_,_,_,_⟩ <;> omega

/-- A single separating character applies to any ordered pair of positions;
it exists whenever the upper square class has a prime factor exceeding 3. -/
theorem any_absent {q m k i j A B u v : ℕ} [hp : Fact q.Prime]
    (hk : k≤4) (ij : i<j) (jk : j<k)
    (a : m+i=A*u^2) (b : m+j=B*v^2)
    (positiveTwo : legendreSym q 2=1) (positiveThree : legendreSym q 3=1)
    (lower : legendreSym q (-(A:ℤ)) = -1) (upper : legendreSym q (B:ℤ) = -1) :
    ¬q∣∏ t ∈ Finset.range k, (m+t) := by
  intro hd
  obtain ⟨t,ht,td⟩ := (hp.out.prime.dvd_finsetProd_iff (fun t => m+t)).mp hd
  have tk := Finset.mem_range.mp ht
  have zero := (ZMod.natCast_eq_zero_iff _ _).2 td
  have ca := congrArg (fun x:ℕ => (x:ZMod q)) a
  have cb := congrArg (fun x:ℕ => (x:ZMod q)) b
  push_cast at zero ca cb
  have values (s : ℕ) (hs : 0<s) (hs' : s≤3) : legendreSym q (s:ℤ)=1 := by
    interval_cases s <;> simp_all
  rcases lt_or_ge t j with hj|hj
  · let s := j-t
    have eq := congrArg (fun x:ℕ => (x:ZMod q)) (show s+t=j by dsimp [s]; omega)
    push_cast at eq
    have val := values s (by dsimp [s]; omega) (by dsimp [s]; omega)
    have h := signed (q:=q) (B:ℤ) v s (by push_cast; linear_combination cb+eq-zero)
    omega
  · let s := t-i
    have eq := congrArg (fun x:ℕ => (x:ZMod q)) (show s+i=t by dsimp [s]; omega)
    push_cast at eq
    have val := values s (by dsimp [s]; omega) (by dsimp [s]; omega)
    have h := signed (q:=q) (-(A:ℤ)) u s (by push_cast; linear_combination eq+zero-ca)
    omega

end OMA.PrimeCompleteWindows.EndKernels

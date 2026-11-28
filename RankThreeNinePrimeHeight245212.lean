import RankThreeNineTrueFace245212

/-! A polynomial bound on the moving prime r for the (11,101) support;
no exponential in the three exponent lengths occurs in the bound. -/
namespace OMA.RankThreeNineTrueFace245212
open OMA.Height245212 OMA.Smooth245212 OMA.PositiveBilinearGap245212
open scoped ArithmeticFunction.sigma

def I (a c : ℕ) := 9217*(c+1)*(110*a+99)-11253000
def J (b c : ℕ) := 9217*(c+1)*(10100*b+9999)-103323000
def K (c : ℕ) := 9217*(c+1)+1023000
def C (a b c : ℕ) : ℤ := OMA.RankThreeNinePole245212.gap (a+1) (b+1)*(c+1)-1136553000

private theorem igap {C : ℤ} {P Q I J K : ℕ}
    (pp : 0<P) (qp : 0<Q) (pos : 0<C*(P:ℤ)*Q-I*P-J*Q-K) :
    (P:ℚ)*Q≤(cost I J K:ℚ)*((C:ℚ)*P*Q-I*P-J*Q-K) := by
  have cp : 0≤C := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg P : (0:ℤ)≤P)) (Nat.cast_nonneg Q : (0:ℤ)≤Q)
    have a : (0:ℤ)≤I*P := by positivity
    have b : (0:ℤ)≤J*Q := by positivity
    omega
  lift C to ℕ using cp
  have hn : I*P+J*Q+K < C*P*Q := by exact_mod_cast (by linarith only [pos] :
    (I:ℤ)*P+J*Q+K < (C:ℤ)*P*Q)
  let G:=C*P*Q-(I*P+J*Q+K)
  have ge : C*P*Q=G+I*P+J*Q+K := by dsimp [G];omega
  have out:=gap (Z:=P) (P:=Q) (by dsimp [G];omega : 0<G) ge
  have gr : (G:ℚ)=(C:ℚ)*P*Q-I*P-J*Q-K := by
    dsimp [G];push_cast [Nat.cast_sub hn.le];ring
  have : (P:ℚ)*Q≤(cost I J K:ℚ)*G := by exact_mod_cast out
  rwa [gr] at this

private theorem iden {a b c : ℕ} (a6 : 6≤a) (bp : 0<b) (cp : 0<c) :
    delta a b c*(1000000*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1))*(11:ℚ)^a*(101:ℚ)^b =
      (C a b c:ℚ)*(11:ℚ)^a*(101:ℚ)^b-(I a c:ℚ)*(11:ℚ)^a-(J b c:ℚ)*(101:ℚ)^b-(K c:ℚ) := by
  have si : 11253000 ≤ 9217*(c+1)*(110*a+99) :=
    (by decide : 11253000 ≤ 9217*2*(110*6+99)).trans (Nat.mul_le_mul (by omega) (by omega))
  have sj : 103323000 ≤ 9217*(c+1)*(10100*b+9999) :=
    (by decide : 103323000 ≤ 9217*2*(10100*1+9999)).trans (Nat.mul_le_mul (by omega) (by omega))
  unfold delta
  rw [localX (by decide : 1<11),localX (by decide : 1<101),
    localY (by decide : 1<11),localY (by decide : 1<101)]
  unfold C OMA.RankThreeNinePole245212.gap I J K xr yr err den
  push_cast [Nat.cast_sub si,Nat.cast_sub sj]
  norm_num1
  field_simp
  ring

theorem prime_bound {r a b c : ℕ} (rp : r.Prime) (qr : 101<r) (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (hit : OeisA245212.a (512*11^a*101^b*r^c)=(σ 1 (512*11^a*101^b*r^c):ℤ)) :
    r-1≤40960000000*(a+1)*(b+1)*(c+1)*cost (I a c) (J b c) (K c) := by
  obtain ⟨positive,upper⟩:=interval rp qr ap bp cp hit
  have hr : (1:ℚ)≤r:=by exact_mod_cast rp.one_le
  have hrr : (0:ℚ)≤(r:ℚ)-1 := by linarith
  by_cases small : a≤5
  · have low:=short (b:=b) small cp
    have sm : r-1≤40960 := by
      have rat : (r:ℚ)-1≤40960 := by nlinarith only [mul_le_mul_of_nonneg_right low hrr,upper]
      exact_mod_cast (by simpa only [Nat.cast_sub rp.one_le,Nat.cast_one] using rat : ((r-1:ℕ):ℚ)≤40960)
    have co : 0<cost (I a c) (J b c) (K c) := by unfold cost;exact pow_pos (Nat.succ_pos _) _
    have z := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 40960≤40960000000 by decide) (show 1≤a+1 by omega)) (show 1≤b+1 by omega)) (show 1≤c+1 by omega)) co
    exact sm.trans (by simpa using z)
  · let l : ℚ := 1000000*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1)
    have id:=iden (by omega : 6≤a) bp cp
    have gi : 0 < (C a b c:ℤ)*(11^a:ℕ)*(101^b:ℕ)-(I a c:ℤ)*(11^a:ℕ)-(J b c:ℤ)*(101^b:ℕ)-(K c:ℤ) := by
      have pos : (0:ℚ)<delta a b c*(1000000*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1))*(11:ℚ)^a*(101:ℚ)^b := by positivity
      rw [id] at pos;exact_mod_cast pos
    have lo:=igap (by positivity) (by positivity) gi
    push_cast at lo
    rw [←id] at lo
    have hcancel : 1≤(cost (I a c) (J b c) (K c):ℚ)*delta a b c*l := by
      apply (mul_le_mul_iff_left₀ (show 0<(11:ℚ)^a*(101:ℚ)^b by positivity)).mp
      simpa only [l,one_mul,mul_assoc] using lo
    have hl : 0≤l:=by dsimp only [l];positivity
    have upper' := mul_le_mul_of_nonneg_left upper (mul_nonneg (Nat.cast_nonneg (cost (I a c) (J b c) (K c)) : (0:ℚ)≤_) hl)
    have lo':=mul_le_mul_of_nonneg_right hcancel hrr
    dsimp only [l] at upper' lo'
    have bound : (r:ℚ)-1≤40960000000*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1)*(cost (I a c) (J b c) (K c):ℚ) := by nlinarith only [upper',lo']
    exact_mod_cast (by simpa only [Nat.cast_sub rp.one_le,Nat.cast_one] using bound :
      ((r-1:ℕ):ℚ)≤40960000000*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1)*(cost (I a c) (J b c) (K c):ℚ))

#print axioms prime_bound
end OMA.RankThreeNineTrueFace245212

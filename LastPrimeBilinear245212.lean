import LastPrimeMoment245212

/-! The moving last prime has polynomial height when both coefficients
of the singly rounded prime-power terms are nonnegative. -/
namespace OMA.LastPrimeMoment245212
open OMA.Smooth245212 OMA.Height245212 OMA.PositiveBilinearGap245212

def f (p a : ℕ) := p*((p-1)*(a+1)-1)
def scale (p q a b c : ℕ) := (p-1)^2*(q-1)^2*(a+1)*(b+1)*(c+1)
def coefI (A S p q a c : ℕ) := A*(c+1)*f p a-S*(p-1)*(q-1)*p
def coefK (A S p q c : ℕ) := A*(c+1)+S*(p-1)*(q-1)

private theorem forms {p a : ℕ} (hp : 1<p) :
    X p (some a)*(((p:ℚ)-1)^2*((a:ℚ)+1)*(p:ℚ)^a)=(f p a:ℚ)*(p:ℚ)^a+1 ∧
    Y p (some a)*(((p:ℚ)-1)*((a:ℚ)+1)*(p:ℚ)^a)=(p:ℚ)*(p:ℚ)^a-1 := by
  have rr : (1:ℚ)<p:=by exact_mod_cast hp
  have pos : 0<(p-1)*(a+1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
  rw [localX hp,localY hp]
  unfold xr yr err den f
  push_cast [Nat.cast_sub pos,Nat.cast_sub hp.le]
  constructor
  all_goals field_simp [sub_ne_zero.mpr rr.ne'] <;> ring

private theorem polynomial {p q a b c A S H : ℕ} (pp : 1<p) (qp : 1<q)
    (i0 : S*(p-1)*(q-1)*p≤A*(c+1)*f p a)
    (j0 : S*(q-1)*(p-1)*q≤A*(c+1)*f q b) :
    ∃ C : ℤ, lastGap A S H p q a b c*(scale p q a b c:ℚ)*(p:ℚ)^a*(q:ℚ)^b =
      (C:ℚ)*(p:ℚ)^a*(q:ℚ)^b-(coefI A S p q a c:ℚ)*(p:ℚ)^a-
      (coefI A S q p b c:ℚ)*(q:ℚ)^b-(coefK A S p q c:ℚ) := by
  refine ⟨(H:ℤ)*(scale p q a b c:ℕ)-(A:ℤ)*(c+1)*(f p a)*(f q b)-(S:ℤ)*(p-1)*(q-1)*p*q,?_⟩
  obtain ⟨xp,yp⟩:=forms (a:=a) pp
  obtain ⟨xq,yq⟩:=forms (a:=b) qp
  have xx := congrArg₂ (· * ·) xp xq
  have yy := congrArg₂ (· * ·) yp yq
  unfold lastGap coefI coefK scale
  push_cast [Nat.cast_sub i0,Nat.cast_sub j0,Nat.cast_sub pp.le,Nat.cast_sub qp.le]
  have nt : (0:ℚ)<(c:ℚ)+1 := by positivity
  have clear {u v w l : ℚ} {t : ℚ} (t0 : t≠0) :
      (u-v-w/t)*(l*t)=u*l*t-v*l*t-w*l := by field_simp
  rw [clear nt.ne']
  linear_combination -((A:ℚ)*((c:ℚ)+1))*xx - (S:ℚ)*((p:ℚ)-1)*((q:ℚ)-1)*yy

private theorem integral_gap {C : ℤ} {P Q I J K : ℕ}
    (pos : 0<C*(P:ℤ)*Q-I*P-J*Q-K) :
    (P:ℚ)*Q≤(cost I J K:ℚ)*((C:ℚ)*P*Q-I*P-J*Q-K) := by
  have nh : 0≤C := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg P : (0:ℤ)≤P)) (Nat.cast_nonneg Q : (0:ℤ)≤Q)
    have a : (0:ℤ)≤I*P := by positivity
    have b : (0:ℤ)≤J*Q := by positivity
    omega
  lift C to ℕ using nh
  have bounds : I*P+J*Q+K<C*P*Q := by exact_mod_cast (by linarith only [pos] : (I:ℤ)*P+J*Q+K<(C:ℤ)*P*Q)
  let G:=C*P*Q-(I*P+J*Q+K)
  have eq : C*P*Q=G+I*P+J*Q+K := by dsimp [G];omega
  have gpos : 0<G:=by dsimp [G];omega
  have h:=gap gpos eq
  have gr : (G:ℚ)=(C:ℚ)*P*Q-I*P-J*Q-K:=by dsimp [G];push_cast [Nat.cast_sub bounds.le];ring
  have : (P:ℚ)*Q≤(cost I J K:ℚ)*G:=by exact_mod_cast h
  rwa [gr] at this

theorem prime_bound {p q r a b c A S H : ℕ} (pp : 1<p) (qp : 1<q) (rp : 1<r)
    (ap : 0<a) (bp : 0<b) (cp : 0<c) (wp : 0<A)
    (pSide : S*(p-1)*(q-1)*p≤A*(c+1)*f p a)
    (qSide : S*(q-1)*(p-1)*q≤A*(c+1)*f q b)
    (hit : (A:ℚ)*(X p (some a)*X q (some b)*X r (some c))+
      (S:ℚ)*(Y p (some a)*Y q (some b)*Y r (some c))=H) :
    r-1 ≤ (4*A+S)*scale p q a b c*cost (coefI A S p q a c) (coefI A S q p b c) (coefK A S p q c) := by
  obtain ⟨dg,du⟩:=interval pp qp rp ap bp cp wp hit
  obtain ⟨C,id⟩:=polynomial (H:=H) pp qp pSide qSide
  let I:=coefI A S p q a c
  let J:=coefI A S q p b c
  let K:=coefK A S p q c
  let L:=scale p q a b c
  let D:=lastGap A S H p q a b c
  change D*(L:ℚ)*(p:ℚ)^a*(q:ℚ)^b=(C:ℚ)*p^a*q^b-I*p^a-J*q^b-K at id
  have lp : 0<L := by dsimp [L,scale]; exact mul_pos (mul_pos (mul_pos (mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _)
  have p0 : (0:ℚ)<p := by exact_mod_cast (by omega : 0<p)
  have q0 : (0:ℚ)<q := by exact_mod_cast (by omega : 0<q)
  have d0 : 0<D:=dg
  have l0 : (0:ℚ)<L:=by exact_mod_cast lp
  have hpq : (0:ℚ)<D*L*(p:ℚ)^a*(q:ℚ)^b:=by positivity
  rw [id] at hpq
  have gi : 0<C*((p^a:ℕ):ℤ)*(q^b:ℕ)-(I:ℤ)*(p^a:ℕ)-(J:ℤ)*(q^b:ℕ)-K := by exact_mod_cast hpq
  have low:=integral_gap gi
  push_cast at low
  rw [←id] at low
  have z : 1≤(cost I J K:ℚ)*D*L := by
    apply (mul_le_mul_iff_left₀ (show 0<(p:ℚ)^a*(q:ℚ)^b by positivity)).mp
    simpa only [one_mul,mul_assoc] using low
  have rr : (1:ℚ)<r:=by exact_mod_cast rp
  have zz:=mul_le_mul_of_nonneg_right z (sub_pos.mpr rr).le
  have ub:=mul_le_mul_of_nonneg_left du (mul_nonneg (Nat.cast_nonneg (cost I J K) : (0:ℚ)≤_) l0.le)
  change (cost I J K:ℚ)*L*(D*((r:ℚ)-1))≤_ at ub
  have bound : (r:ℚ)-1≤(4*A+S)*(L:ℚ)*(cost I J K:ℚ):=by nlinarith only [ub,zz]
  exact_mod_cast (by simpa only [Nat.cast_sub rp.le,Nat.cast_one] using bound :
    ((r-1:ℕ):ℚ)≤(4*A+S)*(L:ℚ)*(cost I J K:ℚ))

#print axioms prime_bound

end OMA.LastPrimeMoment245212

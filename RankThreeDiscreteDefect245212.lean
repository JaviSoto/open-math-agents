import RankThreeFiveRound245212
import CofactorPairPole245212

/-! Bound both complementary exponents away from their integer defect and
retain the single affine leading-denominator exception. -/
namespace OMA.RankThreeDiscreteDefect245212
open Nat ArithmeticFunction OMA.Smooth245212
open OMA.CofactorPairPole245212 (defect)
open OMA.RankThreeFourSmallFar245212 (leading limited)
open OMA.RankThreeFourSmallAffine245212 (du dc)
open OMA.RankThreeFourSmallDegree245212 (degree one)
open OMA.RankThreeFiveRound245212 (firstRoof primeRoof roofs)
open scoped ArithmeticFunction.sigma

theorem integer_gap {D X Y Z P Q : ℤ} (nz : D ≠ 0)
    (p1 : 1 ≤ P) (q1 : 1 ≤ Q) (eq : D*P*Q = X*Q+Y*P+Z) :
    P ≤ |X|+|Y|+|Z| ∨ Q ≤ |X|+|Y|+|Z| := by
  by_contra! more
  have L : P*Q ≤ |D| * P * Q := by
    have n : 1 ≤ |D| := by have pos := abs_pos.mpr nz; omega
    calc
      P*Q = 1*P*Q := by simp
      _ ≤ |D| * P * Q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right n (by omega)) (by omega)
  have R : |D| * P * Q ≤ |X| * Q + |Y| * P + |Z| := by
    have u := (abs_add_le (X*Q+Y*P) Z).trans
      (add_le_add (abs_add_le (X*Q) (Y*P)) (le_refl |Z|))
    rw [←eq] at u
    simpa only [abs_mul, abs_of_nonneg (by omega : 0 ≤ P), abs_of_nonneg (by omega : 0 ≤ Q)] using u
  rcases le_total P Q with order | order
  · have y := mul_le_mul_of_nonneg_left order (abs_nonneg Y)
    have z := le_mul_of_one_le_right (abs_nonneg Z) q1
    have short := mul_lt_mul_of_pos_right more.1 (show 0<Q by omega)
    nlinarith only [L,R,y,z,short]
  · have x := mul_le_mul_of_nonneg_left order (abs_nonneg X)
    have z := le_mul_of_one_le_right (abs_nonneg Z) p1
    have short := mul_lt_mul_of_pos_right more.2 (show 0<P by omega)
    nlinarith only [L,R,x,z,short]

theorem separated {A S H p q B C : ℕ} (qp : q.Prime) (pg : 2 ≤ p) (pq : p < q)
    (hq : ¬q ∣ 2*H) (B0 : 0 < B) (C0 : 0 < C) (Bq : B < q) (Cq : C < q) :
    defect A S H p q B C ≠ 0 := by
  intro zero
  let : Fact q.Prime := ⟨qp⟩
  have z := congrArg (fun x : ℤ => (x:ZMod q)) zero
  unfold defect at z
  push_cast at z
  simp only [ZMod.natCast_self] at z
  have eq : ((2*H:ℕ):ZMod q)*B*C*((p:ZMod q)-1)^2 = 0 := by
    push_cast
    linear_combination z
  have unit {a : ℕ} (ha : ¬q ∣ a) : (a:ZMod q) ≠ 0 :=
    fun vanish => ha ((ZMod.natCast_eq_zero_iff a q).mp vanish)
  have pin : (p:ZMod q)-1 ≠ 0 := by
    rw [←Nat.cast_one, ←Nat.cast_sub (by omega : 1≤p)]
    exact unit (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  exact (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (unit hq) (unit (Nat.not_dvd_of_pos_of_lt B0 Bq)))
      (unit (Nat.not_dvd_of_pos_of_lt C0 Cq))) (pow_ne_zero _ pin)) eq

def tailBudget (A S B C Q : ℕ) := 4*(A+S+1)*(B+C+2)*(Q+1)^3

private theorem tail_cap {A S B C BB CC p q Q : ℤ}
    (a0 : 0 ≤ A) (s0 : 0 ≤ S) (b0 : 0 < B) (c0 : 0 < C)
    (bb : B ≤ BB+1) (cc : C ≤ CC+1) (p1 : 1 ≤ p) (pq : p ≤ q) (qQ : q ≤ Q) :
    |q*(A*(C*(q-1)-1)-S*(p-1)*(q-1))| +
    |p*(A*(B*(p-1)-1)-S*(p-1)*(q-1))| + |A+S*(p-1)*(q-1)|
      ≤ 4*(A+S+1)*(BB+CC+2)*(Q+1)^3 := by
  let L := BB+CC+2
  let U := Q+1
  let M := (A+S+1)*L*U^2
  have q1 : 1 ≤ q := by omega
  have U1 : 1 ≤ U := by dsimp [U]; omega
  have L1 : 1 ≤ L := by dsimp [L]; omega
  have u0 : 0 ≤ U := by omega
  have vu : (p-1)*(q-1) ≤ U^2 := by
    have m := mul_le_mul (show p-1≤U by dsimp [U]; omega)
      (show q-1≤U by dsimp [U]; omega) (by omega) u0
    simpa [pow_two] using m
  have vu0 : 0 ≤ (p-1)*(q-1) := by positivity
  have room {D x : ℤ} (d0 : 0 ≤ D) (dl : D ≤ L) (x1 : 1≤x) (xQ : x≤Q) :
      |D*(x-1)-1| ≤ L*U^2 := by
    have a := mul_le_mul dl (show x-1≤U by dsimp [U]; omega) (by omega) (by omega)
    have b := le_mul_of_one_le_right (show 0≤L*U by positivity) U1
    have c : 1 ≤ L*U^2 := by
      exact one_le_mul_of_one_le_of_one_le L1 (one_le_pow₀ U1)
    exact abs_le.mpr ⟨by nlinarith only [mul_nonneg d0 (show 0≤x-1 by omega), c],
      by nlinarith only [a,b]⟩
  have factor {D x : ℤ} (d0 : 0 ≤ D) (dl : D ≤ L) (x1 : 1≤x) (xQ : x≤Q) :
      |A*(D*(x-1)-1)-S*(p-1)*(q-1)| ≤ M := by
    calc
      _ ≤ |A*(D*(x-1)-1)|+|S*(p-1)*(q-1)| := abs_sub _ _
      _ ≤ A*(L*U^2)+S*(U^2) := by
        rw [abs_mul, abs_of_nonneg a0, mul_assoc S, abs_mul, abs_of_nonneg s0, abs_of_nonneg vu0]
        exact add_le_add (mul_le_mul_of_nonneg_left (room d0 dl x1 xQ) a0)
          (mul_le_mul_of_nonneg_left vu s0)
      _ ≤ M := by
        dsimp [M]
        nlinarith only [mul_nonneg a0 (pow_nonneg u0 2),
          mul_nonneg (by omega : 0≤L-1) (mul_nonneg s0 (pow_nonneg u0 2)),
          mul_nonneg (by omega : 0≤L) (pow_nonneg u0 2)]
  have m0 : 0 ≤ M := by dsimp [M]; positivity
  have x := factor c0.le (show C≤L by dsimp [L]; omega) q1 qQ
  have y := factor b0.le (show B≤L by dsimp [L]; omega) p1 (pq.trans qQ)
  have Z : |A+S*(p-1)*(q-1)| ≤ M*U := by
    rw [abs_of_nonneg (by positivity)]
    have step := mul_le_mul_of_nonneg_left vu s0
    have MU := le_mul_of_one_le_right m0 U1
    have base : A+S*(p-1)*(q-1) ≤ M := by
      dsimp [M]
      have U2 : 1≤U^2 := one_le_pow₀ U1
      nlinarith only [step,mul_nonneg a0 (show 0≤U^2-1 by omega),
        mul_nonneg (by omega : 0≤L-1) (mul_nonneg (show 0≤A+S+1 by omega) (pow_nonneg u0 2)),U2]
    exact base.trans MU
  rw [abs_mul, abs_of_nonneg (by omega : 0≤q), abs_mul, abs_of_nonneg (by omega : 0≤p)]
  have X := mul_le_mul (show q≤U by dsimp [U]; omega) x (abs_nonneg _) u0
  have Y := mul_le_mul (show p≤U by dsimp [U]; omega) y (abs_nonneg _) u0
  change _ ≤ 4*(A+S+1)*L*U^3
  dsimp [M] at X Y Z
  nlinarith only [X,Y,Z,mul_nonneg m0 u0]

theorem corner_above_lengths {h p q b c B C : ℕ} (hh : 0 < h) (pp : p.Prime) (qp : q.Prime)
    (pc : h.Coprime p) (qc : h.Coprime q) (pq : p < q) (cp : 0 < c)
    (bb : b ≤ B) (cc : c ≤ C) (lengthB : b+1 < q) (lengthC : c+1 < q)
    (hq : ¬q ∣ 2*(h*σ 0 h))
    (hit : OeisA245212.a (h*p^b*q^c) = (σ 1 (h*p^b*q^c) : ℤ)) :
    let A := W h; let S := σ 1 h; let T := h*σ 0 h
    let Q := primeRoof A S p B C
    let E := max (firstRoof A S p C) (Nat.log p (tailBudget A S B C Q)+1)
    b < E ∨ c < E ∨ leading A S (2*T) p c b = 0 := by
  dsimp only
  let A := W h
  let S := σ 1 h
  let T := h*σ 0 h
  let Q := primeRoof A S p B C
  let R := tailBudget A S B C Q
  let E := max (firstRoof A S p C) (Nat.log p R+1)
  change b < E ∨ c < E ∨ leading A S (2*T) p c b = 0
  by_contra! stop
  obtain ⟨eb,ec,lz⟩ := stop
  obtain ⟨little,top⟩ := roofs (A:=A) (S:=S) (B:=B) pp.one_le cc
  have qQ : q ≤ Q := (limited hh pp qp pc qc pq cp bb (little.trans ((le_max_left ..).trans eb)) lz hit).trans top
  have small := (Nat.lt_pow_succ_log_self pp.one_lt R)
  have P : R < p^b := small.trans_le (Nat.pow_le_pow_right pp.pos ((le_max_right ..).trans eb))
  have Qp : R < q^c := small.trans_le ((Nat.pow_le_pow_right pp.pos ((le_max_right ..).trans ec)).trans
    (Nat.pow_le_pow_left pq.le _))
  have z := separated (A:=A) (S:=S) qp pp.two_le pq hq (Nat.succ_pos _) (Nat.succ_pos _)
    lengthB lengthC
  obtain ⟨ps,pw⟩ := OMA.ComplementaryLocal245212.moments pp b
  obtain ⟨qs,qw⟩ := OMA.ComplementaryLocal245212.moments qp c
  have balances := OMA.CofactorPairPole245212.balance hh pp qp pc qc pq.ne hit
  have tails := OMA.CofactorPairPole245212.tails A S T p q (b+1) (c+1) (p^b) (q^c)
    (W (p^b)) (W (q^c)) (σ 1 (p^b)) (σ 1 (q^c)) pw qw ps qs balances
  have rr := tail_cap (A:=A) (S:=S) (B:=(b:ℤ)+1) (C:=(c:ℤ)+1) (BB:=B) (CC:=C)
    (p:=p) (q:=q) (Q:=Q) (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast Nat.succ_le_succ bb) (by exact_mod_cast Nat.succ_le_succ cc)
    (by exact_mod_cast pp.one_le) (by exact_mod_cast pq.le) (by exact_mod_cast qQ)
  let X := (q:ℤ)*((A:ℤ)*(((c:ℤ)+1)*((q:ℤ)-1)-1)-(S:ℤ)*((p:ℤ)-1)*((q:ℤ)-1))
  let Y := (p:ℤ)*((A:ℤ)*(((b:ℤ)+1)*((p:ℤ)-1)-1)-(S:ℤ)*((p:ℤ)-1)*((q:ℤ)-1))
  let Z := (A:ℤ)+(S:ℤ)*((p:ℤ)-1)*((q:ℤ)-1)
  have cut := integer_gap (X:=X) (Y:=Y) (Z:=Z)
    (by simpa only [Nat.cast_succ] using z : defect A S T p q ((b:ℤ)+1) ((c:ℤ)+1) ≠ 0)
    (show 1≤(p:ℤ)^b by exact_mod_cast Nat.one_le_pow b p pp.pos)
    (show 1≤(q:ℤ)^c by exact_mod_cast Nat.one_le_pow c q qp.pos)
    (by simpa only [X,Y,Z,add_assoc] using tails)
  have pr : (R:ℤ)<(p:ℤ)^b := by exact_mod_cast P
  have qr : (R:ℤ)<(q:ℤ)^c := by exact_mod_cast Qp
  have limit : |X|+|Y|+|Z| ≤ (R:ℤ) := by
    simpa only [X,Y,Z,R,tailBudget,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using rr
  exact cut.elim (fun u => pr.not_ge (u.trans limit)) (fun v => qr.not_ge (v.trans limit))

theorem corner {h p q b c B C : ℕ} (hh : 0 < h) (pp : p.Prime) (qp : q.Prime)
    (pc : h.Coprime p) (qc : h.Coprime q) (pq : p < q) (cp : 0 < c)
    (bb : b ≤ B) (cc : c ≤ C) (lengthB : B+1 ≤ p) (lengthC : C+1 ≤ p)
    (hq : ¬q ∣ 2*(h*σ 0 h))
    (hit : OeisA245212.a (h*p^b*q^c) = (σ 1 (h*p^b*q^c):ℤ)) :
    let A := W h; let S := σ 1 h; let T := h*σ 0 h
    let Q := primeRoof A S p B C
    let E := max (firstRoof A S p C) (Nat.log p (tailBudget A S B C Q)+1)
    b < E ∨ c < E ∨ leading A S (2*T) p c b = 0 :=
  corner_above_lengths hh pp qp pc qc pq cp bb cc
    ((Nat.succ_le_succ bb).trans_lt (lengthB.trans_lt pq))
    ((Nat.succ_le_succ cc).trans_lt (lengthC.trans_lt pq)) hq hit

#print axioms corner

/-- The affine leading coefficient modulo the middle prime is just the
fixed mass times the two lengths, so the exceptional row is often absent. -/
theorem no_affine_pole {A S T p b c : ℕ} (pp : p.Prime) (mass : ¬p ∣ 2*T)
    (bb : b+1<p) (cc : c+1<p) : leading A S (2*T) p c b ≠ 0 := by
  intro hit
  let : Fact p.Prime := ⟨pp⟩
  have z := congrArg (fun x : ℤ=>(x:ZMod p)) hit
  unfold leading du dc at z
  push_cast at z
  simp only [ZMod.natCast_self, zero_mul, zero_sub,add_zero] at z
  have eq : ((2*T:ℕ):ZMod p)*((b:ZMod p)+1)*((c:ZMod p)+1)=0 := by
    push_cast
    linear_combination z
  have hb : (b:ZMod p)+1 ≠ 0 := by
    rw [←Nat.cast_one,←Nat.cast_add]
    exact fun vanish => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) bb
      ((ZMod.natCast_eq_zero_iff ..).mp vanish)
  have hc : (c:ZMod p)+1 ≠ 0 := by
    rw [←Nat.cast_one,←Nat.cast_add]
    exact fun vanish => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) cc
      ((ZMod.natCast_eq_zero_iff ..).mp vanish)
  exact (mul_ne_zero (mul_ne_zero (fun z0=>mass ((ZMod.natCast_eq_zero_iff ..).mp z0)) hb) hc) eq

theorem clipped_first {h p q b c B C : ℕ} (hh : 0 < h) (pp : p.Prime) (qp : q.Prime)
    (pc : h.Coprime p) (qc : h.Coprime q) (pq : p < q) (bp : 0 < b) (cp : 0 < c)
    (bb : b ≤ B) (cc : c ≤ C) (lengthB : B+1 < p) (lengthC : C+1 < p)
    (hp : ¬p ∣ 2*(h*σ 0 h)) (hq : ¬q ∣ 2*(h*σ 0 h))
    (hit : OeisA245212.a (h*p^b*q^c) = (σ 1 (h*p^b*q^c) : ℤ)) :
    let A := W h; let S := σ 1 h
    let Q := primeRoof A S p B C
    let E := max (firstRoof A S p C) (Nat.log p (tailBudget A S B C Q)+1)
    b ≤ degree A S p Q (E-1) := by
  dsimp only
  let A := W h
  let S := σ 1 h
  let Q := primeRoof A S p B C
  let E := max (firstRoof A S p C) (Nat.log p (tailBudget A S B C Q)+1)
  change b ≤ degree A S p Q (E-1)
  by_cases small : b<E
  · unfold degree
    rw [Nat.add_mul,one_mul]
    omega
  have pole := no_affine_pole (A:=A) (S:=S) pp hp
    ((Nat.succ_le_succ bb).trans_lt lengthB) ((Nat.succ_le_succ cc).trans_lt lengthC)
  obtain ⟨little,top⟩ := roofs (A:=A) (S:=S) (B:=B) pp.one_le cc
  have qQ : q ≤ Q := (limited hh pp qp pc qc pq cp bb
    (little.trans ((le_max_left ..).trans (Nat.le_of_not_gt small))) pole hit).trans top
  rcases corner hh pp qp pc qc pq cp bb cc lengthB.le lengthC.le hq hit with x|y|z
  · exact (small x).elim
  · have swapped : OeisA245212.a (h*q^c*p^b) = (σ 1 (h*q^c*p^b) : ℤ) := by
      rwa [mul_right_comm]
    change c < E at y
    have short : c≤E-1 := by omega
    exact one hh qp pp qc pc pq.ne.symm (by omega) bp pp.one_lt le_rfl qQ short swapped
  · exact (pole z).elim

#print axioms clipped_first
end OMA.RankThreeDiscreteDefect245212

import LastPrimeBilinear245212
import CofactorEulerPair245212

/-! Direct application of the positive bilinear last-prime bound to the
divisor equation for arbitrary coprime positive cofactor h. -/
namespace OMA.LastPrimeMoment245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.PositiveBilinearGap245212
open scoped ArithmeticFunction.sigma

theorem triple_balance {h p q r a b c : ℕ} (hh : 0<h) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (hp : h.Coprime p) (hq : h.Coprime q) (hr : h.Coprime r) (pq : p<q) (qr : q<r)
    (eqn : OeisA245212.a (h*p^a*q^b*r^c)=(σ 1 (h*p^a*q^b*r^c):ℤ)) :
    (W h:ℚ)*(X p (some a)*X q (some b)*X r (some c))+
      (σ 1 h:ℚ)*(Y p (some a)*Y q (some b)*Y r (some c))=↑(2*(h*σ 0 h)) := by
  have pn:=pp.pos
  have m:=OMA.CofactorEulerPair245212.normalized (show 0<h*p^a by positivity) qp rp
    (hq.mul_left (((coprime_primes pp qp).mpr pq.ne).pow_left a))
    (hr.mul_left (((coprime_primes pp rp).mpr (pq.trans qr).ne).pow_left a)) qr.ne eqn
  rw [w_mult.map_mul_of_coprime (hp.pow_right a),isMultiplicative_sigma.map_mul_of_coprime (hp.pow_right a),
      isMultiplicative_sigma.map_mul_of_coprime (hp.pow_right a),sigma_zero_apply_prime_pow pp] at m
  push_cast at m ⊢
  rw [←x_factor pp a,←y_factor pp a] at m
  apply mul_right_cancel₀ (b:=((a:ℚ)+1)*(p:ℚ)^a) (by positivity)
  linear_combination m

theorem original {h p q r a b c : ℕ} (hh : 0<h) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (hp : h.Coprime p) (hq : h.Coprime q) (hr : h.Coprime r) (pq : p<q) (qr : q<r)
    (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (pSide : σ 1 h*(p-1)*(q-1)*p≤W h*(c+1)*f p a)
    (qSide : σ 1 h*(q-1)*(p-1)*q≤W h*(c+1)*f q b)
    (eqn : OeisA245212.a (h*p^a*q^b*r^c)=(σ 1 (h*p^a*q^b*r^c):ℤ)) :
    r-1 ≤ (4*W h+σ 1 h)*scale p q a b c*
      cost (coefI (W h) (σ 1 h) p q a c) (coefI (W h) (σ 1 h) q p b c) (coefK (W h) (σ 1 h) p q c) := by
  have wpos : 0<W h := by
    rw [w_apply]
    exact Finset.sum_pos' (fun _ _=>Nat.zero_le _) ⟨1,Nat.one_mem_divisors.mpr hh.ne',by simp⟩
  exact prime_bound pp.one_lt qp.one_lt rp.one_lt ap bp cp wpos pSide qSide
    (triple_balance hh pp qp rp hp hq hr pq qr eqn)

#print axioms original

theorem weight_ge_sigma (h : ℕ) : σ 1 h≤W h := by
  rw [sigma_one_apply,w_apply]
  apply Finset.sum_le_sum
  intro d hd
  have dp:=Nat.pos_of_mem_divisors hd
  exact Nat.le_mul_of_pos_right d (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr dp.ne'⟩)

private theorem side {p q a c A S : ℕ} (pp : 1<p) (qp : 1<q) (sa : S≤A) (long : q≤a+1) :
    S*(p-1)*(q-1)*p≤A*(c+1)*f p a := by
  have u : 0<p-1:=by omega
  have eq : (p-1)*q=(p-1)*(q-1)+(p-1) := by
    rw [←Nat.mul_succ];congr 1;omega
  have l:=Nat.mul_le_mul_left (p-1) long
  have lg : (p-1)*(q-1)≤(p-1)*(a+1)-1 := by omega
  have atMost : S≤A*(c+1):=sa.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have prod:=Nat.mul_le_mul_right p (Nat.mul_le_mul atMost lg)
  simpa only [Nat.mul_assoc,Nat.mul_comm ((p-1)*(a+1)-1) p,f] using prod

/-- Sufficient exponent bounds independent of the cofactor. -/
theorem of_long {h p q r a b c : ℕ} (hh : 0<h) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (hp : h.Coprime p) (hq : h.Coprime q) (hr : h.Coprime r) (pq : p<q) (qr : q<r)
    (aLong : q≤a+1) (bLong : p≤b+1) (cp : 0<c)
    (eqn : OeisA245212.a (h*p^a*q^b*r^c)=(σ 1 (h*p^a*q^b*r^c):ℤ)) :
    r-1 ≤ (4*W h+σ 1 h)*scale p q a b c*
      cost (coefI (W h) (σ 1 h) p q a c) (coefI (W h) (σ 1 h) q p b c) (coefK (W h) (σ 1 h) p q c) := by
  have aPos : 0<a:=by have:=qp.one_lt;omega
  have bPos : 0<b:=by have:=pp.one_lt;omega
  exact original hh pp qp rp hp hq hr pq qr aPos bPos cp (side pp.one_lt qp.one_lt (weight_ge_sigma h) aLong)
    (side qp.one_lt pp.one_lt (weight_ge_sigma h) bLong) eqn

#print axioms of_long
end OMA.LastPrimeMoment245212

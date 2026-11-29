import CountResidue245212

/-! A modular test for two remaining prime powers after any fixed
cofactor. The concrete checker may use all unit residues, including
ones not represented by a prime in the numerical window. -/
namespace OMA.CofactorModular245212
open Nat Finset ArithmeticFunction OMA.Smooth245212
open OMA.CountResidue245212 (wm sm tm)
open scoped ArithmeticFunction.sigma

def fits {m : ℕ} (A S H b c : ℕ) (x y : ZMod m) : Prop :=
  (A:ZMod m)*wm x b*wm y c+(S:ZMod m)*sm x b*sm y c=(H:ZMod m)*tm x b*tm y c

theorem residue {m h p q b c : ℕ} (hh : 0<h) (pp : p.Prime) (qp : q.Prime)
    (ph : h.Coprime p) (qh : h.Coprime q) (pq : p≠q)
    (hit : OeisA245212.a (h*p^b*q^c)=(σ 1 (h*p^b*q^c):ℤ)) :
    fits (W h) (σ 1 h) (2*(h*σ 0 h)) b c (p:ZMod m) (q:ZMod m) := by
  have cp := ph.pow_right b
  have cq := (qh.mul_left (((coprime_primes pp qp).mpr pq).pow_left b)).pow_right c
  have nz := (Nat.mul_pos (Nat.mul_pos hh (pow_pos pp.pos b)) (pow_pos qp.pos c)).ne'
  have bal := OMA.Abundance245212.balance nz hit
  rw [w_mult.map_mul_of_coprime cq,w_mult.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime cq,isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime cq,isMultiplicative_sigma.map_mul_of_coprime cp,
    sigma_zero_apply_prime_pow pp,sigma_zero_apply_prime_pow qp,
    w_pow pp,w_pow qp,sigma_one_apply_prime_pow pp,sigma_one_apply_prime_pow qp] at bal
  have z := congrArg (fun n:ℕ=>(n:ZMod m)) bal
  unfold fits wm sm tm
  push_cast at z ⊢
  linear_combination z

theorem sound {m h p q b c : ℕ} [NeZero m]
    (hh : 0<h) (pp : p.Prime) (qp : q.Prime)
    (ph : h.Coprime p) (qh : h.Coprime q) (pq : p≠q)
    (pm : p.Coprime m) (qm : q.Coprime m)
    (veto : ∀ x y : Fin m, x.val.Coprime m → y.val.Coprime m →
      ¬fits (W h) (σ 1 h) (2*(h*σ 0 h)) b c (x.val:ZMod m) (y.val:ZMod m)) :
    OeisA245212.a (h*p^b*q^c)≠(σ 1 (h*p^b*q^c):ℤ) := by
  intro hit
  have unit {r : ℕ} (cp : r.Coprime m) : (r%m).Coprime m := by
    change (r%m).gcd m=1
    rw [←Nat.gcd_rec]
    exact cp.symm
  have mm := Nat.pos_of_ne_zero (NeZero.ne m)
  have fail := veto ⟨p%m,Nat.mod_lt p mm⟩ ⟨q%m,Nat.mod_lt q mm⟩ (unit pm) (unit qm)
  exact fail (by simpa only [ZMod.natCast_mod] using residue (m:=m) hh pp qp ph qh pq hit)

#print axioms sound
end OMA.CofactorModular245212

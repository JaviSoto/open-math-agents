import FixedLeastStart245212

/-! A finite residue obstruction to given prime-power exponents, before
enumerating either moving prime. The inputs p and q may be arbitrarily large. -/
namespace OMA.CountResidue245212
open Nat Finset ArithmeticFunction OMA.Smooth245212
open OMA.FixedLeastPair245212
open scoped ArithmeticFunction.sigma
open private OMA.Large245212.moments from LargeExact245212

def wm {m:ℕ} (x:ZMod m) (e:ℕ) := ∑j∈range (e+1),x^j*(j+1:ℕ)
def sm {m:ℕ} (x:ZMod m) (e:ℕ) := ∑j∈range (e+1),x^j
def tm {m:ℕ} (x:ZMod m) (e:ℕ) := (e+1:ℕ)*x^e

def permitted {m:ℕ} (a b c:ℕ) (x y:ZMod m) : Prop :=
  (wt 7 6 a:ZMod m)*wm x b*wm y c+(sg 7 6 a:ZMod m)*sm x b*sm y c=
    (2*ta 7 6 a:ℕ)*tm x b*tm y c

def harmless (m:ℕ) : Prop := ∀i∈Icc 8 m,i.Prime → ¬i∣m
def veto (m a b c:ℕ) [NeZero m] : Prop :=
  ∀x y:Fin m,x.val.Coprime m → y.val.Coprime m → ¬permitted a b c (x.val:ZMod m) (y.val:ZMod m)

instance (m:ℕ) : Decidable (harmless m):=by unfold harmless;infer_instance
instance {m a b c:ℕ} (x y:ZMod m) : Decidable (permitted a b c x y):=by unfold permitted;infer_instance
instance (m a b c:ℕ) [NeZero m] : Decidable (veto m a b c):=by unfold veto;infer_instance

theorem residue {m a b c p q:ℕ} (pp:p.Prime) (qp:q.Prime) (gt:7<p) (pq:p<q)
    (hit:OeisA245212.a (2^6*7^a*p^b*q^c)=(σ 1 (2^6*7^a*p^b*q^c):ℤ)) :
    permitted a b c (p:ZMod m) (q:ZMod m) := by
  let h:=2^6*7^a
  have inner:=((coprime_primes prime_two (by decide : Nat.Prime 7)).mpr (by decide)).pow_left 6 |>.pow_right a
  have cop (r:ℕ) (rp:r.Prime) (gr:7<r) : h.Coprime r :=
    (((coprime_primes prime_two rp).mpr (by omega)).pow_left 6).mul_left
      (((coprime_primes (by decide : Nat.Prime 7) rp).mpr (by omega)).pow_left a)
  have cp:=(cop p pp gt).pow_right b
  have cq:=((cop q qp (gt.trans pq)).mul_left (((coprime_primes pp qp).mpr pq.ne).pow_left b)).pow_right c
  change OeisA245212.a (h*p^b*q^c)=_ at hit
  have pos:0<h:=by dsimp [h];positivity
  have bal:=OMA.Abundance245212.balance (Nat.mul_pos (Nat.mul_pos pos (pow_pos pp.pos b)) (pow_pos qp.pos c)).ne' hit
  rw [w_mult.map_mul_of_coprime cq,w_mult.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime cq,isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime cq,isMultiplicative_sigma.map_mul_of_coprime cp,
    sigma_zero_apply_prime_pow pp,sigma_zero_apply_prime_pow qp,
    w_pow pp,w_pow qp,sigma_one_apply_prime_pow pp,sigma_one_apply_prime_pow qp] at bal
  have w:W h=wt 7 6 a:=by dsimp [h,wt];rw [w_mult.map_mul_of_coprime inner,(OMA.Large245212.moments prime_two 6).2,(OMA.Large245212.moments (by decide : Nat.Prime 7) a).2]
  have s:σ 1 h=sg 7 6 a:=by dsimp [h,sg];rw [isMultiplicative_sigma.map_mul_of_coprime inner,(OMA.Large245212.moments prime_two 6).1,(OMA.Large245212.moments (by decide : Nat.Prime 7) a).1]
  have t:h*σ 0 h=ta 7 6 a:=by dsimp [h,ta,OMA.Large245212.tax];rw [isMultiplicative_sigma.map_mul_of_coprime inner,sigma_zero_apply_prime_pow prime_two,sigma_zero_apply_prime_pow (by decide : Nat.Prime 7)];ring
  rw [w,s] at bal
  unfold permitted wm sm tm
  rw [←t]
  have z:=congrArg (fun v:ℕ=>(v:ZMod m)) bal
  push_cast at z ⊢
  linear_combination z

theorem sound {m a b c p q:ℕ} [NeZero m] (ok:harmless m) (skip:veto m a b c)
    (pp:p.Prime) (qp:q.Prime) (gt:7<p) (pq:p<q) :
    OeisA245212.a (2^6*7^a*p^b*q^c)≠(σ 1 (2^6*7^a*p^b*q^c):ℤ) := by
  intro hit
  have unit (r:ℕ) (rp:r.Prime) (big:7<r) : (r%m).Coprime m:=by
    have cp:r.Coprime m:=rp.coprime_iff_not_dvd.mpr (by
      intro dv;exact ok r (mem_Icc.mpr ⟨by omega,Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) dv⟩) rp dv)
    change (r%m).gcd m=1
    rw [←Nat.gcd_rec];exact cp.symm
  have fail:=skip ⟨p%m,Nat.mod_lt p (Nat.pos_of_ne_zero (NeZero.ne m))⟩
    ⟨q%m,Nat.mod_lt q (Nat.pos_of_ne_zero (NeZero.ne m))⟩ (unit p pp gt) (unit q qp (gt.trans pq))
  simpa using fail (by simpa only [ZMod.natCast_mod] using residue (m:=m) pp qp gt pq hit)

#print axioms sound
end OMA.CountResidue245212

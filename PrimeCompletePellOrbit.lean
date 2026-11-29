import Mathlib.NumberTheory.Pell
import Mathlib.Tactic

namespace OMA.PrimeCompleteWindows.PellOrbit

open Pell

/-- The rational norm converts any prime-ideal divisor of u²−1 into
a rational prime dividing the squarefree kernel or the Pell y-coordinate. -/
theorem norm_square_sub_one {d : ℤ} (u : Solution₁ d) :
    Zsqrtd.norm ((u : Zsqrtd d)^2-1) = -4*d*u.y^2 := by
  simp only [Zsqrtd.norm_def,pow_two,Zsqrtd.re_sub,Zsqrtd.im_sub,
    Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_one,Zsqrtd.im_one]
  change (u.x*u.x+d*u.y*u.y-1)*(u.x*u.x+d*u.y*u.y-1)-
    d*((u.x*u.y+u.y*u.x)-0)*((u.x*u.y+u.y*u.x)-0) = _
  linear_combination (u.x^2-d*u.y^2-1)*u.prop

private theorem orbit {D X Y : ℤ} (dpos : 0<D) (xbig : 1<X) (ypos : 0<Y)
    (eq : X^2-D*Y^2=1) :
    ∃ u : Solution₁ D, IsFundamental u ∧ ∃ n : ℕ, 0<n ∧
      (u^n).x=X ∧ (u^n).y=Y ∧ Zsqrtd.norm (((u^n : Solution₁ D) : Zsqrtd D)^2-1)=-4*D*Y^2 := by
  let s := Solution₁.mk X Y eq
  obtain ⟨u,hu⟩ := IsFundamental.exists_of_not_isSquare dpos
    (Solution₁.d_nonsquare_of_one_lt_x (a:=s) xbig)
  obtain ⟨n,hs⟩ := hu.eq_pow_of_nonneg (a:=s) (by change 0<X; omega) ypos.le
  have hn : 0<n := by
    by_contra! z
    have nn : n=0 := by omega
    have bad := congrArg Solution₁.y hs
    simp [nn,s] at bad
    omega
  exact ⟨u,hu,n,hn,hs ▸ rfl,hs ▸ rfl,by rw [←hs]; exact norm_square_sub_one s⟩

/-- Parameterization for EVERY pair x,x+1 having product D y².
The prime divisors of the displayed norm divide 2x(x+1). -/
theorem adjacent {D x y : ℕ} (hx : 0<x) (h : x*(x+1)=D*y^2) :
    ∃ u : Solution₁ (D:ℤ), IsFundamental u ∧ ∃ n : ℕ, 0<n ∧
      (u^n).x=2*(x:ℤ)+1 ∧ (u^n).y=2*(y:ℤ) ∧
      Zsqrtd.norm (((u^n : Solution₁ (D:ℤ)) : Zsqrtd (D:ℤ))^2-1)=-16*(x:ℤ)*(x+1) := by
  have hh : (x:ℤ)*(x+1)=(D:ℤ)*y^2 := by exact_mod_cast h
  have dy : 0<D*y^2 := by rw [←h]; positivity
  have dp : 0<D := Nat.pos_of_mul_pos_right dy
  have yp : 0<y := by by_contra! hn; simp [show y=0 by omega] at dy
  obtain ⟨u,hu,n,hn,X,Y,norm⟩ := orbit (D:=(D:ℤ)) (X:=2*x+1) (Y:=2*y)
    (by positivity) (by exact_mod_cast (show 1<2*x+1 by omega)) (by positivity) (by nlinarith)
  exact ⟨u,hu,n,hn,X,Y,by nlinarith only [norm,hh]⟩

/-- Parameterization for every pair x,x+2 having product D y². -/
theorem distance_two {D x y : ℕ} (hx : 0<x) (h : x*(x+2)=D*y^2) :
    ∃ u : Solution₁ (D:ℤ), IsFundamental u ∧ ∃ n : ℕ, 0<n ∧
      (u^n).x=(x:ℤ)+1 ∧ (u^n).y=(y:ℤ) ∧
      Zsqrtd.norm (((u^n : Solution₁ (D:ℤ)) : Zsqrtd (D:ℤ))^2-1)=-4*(x:ℤ)*(x+2) := by
  have hh : (x:ℤ)*(x+2)=(D:ℤ)*y^2 := by exact_mod_cast h
  have dy : 0<D*y^2 := by rw [←h]; positivity
  have dp : 0<D := Nat.pos_of_mul_pos_right dy
  have yp : 0<y := by by_contra! hn; simp [show y=0 by omega] at dy
  obtain ⟨u,hu,n,hn,X,Y,norm⟩ := orbit (D:=(D:ℤ)) (X:=x+1) (Y:=y)
    (by positivity) (by exact_mod_cast (show 1<x+1 by omega)) (by positivity) (by nlinarith)
  exact ⟨u,hu,n,hn,X,Y,by nlinarith only [norm,hh]⟩

end OMA.PrimeCompleteWindows.PellOrbit

import AltHarmonicCount
import AltHarmonicJoin
import AltHarmonicFinite

/-! The first and third conjectures in the registered A262136 source,
using its definitions unchanged. -/
namespace OMA.AltHarmonicBasic
open OMA.S_oeis_a262136

theorem disjoint_blocks : AltHarmonicClassify.Blocks := AltHarmonicJoin.blocks AltHarmonicFinite.original

theorem collision (j k s t : ℕ) (h₁ : Adm j k) (h₂ : Adm s t) (h₃ : j ≤ s)
    (h₄ : (j,k)≠(s,t)) (h₅ : Int.fract (S j k)=Int.fract (S s t)) :
    S j k=S s t ∧
    (Odd j → 1 < j ∧ k=j*(j+1) ∧ s=j+2 ∧ t=j*(j+1)-1) ∧
    (Even j → (k=j+1 ∧ s=j*(j+1) ∧ t=j*(j+1)) ∨
      (k=j*(j+1)-1 ∧ s=j+2 ∧ t=j*(j+1))) :=
  AltHarmonicClassify.original disjoint_blocks j k s t h₁ h₂ h₃ h₄ h₅

theorem formula (n : ℕ) (hn : 1<n) :
    (a n : ℤ) = n*(n-1)/2+2-⌊(Real.sqrt (4*n+1)-1)/2⌋-⌊(Real.sqrt (4*n+1)-1)/4⌋ :=
  AltHarmonicCount.formula disjoint_blocks n hn

#print axioms disjoint_blocks
#print axioms collision
#print axioms formula
end OMA.AltHarmonicBasic

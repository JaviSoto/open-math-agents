import Erdos1052OddLayerReduction
import Erdos1052TwoThreesImpossible

/-! The third hypothesis of the already checked LeftToSolve split is empty. -/
namespace OMA.Erdos1052DismissThirdBranch
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1

theorem main : H3 := by
  refine ⟨0,?_⟩
  intro n perfect single c3 a _ _ _ odd _ _ v3 _ _
  exact False.elim (Erdos1052TwoThreesImpossible.original perfect single c3 odd v3)

#print axioms main
end OMA.Erdos1052DismissThirdBranch

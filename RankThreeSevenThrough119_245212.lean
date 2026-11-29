import RankThreeSevenRange102_245212
import CountHybridA103
import CountHybridA104
import CountHybridA105
import CountHybridA106
import CountHybridA107
import CountHybridA108
import CountHybridA109
import CountHybridA110
import CountHybridA111
import CountHybridA112
import CountHybridA113
import CountHybridA114
import CountHybridA115
import CountHybridA116
import CountHybridA117
import CountHybridA118
import CountHybridA119
import CountHybridA121

/-! Restrict the remaining exponent of seven at the original input. -/
namespace OMA.RankThreeSevenThrough119_245212

open scoped ArithmeticFunction.sigma

theorem original {n : ℕ} (pos : 0<n) (rank : (n.primeFactors.erase 2).card=3)
    (two : n.factorization 2=6) (lo : 102≤n.factorization 7)
    (row : n.factorization 7≤119 ∨ n.factorization 7=121) :
    OeisA245212.a n≠(σ 1 n:ℤ) := by
  rcases row with high | exact121
  · generalize eqn : n.factorization 7 = a at lo high
    interval_cases a
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<102) CountHybridA102.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<103) CountHybridA103.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<104) CountHybridA104.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<105) CountHybridA105.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<106) CountHybridA106.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<107) CountHybridA107.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<108) CountHybridA108.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<109) CountHybridA109.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<110) CountHybridA110.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<111) CountHybridA111.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<112) CountHybridA112.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<113) CountHybridA113.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<114) CountHybridA114.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<115) CountHybridA115.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<116) CountHybridA116.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<117) CountHybridA117.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<118) CountHybridA118.original pos rank two eqn
    · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<119) CountHybridA119.original pos rank two eqn
  · exact RankThreeSevenRange102_245212.fixed_row (by decide : 0<121) CountHybridA121.original pos rank two exact121

#print axioms original

end OMA.RankThreeSevenThrough119_245212

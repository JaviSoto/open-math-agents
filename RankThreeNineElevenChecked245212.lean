import NineSharedCore
import RankThreeFlexibleRows245212
import RankThreePowerCert245212

/-! The possible middle primes of a dyadic-order-nine solution beginning with 11. -/

/-! Complete ordered two-prime prefixes at dyadic order 9, least odd base ≥11. -/
namespace OMA.NineNative245212.RankThreeNineElevenSupport245212
open Nat Finset OMA.NineNative245212.Smooth245212 OMA.NineNative245212.OddFaces245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma

theorem cap {p q r a b c : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (least : 11≤p) (pq : p<q) (qr : q<r) (ap : 0<a)
    (sol : OeisA245212.a (512*p^a*q^b*r^c)=(σ 1 (512*p^a*q^b*r^c):ℤ)) :
    10240≤9217*(limitX p*limitX q*limitX r) := by
  simpa only [show 2*(T2 9:ℚ)=10240 by decide +kernel,show (W2 9:ℚ)=9217 by decide +kernel] using
    (necessary (k:=9) pp qp rp (by omega) pq qr ap sol).1

theorem integer_cap {p q r : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cap : 10240≤9217*(limitX p*limitX q*limitX r)) :
    10240*(p-1)*(q-1)*(r-1)≤9217*p*q*r := OMA.NineNative245212.RankThreeCapArray245212.integer_bound pp qp rp cap

def pairs : List (ℕ×ℕ) := [(11,13),(11,17),(11,19),(11,23),(11,29),(11,31),(11,37),(11,41),(11,43),(11,47),(11,53),(11,59),(11,61),(11,67),(11,71),(11,73),(11,79),(11,83),(11,89),(11,97),(11,101),(11,103),(11,107),(11,109),(11,113),(11,127),(11,131),(11,137),(11,139),(11,149),(11,151),(11,157),(11,163),(11,167),(11,173),(11,179),(11,181),(11,191),(11,193),(11,197),(11,199),(13,17),(13,19),(13,23),(13,29),(13,31),(13,37),(13,41),(13,43),(13,47),(13,53),(13,59),(13,61),(13,67),(13,71),(13,73),(13,79),(17,19),(17,23),(17,29),(17,31),(17,37),(17,41),(17,43),(19,23),(19,29),(19,31),(19,37),(23,29),(23,31)]

theorem cover {p q r : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (least : 11≤p) (pq : p<q) (qr : q<r) (cap : 10240≤9217*(limitX p*limitX q*limitX r)) :
    (p,q)∈pairs :=
  OMA.NineNative245212.RankThreeCapArray245212.cover (H:=10240) (A:=9217) (P:=28) (Q:=201) pp qp rp
    (by decide) least pq qr (by decide) (by decide) cap (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.NineNative245212.RankThreeNineElevenSupport245212

section

namespace OMA.NineNative245212.FiveTwelveMoving11P13
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_1_13 : atom 9 11 13 1=true := by
  apply high (B:=3) (by decide +kernel)
  all_goals decide +kernel
theorem e13_1_11 : atom 9 13 11 1=true := by
  apply high (B:=2) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P13

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P13
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem row11_13 : every 1 1 (atom 9 11 13)=true := (single (f:=atom 9 11 13) e11_1_13)
private theorem row13_11 : every 1 1 (atom 9 13 11)=true := (single (f:=atom 9 13 11) e13_1_11)
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 13<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*13^b*r^c)≠(σ 1 (512*11^a*13^b*r^c):ℤ) :=
  close (k:=9) (l:=2) (u:=2) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_13 row13_11
end OMA.NineNative245212.FiveTwelveMoving11P13

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P17
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_1_17 : atom 9 11 17 1=true := by
  apply far (Q:=5694) (E:=59) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_2_17 : atom 9 11 17 2=true := by
  apply high (B:=2) (by decide +kernel)
  all_goals decide +kernel
theorem e17_1_11 : atom 9 17 11 1=true := by
  apply high (B:=4) (by decide +kernel)
  all_goals decide +kernel
theorem e17_2_11 : atom 9 17 11 2=true := by
  apply high (B:=2) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P17

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P17
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem row11_17 : every 1 2 (atom 9 11 17)=true := (joinEvery (single (f:=atom 9 11 17) e11_1_17) (single (f:=atom 9 11 17) e11_2_17))
private theorem row17_11 : every 1 2 (atom 9 17 11)=true := (joinEvery (single (f:=atom 9 17 11) e17_1_11) (single (f:=atom 9 17 11) e17_2_11))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 17<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*17^b*r^c)≠(σ 1 (512*11^a*17^b*r^c):ℤ) :=
  close (k:=9) (l:=3) (u:=3) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_17 row17_11
end OMA.NineNative245212.FiveTwelveMoving11P17

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P19
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_1_19 : atom 9 11 19 1=true := by
  apply far (Q:=149) (E:=37) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_2_19 : atom 9 11 19 2=true := by
  apply high (B:=4) (by decide +kernel)
  all_goals decide +kernel
theorem e19_1_11 : atom 9 19 11 1=true := by
  apply high (B:=5) (by decide +kernel)
  all_goals decide +kernel
theorem e19_2_11 : atom 9 19 11 2=true := by
  apply high (B:=2) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P19

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P19
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem row11_19 : every 1 2 (atom 9 11 19)=true := (joinEvery (single (f:=atom 9 11 19) e11_1_19) (single (f:=atom 9 11 19) e11_2_19))
private theorem row19_11 : every 1 2 (atom 9 19 11)=true := (joinEvery (single (f:=atom 9 19 11) e19_1_11) (single (f:=atom 9 19 11) e19_2_11))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 19<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*19^b*r^c)≠(σ 1 (512*11^a*19^b*r^c):ℤ) :=
  close (k:=9) (l:=3) (u:=3) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_19 row19_11
end OMA.NineNative245212.FiveTwelveMoving11P19

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P23
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_1_23 : atom 9 11 23 1=true := by
  apply small (Q:=61) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_2_23 : atom 9 11 23 2=true := by
  apply high (B:=70) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_3_23 : atom 9 11 23 3=true := by
  apply high (B:=3) (by decide +kernel)
  all_goals decide +kernel
theorem e23_1_11 : atom 9 23 11 1=true := by
  apply high (B:=7) (by decide +kernel)
  all_goals decide +kernel
theorem e23_2_11 : atom 9 23 11 2=true := by
  apply high (B:=4) (by decide +kernel)
  all_goals decide +kernel
theorem e23_3_11 : atom 9 23 11 3=true := by
  apply high (B:=3) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P23

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P23
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem row11_23 : every 1 3 (atom 9 11 23)=true := (joinEvery (single (f:=atom 9 11 23) e11_1_23) (joinEvery (single (f:=atom 9 11 23) e11_2_23) (single (f:=atom 9 11 23) e11_3_23)))
private theorem row23_11 : every 1 3 (atom 9 23 11)=true := (joinEvery (single (f:=atom 9 23 11) e23_1_11) (joinEvery (single (f:=atom 9 23 11) e23_2_11) (single (f:=atom 9 23 11) e23_3_11)))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 23<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*23^b*r^c)≠(σ 1 (512*11^a*23^b*r^c):ℤ) :=
  close (k:=9) (l:=4) (u:=4) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_23 row23_11
end OMA.NineNative245212.FiveTwelveMoving11P23

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P29
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_1_29 : atom 9 11 29 1=true := by
  apply small (Q:=39) (by decide +kernel)
  all_goals decide +kernel
theorem e11_2_29 : atom 9 11 29 2=true := by
  apply small (Q:=115) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_3_29 : atom 9 11 29 3=true := by
  apply far (Q:=6003) (E:=44) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_4_29 : atom 9 11 29 4=true := by
  apply high (B:=6) (by decide +kernel)
  all_goals decide +kernel
theorem e29_1_11 : atom 9 29 11 1=true := by
  apply high (B:=13) (by decide +kernel)
  all_goals decide +kernel
theorem e29_2_11 : atom 9 29 11 2=true := by
  apply high (B:=6) (by decide +kernel)
  all_goals decide +kernel
theorem e29_3_11 : atom 9 29 11 3=true := by
  apply high (B:=5) (by decide +kernel)
  all_goals decide +kernel
theorem e29_4_11 : atom 9 29 11 4=true := by
  apply high (B:=4) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P29

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P29
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem row11_29 : every 1 4 (atom 9 11 29)=true := (joinEvery (joinEvery (single (f:=atom 9 11 29) e11_1_29) (single (f:=atom 9 11 29) e11_2_29)) (joinEvery (single (f:=atom 9 11 29) e11_3_29) (single (f:=atom 9 11 29) e11_4_29)))
private theorem row29_11 : every 1 4 (atom 9 29 11)=true := (joinEvery (joinEvery (single (f:=atom 9 29 11) e29_1_11) (single (f:=atom 9 29 11) e29_2_11)) (joinEvery (single (f:=atom 9 29 11) e29_3_11) (single (f:=atom 9 29 11) e29_4_11)))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 29<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*29^b*r^c)≠(σ 1 (512*11^a*29^b*r^c):ℤ) :=
  close (k:=9) (l:=5) (u:=5) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_29 row29_11
end OMA.NineNative245212.FiveTwelveMoving11P29

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P31
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_1_31 : atom 9 11 31 1=true := by
  apply small (Q:=36) (by decide +kernel)
  all_goals decide +kernel
theorem e11_2_31 : atom 9 11 31 2=true := by
  apply small (Q:=91) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_3_31 : atom 9 11 31 3=true := by
  apply far (Q:=405) (E:=40) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_4_31 : atom 9 11 31 4=true := by
  apply high (B:=11) (by decide +kernel)
  all_goals decide +kernel
theorem e31_1_11 : atom 9 31 11 1=true := by
  apply high (B:=15) (by decide +kernel)
  all_goals decide +kernel
theorem e31_2_11 : atom 9 31 11 2=true := by
  apply high (B:=7) (by decide +kernel)
  all_goals decide +kernel
theorem e31_3_11 : atom 9 31 11 3=true := by
  apply high (B:=5) (by decide +kernel)
  all_goals decide +kernel
theorem e31_4_11 : atom 9 31 11 4=true := by
  apply high (B:=5) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P31

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P31
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem row11_31 : every 1 4 (atom 9 11 31)=true := (joinEvery (joinEvery (single (f:=atom 9 11 31) e11_1_31) (single (f:=atom 9 11 31) e11_2_31)) (joinEvery (single (f:=atom 9 11 31) e11_3_31) (single (f:=atom 9 11 31) e11_4_31)))
private theorem row31_11 : every 1 4 (atom 9 31 11)=true := (joinEvery (joinEvery (single (f:=atom 9 31 11) e31_1_11) (single (f:=atom 9 31 11) e31_2_11)) (joinEvery (single (f:=atom 9 31 11) e31_3_11) (single (f:=atom 9 31 11) e31_4_11)))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 31<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*31^b*r^c)≠(σ 1 (512*11^a*31^b*r^c):ℤ) :=
  close (k:=9) (l:=5) (u:=5) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_31 row31_11
end OMA.NineNative245212.FiveTwelveMoving11P31

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P37
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_1_37 : atom 9 11 37 1=true := by
  apply small (Q:=30) (by decide +kernel)
  all_goals decide +kernel
theorem e11_2_37 : atom 9 11 37 2=true := by
  apply small (Q:=61) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_3_37 : atom 9 11 37 3=true := by
  apply small (Q:=127) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_4_37 : atom 9 11 37 4=true := by
  apply far (Q:=364) (E:=42) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_5_37 : atom 9 11 37 5=true := by
  apply high (B:=41) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_6_37 : atom 9 11 37 6=true := by
  apply high (B:=8) (by decide +kernel)
  all_goals decide +kernel
theorem e37_1_11 : atom 9 37 11 1=true := by
  apply high (B:=27) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e37_2_11 : atom 9 37 11 2=true := by
  apply high (B:=11) (by decide +kernel)
  all_goals decide +kernel
theorem e37_3_11 : atom 9 37 11 3=true := by
  apply high (B:=8) (by decide +kernel)
  all_goals decide +kernel
theorem e37_4_11 : atom 9 37 11 4=true := by
  apply high (B:=7) (by decide +kernel)
  all_goals decide +kernel
theorem e37_5_11 : atom 9 37 11 5=true := by
  apply high (B:=6) (by decide +kernel)
  all_goals decide +kernel
theorem e37_6_11 : atom 9 37 11 6=true := by
  apply high (B:=6) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P37

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P37
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem row11_37 : every 1 6 (atom 9 11 37)=true := (joinEvery (joinEvery (single (f:=atom 9 11 37) e11_1_37) (joinEvery (single (f:=atom 9 11 37) e11_2_37) (single (f:=atom 9 11 37) e11_3_37))) (joinEvery (single (f:=atom 9 11 37) e11_4_37) (joinEvery (single (f:=atom 9 11 37) e11_5_37) (single (f:=atom 9 11 37) e11_6_37))))
private theorem row37_11 : every 1 6 (atom 9 37 11)=true := (joinEvery (joinEvery (single (f:=atom 9 37 11) e37_1_11) (joinEvery (single (f:=atom 9 37 11) e37_2_11) (single (f:=atom 9 37 11) e37_3_11))) (joinEvery (single (f:=atom 9 37 11) e37_4_11) (joinEvery (single (f:=atom 9 37 11) e37_5_11) (single (f:=atom 9 37 11) e37_6_11))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 37<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*37^b*r^c)≠(σ 1 (512*11^a*37^b*r^c):ℤ) :=
  close (k:=9) (l:=7) (u:=7) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_37 row37_11
end OMA.NineNative245212.FiveTwelveMoving11P37

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P41
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_1_41 : atom 9 11 41 1=true := by
  apply small (Q:=28) (by decide +kernel)
  all_goals decide +kernel
theorem e11_2_41 : atom 9 11 41 2=true := by
  apply small (Q:=52) (by decide +kernel)
  all_goals decide +kernel
theorem e11_3_41 : atom 9 11 41 3=true := by
  apply small (Q:=95) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_4_41 : atom 9 11 41 4=true := by
  apply far (Q:=183) (E:=26) (by decide +kernel) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_5_41 : atom 9 11 41 5=true := by
  apply far (Q:=486) (E:=45) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_6_41 : atom 9 11 41 6=true := by
  apply high (B:=68) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_7_41 : atom 9 11 41 7=true := by
  apply high (B:=10) (by decide +kernel)
  all_goals decide +kernel
theorem e41_1_11 : atom 9 41 11 1=true := by
  apply high (B:=44) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e41_2_11 : atom 9 41 11 2=true := by
  apply high (B:=14) (by decide +kernel)
  all_goals decide +kernel
theorem e41_3_11 : atom 9 41 11 3=true := by
  apply high (B:=10) (by decide +kernel)
  all_goals decide +kernel
theorem e41_4_11 : atom 9 41 11 4=true := by
  apply high (B:=9) (by decide +kernel)
  all_goals decide +kernel
theorem e41_5_11 : atom 9 41 11 5=true := by
  apply high (B:=8) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P41

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P41
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e41_6_11 : atom 9 41 11 6=true := by
  apply high (B:=8) (by decide +kernel)
  all_goals decide +kernel
theorem e41_7_11 : atom 9 41 11 7=true := by
  apply high (B:=7) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P41

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P41
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem row11_41 : every 1 7 (atom 9 11 41)=true := (joinEvery (joinEvery (single (f:=atom 9 11 41) e11_1_41) (joinEvery (single (f:=atom 9 11 41) e11_2_41) (single (f:=atom 9 11 41) e11_3_41))) (joinEvery (joinEvery (single (f:=atom 9 11 41) e11_4_41) (single (f:=atom 9 11 41) e11_5_41)) (joinEvery (single (f:=atom 9 11 41) e11_6_41) (single (f:=atom 9 11 41) e11_7_41))))
private theorem row41_11 : every 1 7 (atom 9 41 11)=true := (joinEvery (joinEvery (single (f:=atom 9 41 11) e41_1_11) (joinEvery (single (f:=atom 9 41 11) e41_2_11) (single (f:=atom 9 41 11) e41_3_11))) (joinEvery (joinEvery (single (f:=atom 9 41 11) e41_4_11) (single (f:=atom 9 41 11) e41_5_11)) (joinEvery (single (f:=atom 9 41 11) e41_6_11) (single (f:=atom 9 41 11) e41_7_11))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 41<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*41^b*r^c)≠(σ 1 (512*11^a*41^b*r^c):ℤ) :=
  close (k:=9) (l:=8) (u:=8) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_41 row41_11
end OMA.NineNative245212.FiveTwelveMoving11P41

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P43
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_1_43 : atom 9 11 43 1=true := by
  apply small (Q:=27) (by decide +kernel)
  all_goals decide +kernel
theorem e11_2_43 : atom 9 11 43 2=true := by
  apply small (Q:=49) (by decide +kernel)
  all_goals decide +kernel
theorem e11_3_43 : atom 9 11 43 3=true := by
  apply small (Q:=85) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_4_43 : atom 9 11 43 4=true := by
  apply small (Q:=151) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_5_43 : atom 9 11 43 5=true := by
  apply far (Q:=311) (E:=43) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_6_43 : atom 9 11 43 6=true := by
  apply far (Q:=1250) (E:=47) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_7_43 : atom 9 11 43 7=true := by
  apply high (B:=22) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_8_43 : atom 9 11 43 8=true := by
  apply high (B:=8) (by decide +kernel)
  all_goals decide +kernel
theorem e43_1_11 : atom 9 43 11 1=true := by
  apply high (B:=60) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e43_2_11 : atom 9 43 11 2=true := by
  apply high (B:=16) (by decide +kernel)
  all_goals decide +kernel
theorem e43_3_11 : atom 9 43 11 3=true := by
  apply high (B:=12) (by decide +kernel)
  all_goals decide +kernel
theorem e43_4_11 : atom 9 43 11 4=true := by
  apply high (B:=10) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P43

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P43
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e43_5_11 : atom 9 43 11 5=true := by
  apply high (B:=9) (by decide +kernel)
  all_goals decide +kernel
theorem e43_6_11 : atom 9 43 11 6=true := by
  apply high (B:=8) (by decide +kernel)
  all_goals decide +kernel
theorem e43_7_11 : atom 9 43 11 7=true := by
  apply high (B:=8) (by decide +kernel)
  all_goals decide +kernel
theorem e43_8_11 : atom 9 43 11 8=true := by
  apply high (B:=8) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P43

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P43
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem row11_43 : every 1 8 (atom 9 11 43)=true := (joinEvery (joinEvery (joinEvery (single (f:=atom 9 11 43) e11_1_43) (single (f:=atom 9 11 43) e11_2_43)) (joinEvery (single (f:=atom 9 11 43) e11_3_43) (single (f:=atom 9 11 43) e11_4_43))) (joinEvery (joinEvery (single (f:=atom 9 11 43) e11_5_43) (single (f:=atom 9 11 43) e11_6_43)) (joinEvery (single (f:=atom 9 11 43) e11_7_43) (single (f:=atom 9 11 43) e11_8_43))))
private theorem row43_11 : every 1 8 (atom 9 43 11)=true := (joinEvery (joinEvery (joinEvery (single (f:=atom 9 43 11) e43_1_11) (single (f:=atom 9 43 11) e43_2_11)) (joinEvery (single (f:=atom 9 43 11) e43_3_11) (single (f:=atom 9 43 11) e43_4_11))) (joinEvery (joinEvery (single (f:=atom 9 43 11) e43_5_11) (single (f:=atom 9 43 11) e43_6_11)) (joinEvery (single (f:=atom 9 43 11) e43_7_11) (single (f:=atom 9 43 11) e43_8_11))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 43<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*43^b*r^c)≠(σ 1 (512*11^a*43^b*r^c):ℤ) :=
  close (k:=9) (l:=9) (u:=9) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_43 row43_11
end OMA.NineNative245212.FiveTwelveMoving11P43

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P47
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_1_47 : atom 9 11 47 1=true := by
  apply small (Q:=25) (by decide +kernel)
  all_goals decide +kernel
theorem e11_2_47 : atom 9 11 47 2=true := by
  apply small (Q:=45) (by decide +kernel)
  all_goals decide +kernel
theorem e11_3_47 : atom 9 11 47 3=true := by
  apply small (Q:=73) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_4_47 : atom 9 11 47 4=true := by
  apply small (Q:=116) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_5_47 : atom 9 11 47 5=true := by
  apply far (Q:=191) (E:=26) (by decide +kernel) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_6_47 : atom 9 11 47 6=true := by
  apply far (Q:=354) (E:=29) (by decide +kernel) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_7_47 : atom 9 11 47 7=true := by
  apply far (Q:=986) (E:=50) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_8_47 : atom 9 11 47 8=true := by
  apply high (B:=54) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_9_47 : atom 9 11 47 9=true := by
  apply high (B:=13) (by decide +kernel)
  all_goals decide +kernel
theorem e47_1_11 : atom 9 47 11 1=true := by
  apply high (B:=155) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e47_2_11 : atom 9 47 11 2=true := by
  apply high (B:=22) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e47_3_11 : atom 9 47 11 3=true := by
  apply high (B:=15) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P47

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P47
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e47_4_11 : atom 9 47 11 4=true := by
  apply high (B:=12) (by decide +kernel)
  all_goals decide +kernel
theorem e47_5_11 : atom 9 47 11 5=true := by
  apply high (B:=11) (by decide +kernel)
  all_goals decide +kernel
theorem e47_6_11 : atom 9 47 11 6=true := by
  apply high (B:=10) (by decide +kernel)
  all_goals decide +kernel
theorem e47_7_11 : atom 9 47 11 7=true := by
  apply high (B:=10) (by decide +kernel)
  all_goals decide +kernel
theorem e47_8_11 : atom 9 47 11 8=true := by
  apply high (B:=9) (by decide +kernel)
  all_goals decide +kernel
theorem e47_9_11 : atom 9 47 11 9=true := by
  apply high (B:=9) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P47

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P47
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem row11_47 : every 1 9 (atom 9 11 47)=true := (joinEvery (joinEvery (joinEvery (single (f:=atom 9 11 47) e11_1_47) (single (f:=atom 9 11 47) e11_2_47)) (joinEvery (single (f:=atom 9 11 47) e11_3_47) (single (f:=atom 9 11 47) e11_4_47))) (joinEvery (joinEvery (single (f:=atom 9 11 47) e11_5_47) (single (f:=atom 9 11 47) e11_6_47)) (joinEvery (single (f:=atom 9 11 47) e11_7_47) (joinEvery (single (f:=atom 9 11 47) e11_8_47) (single (f:=atom 9 11 47) e11_9_47)))))
private theorem row47_11 : every 1 9 (atom 9 47 11)=true := (joinEvery (joinEvery (joinEvery (single (f:=atom 9 47 11) e47_1_11) (single (f:=atom 9 47 11) e47_2_11)) (joinEvery (single (f:=atom 9 47 11) e47_3_11) (single (f:=atom 9 47 11) e47_4_11))) (joinEvery (joinEvery (single (f:=atom 9 47 11) e47_5_11) (single (f:=atom 9 47 11) e47_6_11)) (joinEvery (single (f:=atom 9 47 11) e47_7_11) (joinEvery (single (f:=atom 9 47 11) e47_8_11) (single (f:=atom 9 47 11) e47_9_11)))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 47<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*47^b*r^c)≠(σ 1 (512*11^a*47^b*r^c):ℤ) :=
  close (k:=9) (l:=10) (u:=10) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_47 row47_11
end OMA.NineNative245212.FiveTwelveMoving11P47

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P53
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_1_53 : atom 9 11 53 1=true := by
  apply small (Q:=24) (by decide +kernel)
  all_goals decide +kernel
theorem e11_2_53 : atom 9 11 53 2=true := by
  apply small (Q:=40) (by decide +kernel)
  all_goals decide +kernel
theorem e11_3_53 : atom 9 11 53 3=true := by
  apply small (Q:=62) (by decide +kernel)
  all_goals decide +kernel
theorem e11_4_53 : atom 9 11 53 4=true := by
  apply small (Q:=90) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_5_53 : atom 9 11 53 5=true := by
  apply small (Q:=130) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_6_53 : atom 9 11 53 6=true := by
  apply far (Q:=189) (E:=29) (by decide +kernel) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_7_53 : atom 9 11 53 7=true := by
  apply far (Q:=288) (E:=31) (by decide +kernel) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_8_53 : atom 9 11 53 8=true := by
  apply far (Q:=484) (E:=34) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_9_53 : atom 9 11 53 9=true := by
  apply far (Q:=1059) (E:=55) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_10_53 : atom 9 11 53 10=true := by
  apply far (Q:=38280) (E:=59) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_11_53 : atom 9 11 53 11=true := by
  apply high (B:=25) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_12_53 : atom 9 11 53 12=true := by
  apply high (B:=12) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P53

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P53
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e53_1_11 : atom 9 53 11 1=true := by
  apply far (Q:=1811) (E:=69) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e53_2_11 : atom 9 53 11 2=true := by
  apply high (B:=36) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e53_3_11 : atom 9 53 11 3=true := by
  apply high (B:=22) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e53_4_11 : atom 9 53 11 4=true := by
  apply high (B:=18) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e53_5_11 : atom 9 53 11 5=true := by
  apply high (B:=16) (by decide +kernel)
  all_goals decide +kernel
theorem e53_6_11 : atom 9 53 11 6=true := by
  apply high (B:=14) (by decide +kernel)
  all_goals decide +kernel
theorem e53_7_11 : atom 9 53 11 7=true := by
  apply high (B:=13) (by decide +kernel)
  all_goals decide +kernel
theorem e53_8_11 : atom 9 53 11 8=true := by
  apply high (B:=13) (by decide +kernel)
  all_goals decide +kernel
theorem e53_9_11 : atom 9 53 11 9=true := by
  apply high (B:=12) (by decide +kernel)
  all_goals decide +kernel
theorem e53_10_11 : atom 9 53 11 10=true := by
  apply high (B:=12) (by decide +kernel)
  all_goals decide +kernel
theorem e53_11_11 : atom 9 53 11 11=true := by
  apply high (B:=12) (by decide +kernel)
  all_goals decide +kernel
theorem e53_12_11 : atom 9 53 11 12=true := by
  apply high (B:=12) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P53

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P53
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem row11_53 : every 1 12 (atom 9 11 53)=true := (joinEvery (joinEvery (joinEvery (single (f:=atom 9 11 53) e11_1_53) (joinEvery (single (f:=atom 9 11 53) e11_2_53) (single (f:=atom 9 11 53) e11_3_53))) (joinEvery (single (f:=atom 9 11 53) e11_4_53) (joinEvery (single (f:=atom 9 11 53) e11_5_53) (single (f:=atom 9 11 53) e11_6_53)))) (joinEvery (joinEvery (single (f:=atom 9 11 53) e11_7_53) (joinEvery (single (f:=atom 9 11 53) e11_8_53) (single (f:=atom 9 11 53) e11_9_53))) (joinEvery (single (f:=atom 9 11 53) e11_10_53) (joinEvery (single (f:=atom 9 11 53) e11_11_53) (single (f:=atom 9 11 53) e11_12_53)))))
private theorem row53_11 : every 1 12 (atom 9 53 11)=true := (joinEvery (joinEvery (joinEvery (single (f:=atom 9 53 11) e53_1_11) (joinEvery (single (f:=atom 9 53 11) e53_2_11) (single (f:=atom 9 53 11) e53_3_11))) (joinEvery (single (f:=atom 9 53 11) e53_4_11) (joinEvery (single (f:=atom 9 53 11) e53_5_11) (single (f:=atom 9 53 11) e53_6_11)))) (joinEvery (joinEvery (single (f:=atom 9 53 11) e53_7_11) (joinEvery (single (f:=atom 9 53 11) e53_8_11) (single (f:=atom 9 53 11) e53_9_11))) (joinEvery (single (f:=atom 9 53 11) e53_10_11) (joinEvery (single (f:=atom 9 53 11) e53_11_11) (single (f:=atom 9 53 11) e53_12_11)))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 53<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*53^b*r^c)≠(σ 1 (512*11^a*53^b*r^c):ℤ) :=
  close (k:=9) (l:=13) (u:=13) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_53 row53_11
end OMA.NineNative245212.FiveTwelveMoving11P53

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P59
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_1_59 : atom 9 11 59 1=true := by
  apply small (Q:=23) (by decide +kernel)
  all_goals decide +kernel
theorem e11_2_59 : atom 9 11 59 2=true := by
  apply small (Q:=37) (by decide +kernel)
  all_goals decide +kernel
theorem e11_3_59 : atom 9 11 59 3=true := by
  apply small (Q:=55) (by decide +kernel)
  all_goals decide +kernel
theorem e11_4_59 : atom 9 11 59 4=true := by
  apply small (Q:=77) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_5_59 : atom 9 11 59 5=true := by
  apply small (Q:=104) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_6_59 : atom 9 11 59 6=true := by
  apply small (Q:=138) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_7_59 : atom 9 11 59 7=true := by
  apply small (Q:=184) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_8_59 : atom 9 11 59 8=true := by
  apply far (Q:=249) (E:=32) (by decide +kernel) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_9_59 : atom 9 11 59 9=true := by
  apply far (Q:=345) (E:=34) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_10_59 : atom 9 11 59 10=true := by
  apply far (Q:=505) (E:=35) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_11_59 : atom 9 11 59 11=true := by
  apply far (Q:=823) (E:=38) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_12_59 : atom 9 11 59 12=true := by
  apply far (Q:=1756) (E:=62) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P59

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P59
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_13_59 : atom 9 11 59 13=true := by
  apply far (Q:=62929) (E:=67) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_14_59 : atom 9 11 59 14=true := by
  apply high (B:=36) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_15_59 : atom 9 11 59 15=true := by
  apply high (B:=18) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e59_1_11 : atom 9 59 11 1=true := by
  apply far (Q:=665) (E:=69) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e59_2_11 : atom 9 59 11 2=true := by
  apply high (B:=71) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e59_3_11 : atom 9 59 11 3=true := by
  apply high (B:=34) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e59_4_11 : atom 9 59 11 4=true := by
  apply high (B:=26) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e59_5_11 : atom 9 59 11 5=true := by
  apply high (B:=22) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e59_6_11 : atom 9 59 11 6=true := by
  apply high (B:=20) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e59_7_11 : atom 9 59 11 7=true := by
  apply high (B:=19) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e59_8_11 : atom 9 59 11 8=true := by
  apply high (B:=18) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e59_9_11 : atom 9 59 11 9=true := by
  apply high (B:=17) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P59

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P59
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e59_10_11 : atom 9 59 11 10=true := by
  apply high (B:=16) (by decide +kernel)
  all_goals decide +kernel
theorem e59_11_11 : atom 9 59 11 11=true := by
  apply high (B:=16) (by decide +kernel)
  all_goals decide +kernel
theorem e59_12_11 : atom 9 59 11 12=true := by
  apply high (B:=16) (by decide +kernel)
  all_goals decide +kernel
theorem e59_13_11 : atom 9 59 11 13=true := by
  apply high (B:=15) (by decide +kernel)
  all_goals decide +kernel
theorem e59_14_11 : atom 9 59 11 14=true := by
  apply high (B:=15) (by decide +kernel)
  all_goals decide +kernel
theorem e59_15_11 : atom 9 59 11 15=true := by
  apply high (B:=15) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P59

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P59
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem row11_59 : every 1 15 (atom 9 11 59)=true := (joinEvery (joinEvery (joinEvery (single (f:=atom 9 11 59) e11_1_59) (joinEvery (single (f:=atom 9 11 59) e11_2_59) (single (f:=atom 9 11 59) e11_3_59))) (joinEvery (joinEvery (single (f:=atom 9 11 59) e11_4_59) (single (f:=atom 9 11 59) e11_5_59)) (joinEvery (single (f:=atom 9 11 59) e11_6_59) (single (f:=atom 9 11 59) e11_7_59)))) (joinEvery (joinEvery (joinEvery (single (f:=atom 9 11 59) e11_8_59) (single (f:=atom 9 11 59) e11_9_59)) (joinEvery (single (f:=atom 9 11 59) e11_10_59) (single (f:=atom 9 11 59) e11_11_59))) (joinEvery (joinEvery (single (f:=atom 9 11 59) e11_12_59) (single (f:=atom 9 11 59) e11_13_59)) (joinEvery (single (f:=atom 9 11 59) e11_14_59) (single (f:=atom 9 11 59) e11_15_59)))))
private theorem row59_11 : every 1 15 (atom 9 59 11)=true := (joinEvery (joinEvery (joinEvery (single (f:=atom 9 59 11) e59_1_11) (joinEvery (single (f:=atom 9 59 11) e59_2_11) (single (f:=atom 9 59 11) e59_3_11))) (joinEvery (joinEvery (single (f:=atom 9 59 11) e59_4_11) (single (f:=atom 9 59 11) e59_5_11)) (joinEvery (single (f:=atom 9 59 11) e59_6_11) (single (f:=atom 9 59 11) e59_7_11)))) (joinEvery (joinEvery (joinEvery (single (f:=atom 9 59 11) e59_8_11) (single (f:=atom 9 59 11) e59_9_11)) (joinEvery (single (f:=atom 9 59 11) e59_10_11) (single (f:=atom 9 59 11) e59_11_11))) (joinEvery (joinEvery (single (f:=atom 9 59 11) e59_12_11) (single (f:=atom 9 59 11) e59_13_11)) (joinEvery (single (f:=atom 9 59 11) e59_14_11) (single (f:=atom 9 59 11) e59_15_11)))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 59<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*59^b*r^c)≠(σ 1 (512*11^a*59^b*r^c):ℤ) :=
  close (k:=9) (l:=16) (u:=16) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_59 row59_11
end OMA.NineNative245212.FiveTwelveMoving11P59

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P61
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_1_61 : atom 9 11 61 1=true := by
  apply small (Q:=23) (by decide +kernel)
  all_goals decide +kernel
theorem e11_2_61 : atom 9 11 61 2=true := by
  apply small (Q:=37) (by decide +kernel)
  all_goals decide +kernel
theorem e11_3_61 : atom 9 11 61 3=true := by
  apply small (Q:=53) (by decide +kernel)
  all_goals decide +kernel
theorem e11_4_61 : atom 9 11 61 4=true := by
  apply small (Q:=73) (by decide +kernel)
  all_goals decide +kernel
theorem e11_5_61 : atom 9 11 61 5=true := by
  apply small (Q:=98) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_6_61 : atom 9 11 61 6=true := by
  apply small (Q:=128) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_7_61 : atom 9 11 61 7=true := by
  apply small (Q:=167) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_8_61 : atom 9 11 61 8=true := by
  apply far (Q:=218) (E:=32) (by decide +kernel) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_9_61 : atom 9 11 61 9=true := by
  apply far (Q:=289) (E:=32) (by decide +kernel) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_10_61 : atom 9 11 61 10=true := by
  apply far (Q:=393) (E:=35) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_11_61 : atom 9 11 61 11=true := by
  apply far (Q:=562) (E:=38) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_12_61 : atom 9 11 61 12=true := by
  apply far (Q:=881) (E:=62) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P61

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P61
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_13_61 : atom 9 11 61 13=true := by
  apply far (Q:=1721) (E:=65) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_14_61 : atom 9 11 61 14=true := by
  apply far (Q:=9850) (E:=68) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_15_61 : atom 9 11 61 15=true := by
  apply high (B:=51) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_16_61 : atom 9 11 61 16=true := by
  apply high (B:=23) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e61_1_11 : atom 9 61 11 1=true := by
  apply far (Q:=562) (E:=69) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e61_2_11 : atom 9 61 11 2=true := by
  apply high (B:=97) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e61_3_11 : atom 9 61 11 3=true := by
  apply high (B:=40) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e61_4_11 : atom 9 61 11 4=true := by
  apply high (B:=29) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e61_5_11 : atom 9 61 11 5=true := by
  apply high (B:=25) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e61_6_11 : atom 9 61 11 6=true := by
  apply high (B:=22) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e61_7_11 : atom 9 61 11 7=true := by
  apply high (B:=21) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e61_8_11 : atom 9 61 11 8=true := by
  apply high (B:=20) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P61

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P61
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e61_9_11 : atom 9 61 11 9=true := by
  apply high (B:=19) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e61_10_11 : atom 9 61 11 10=true := by
  apply high (B:=18) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e61_11_11 : atom 9 61 11 11=true := by
  apply high (B:=18) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e61_12_11 : atom 9 61 11 12=true := by
  apply high (B:=17) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e61_13_11 : atom 9 61 11 13=true := by
  apply high (B:=17) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e61_14_11 : atom 9 61 11 14=true := by
  apply high (B:=17) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e61_15_11 : atom 9 61 11 15=true := by
  apply high (B:=17) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e61_16_11 : atom 9 61 11 16=true := by
  apply high (B:=16) (by decide +kernel)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P61

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P61
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem row11_61 : every 1 16 (atom 9 11 61)=true := (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 9 11 61) e11_1_61) (single (f:=atom 9 11 61) e11_2_61)) (joinEvery (single (f:=atom 9 11 61) e11_3_61) (single (f:=atom 9 11 61) e11_4_61))) (joinEvery (joinEvery (single (f:=atom 9 11 61) e11_5_61) (single (f:=atom 9 11 61) e11_6_61)) (joinEvery (single (f:=atom 9 11 61) e11_7_61) (single (f:=atom 9 11 61) e11_8_61)))) (joinEvery (joinEvery (joinEvery (single (f:=atom 9 11 61) e11_9_61) (single (f:=atom 9 11 61) e11_10_61)) (joinEvery (single (f:=atom 9 11 61) e11_11_61) (single (f:=atom 9 11 61) e11_12_61))) (joinEvery (joinEvery (single (f:=atom 9 11 61) e11_13_61) (single (f:=atom 9 11 61) e11_14_61)) (joinEvery (single (f:=atom 9 11 61) e11_15_61) (single (f:=atom 9 11 61) e11_16_61)))))
private theorem row61_11 : every 1 16 (atom 9 61 11)=true := (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 9 61 11) e61_1_11) (single (f:=atom 9 61 11) e61_2_11)) (joinEvery (single (f:=atom 9 61 11) e61_3_11) (single (f:=atom 9 61 11) e61_4_11))) (joinEvery (joinEvery (single (f:=atom 9 61 11) e61_5_11) (single (f:=atom 9 61 11) e61_6_11)) (joinEvery (single (f:=atom 9 61 11) e61_7_11) (single (f:=atom 9 61 11) e61_8_11)))) (joinEvery (joinEvery (joinEvery (single (f:=atom 9 61 11) e61_9_11) (single (f:=atom 9 61 11) e61_10_11)) (joinEvery (single (f:=atom 9 61 11) e61_11_11) (single (f:=atom 9 61 11) e61_12_11))) (joinEvery (joinEvery (single (f:=atom 9 61 11) e61_13_11) (single (f:=atom 9 61 11) e61_14_11)) (joinEvery (single (f:=atom 9 61 11) e61_15_11) (single (f:=atom 9 61 11) e61_16_11)))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 61<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*61^b*r^c)≠(σ 1 (512*11^a*61^b*r^c):ℤ) :=
  close (k:=9) (l:=17) (u:=17) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_61 row61_11
end OMA.NineNative245212.FiveTwelveMoving11P61

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P67
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e11_1_67 : OMA.RankThreeFlexibleRows245212.No 9 11 1 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=22) (by decide +kernel)
  all_goals decide +kernel
theorem e11_2_67 : OMA.RankThreeFlexibleRows245212.No 9 11 2 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=35) (by decide +kernel)
  all_goals decide +kernel
theorem e11_3_67 : OMA.RankThreeFlexibleRows245212.No 9 11 3 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=49) (by decide +kernel)
  all_goals decide +kernel
theorem e11_4_67 : OMA.RankThreeFlexibleRows245212.No 9 11 4 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=66) (by decide +kernel)
  all_goals decide +kernel
theorem e11_5_67 : OMA.RankThreeFlexibleRows245212.No 9 11 5 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=85) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_6_67 : OMA.RankThreeFlexibleRows245212.No 9 11 6 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=108) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_7_67 : OMA.RankThreeFlexibleRows245212.No 9 11 7 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=134) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_8_67 : OMA.RankThreeFlexibleRows245212.No 9 11 8 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=165) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_9_67 : OMA.RankThreeFlexibleRows245212.No 9 11 9 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=202) (E:=32) (by decide +kernel) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_10_67 : OMA.RankThreeFlexibleRows245212.No 9 11 10 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=248) (E:=35) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_11_67 : OMA.RankThreeFlexibleRows245212.No 9 11 11 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=306) (E:=35) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_12_67 : OMA.RankThreeFlexibleRows245212.No 9 11 12 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=381) (E:=38) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P67

end

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1 : every 1 160 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at161 : every 161 320 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at321 : every 321 480 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at481 : every 481 640 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at641 : every 641 800 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at801 : every 801 960 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at961 : every 961 1120 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1121 : every 1121 1280 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1281 : every 1281 1440 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1441 : every 1441 1600 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1601 : every 1601 1760 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1761 : every 1761 1920 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1921 : every 1921 2080 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at2081 : every 2081 2240 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at2241 : every 2241 2400 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at2401 : every 2401 2560 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at2561 : every 2561 2720 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at2721 : every 2721 2880 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at2881 : every 2881 3040 (verify 9 67 2 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at3041 : every 3041 3051 (verify 9 67 2 11)=true := by
  iterate 1 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS67E2P11

namespace OMA.NineFlexS67E2P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open OMA.RankThreeMiddle245212 (joinEvery)
theorem reject : OMA.RankThreeFlexibleRows245212.No 9 67 2 11 := by
  apply OMA.RankThreeFlexibleRows245212.fast (cap:=3051) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact (joinEvery (joinEvery (joinEvery (joinEvery at1 at161) (joinEvery at321 (joinEvery at481 at641))) (joinEvery (joinEvery at801 at961) (joinEvery at1121 (joinEvery at1281 at1441)))) (joinEvery (joinEvery (joinEvery at1601 at1761) (joinEvery at1921 (joinEvery at2081 at2241))) (joinEvery (joinEvery at2401 at2561) (joinEvery at2721 (joinEvery at2881 at3041)))))
end OMA.NineFlexS67E2P11

section

namespace OMA.NineNative245212.FiveTwelveMoving11P67
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e11_13_67 : OMA.RankThreeFlexibleRows245212.No 9 11 13 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=483) (E:=41) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_14_67 : OMA.RankThreeFlexibleRows245212.No 9 11 14 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=628) (E:=67) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_15_67 : OMA.RankThreeFlexibleRows245212.No 9 11 15 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=852) (E:=70) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_16_67 : OMA.RankThreeFlexibleRows245212.No 9 11 16 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1244) (E:=72) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_17_67 : OMA.RankThreeFlexibleRows245212.No 9 11 17 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=2105) (E:=75) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_18_67 : OMA.RankThreeFlexibleRows245212.No 9 11 18 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=5524) (E:=78) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_19_67 : OMA.RankThreeFlexibleRows245212.No 9 11 19 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=180) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_20_67 : OMA.RankThreeFlexibleRows245212.No 9 11 20 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=45) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_21_67 : OMA.RankThreeFlexibleRows245212.No 9 11 21 67 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=67) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=27) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_1_11 : OMA.RankThreeFlexibleRows245212.No 9 67 1 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=399) (E:=69) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_2_11 : OMA.RankThreeFlexibleRows245212.No 9 67 2 11 := by
  exact OMA.NineFlexS67E2P11.reject
theorem e67_3_11 : OMA.RankThreeFlexibleRows245212.No 9 67 3 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=75) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P67

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P67
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e67_4_11 : OMA.RankThreeFlexibleRows245212.No 9 67 4 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=47) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_5_11 : OMA.RankThreeFlexibleRows245212.No 9 67 5 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=37) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_6_11 : OMA.RankThreeFlexibleRows245212.No 9 67 6 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=33) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_7_11 : OMA.RankThreeFlexibleRows245212.No 9 67 7 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=30) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_8_11 : OMA.RankThreeFlexibleRows245212.No 9 67 8 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=28) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_9_11 : OMA.RankThreeFlexibleRows245212.No 9 67 9 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=26) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_10_11 : OMA.RankThreeFlexibleRows245212.No 9 67 10 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=25) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_11_11 : OMA.RankThreeFlexibleRows245212.No 9 67 11 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=25) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_12_11 : OMA.RankThreeFlexibleRows245212.No 9 67 12 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=24) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_13_11 : OMA.RankThreeFlexibleRows245212.No 9 67 13 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=23) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_14_11 : OMA.RankThreeFlexibleRows245212.No 9 67 14 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=23) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_15_11 : OMA.RankThreeFlexibleRows245212.No 9 67 15 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=23) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P67

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P67
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e67_16_11 : OMA.RankThreeFlexibleRows245212.No 9 67 16 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=22) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_17_11 : OMA.RankThreeFlexibleRows245212.No 9 67 17 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=22) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_18_11 : OMA.RankThreeFlexibleRows245212.No 9 67 18 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=22) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_19_11 : OMA.RankThreeFlexibleRows245212.No 9 67 19 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=22) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_20_11 : OMA.RankThreeFlexibleRows245212.No 9 67 20 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=21) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e67_21_11 : OMA.RankThreeFlexibleRows245212.No 9 67 21 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=67) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=21) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P67

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P67
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem exclude {r a b c : ℕ} (pr:r.Prime) (large:67<r) (ap:0<a) (bp:0<b) (cp:0<c) :
    OeisA245212.a (512*11^a*67^b*r^c)≠(σ 1 (512*11^a*67^b*r^c):ℤ) := by
  apply OMA.RankThreeFlexibleRows245212.close (k:=9) (l:=22) (u:=22) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel)
  · intro j jp ju
    interval_cases j
    · exact e11_1_67
    · exact e11_2_67
    · exact e11_3_67
    · exact e11_4_67
    · exact e11_5_67
    · exact e11_6_67
    · exact e11_7_67
    · exact e11_8_67
    · exact e11_9_67
    · exact e11_10_67
    · exact e11_11_67
    · exact e11_12_67
    · exact e11_13_67
    · exact e11_14_67
    · exact e11_15_67
    · exact e11_16_67
    · exact e11_17_67
    · exact e11_18_67
    · exact e11_19_67
    · exact e11_20_67
    · exact e11_21_67
  · intro j jp ju
    interval_cases j
    · exact e67_1_11
    · exact e67_2_11
    · exact e67_3_11
    · exact e67_4_11
    · exact e67_5_11
    · exact e67_6_11
    · exact e67_7_11
    · exact e67_8_11
    · exact e67_9_11
    · exact e67_10_11
    · exact e67_11_11
    · exact e67_12_11
    · exact e67_13_11
    · exact e67_14_11
    · exact e67_15_11
    · exact e67_16_11
    · exact e67_17_11
    · exact e67_18_11
    · exact e67_19_11
    · exact e67_20_11
    · exact e67_21_11
end OMA.NineNative245212.FiveTwelveMoving11P67

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P71
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_1_71 : atom 9 11 71 1=true := by
  apply small (Q:=21) (by decide +kernel)
  all_goals decide +kernel
theorem e11_2_71 : atom 9 11 71 2=true := by
  apply small (Q:=34) (by decide +kernel)
  all_goals decide +kernel
theorem e11_3_71 : atom 9 11 71 3=true := by
  apply small (Q:=47) (by decide +kernel)
  all_goals decide +kernel
theorem e11_4_71 : atom 9 11 71 4=true := by
  apply small (Q:=63) (by decide +kernel)
  all_goals decide +kernel
theorem e11_5_71 : atom 9 11 71 5=true := by
  apply small (Q:=80) (by decide +kernel)
  all_goals decide +kernel
theorem e11_6_71 : atom 9 11 71 6=true := by
  apply small (Q:=99) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_7_71 : atom 9 11 71 7=true := by
  apply small (Q:=120) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_8_71 : atom 9 11 71 8=true := by
  apply small (Q:=144) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_9_71 : atom 9 11 71 9=true := by
  apply small (Q:=172) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_10_71 : atom 9 11 71 10=true := by
  apply far (Q:=205) (E:=33) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_11_71 : atom 9 11 71 11=true := by
  apply far (Q:=242) (E:=35) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_12_71 : atom 9 11 71 12=true := by
  apply far (Q:=287) (E:=38) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P71

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P71
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_13_71 : atom 9 11 71 13=true := by
  apply far (Q:=342) (E:=38) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_14_71 : atom 9 11 71 14=true := by
  apply far (Q:=409) (E:=41) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_15_71 : atom 9 11 71 15=true := by
  apply far (Q:=493) (E:=44) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_16_71 : atom 9 11 71 16=true := by
  apply far (Q:=604) (E:=72) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_17_71 : atom 9 11 71 17=true := by
  apply far (Q:=753) (E:=75) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_18_71 : atom 9 11 71 18=true := by
  apply far (Q:=967) (E:=77) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_19_71 : atom 9 11 71 19=true := by
  apply far (Q:=1299) (E:=80) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_20_71 : atom 9 11 71 20=true := by
  apply far (Q:=1885) (E:=83) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_21_71 : atom 9 11 71 21=true := by
  apply far (Q:=3195) (E:=85) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_22_71 : atom 9 11 71 22=true := by
  apply far (Q:=8733) (E:=90) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_23_71 : atom 9 11 71 23=true := by
  apply high (B:=210) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_24_71 : atom 9 11 71 24=true := by
  apply high (B:=59) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P71

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P71
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_25_71 : atom 9 11 71 25=true := by
  apply high (B:=35) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_1_11 : atom 9 71 11 1=true := by
  apply far (Q:=342) (E:=69) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_2_11 : atom 9 71 11 2=true := by
  apply far (Q:=1885) (E:=83) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_3_11 : atom 9 71 11 3=true := by
  apply high (B:=149) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_4_11 : atom 9 71 11 4=true := by
  apply high (B:=71) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_5_11 : atom 9 71 11 5=true := by
  apply high (B:=52) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_6_11 : atom 9 71 11 6=true := by
  apply high (B:=44) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_7_11 : atom 9 71 11 7=true := by
  apply high (B:=39) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_8_11 : atom 9 71 11 8=true := by
  apply high (B:=36) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_9_11 : atom 9 71 11 9=true := by
  apply high (B:=34) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_10_11 : atom 9 71 11 10=true := by
  apply high (B:=33) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_11_11 : atom 9 71 11 11=true := by
  apply high (B:=31) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P71

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P71
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e71_12_11 : atom 9 71 11 12=true := by
  apply high (B:=30) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_13_11 : atom 9 71 11 13=true := by
  apply high (B:=30) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_14_11 : atom 9 71 11 14=true := by
  apply high (B:=29) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_15_11 : atom 9 71 11 15=true := by
  apply high (B:=28) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_16_11 : atom 9 71 11 16=true := by
  apply high (B:=28) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_17_11 : atom 9 71 11 17=true := by
  apply high (B:=28) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_18_11 : atom 9 71 11 18=true := by
  apply high (B:=27) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_19_11 : atom 9 71 11 19=true := by
  apply high (B:=27) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_20_11 : atom 9 71 11 20=true := by
  apply high (B:=27) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_21_11 : atom 9 71 11 21=true := by
  apply high (B:=26) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_22_11 : atom 9 71 11 22=true := by
  apply high (B:=26) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_23_11 : atom 9 71 11 23=true := by
  apply high (B:=26) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P71

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P71
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e71_24_11 : atom 9 71 11 24=true := by
  apply high (B:=26) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e71_25_11 : atom 9 71 11 25=true := by
  apply high (B:=26) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P71

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P71
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem row11_71 : every 1 25 (atom 9 11 71)=true := (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 9 11 71) e11_1_71) (joinEvery (single (f:=atom 9 11 71) e11_2_71) (single (f:=atom 9 11 71) e11_3_71))) (joinEvery (single (f:=atom 9 11 71) e11_4_71) (joinEvery (single (f:=atom 9 11 71) e11_5_71) (single (f:=atom 9 11 71) e11_6_71)))) (joinEvery (joinEvery (single (f:=atom 9 11 71) e11_7_71) (joinEvery (single (f:=atom 9 11 71) e11_8_71) (single (f:=atom 9 11 71) e11_9_71))) (joinEvery (single (f:=atom 9 11 71) e11_10_71) (joinEvery (single (f:=atom 9 11 71) e11_11_71) (single (f:=atom 9 11 71) e11_12_71))))) (joinEvery (joinEvery (joinEvery (single (f:=atom 9 11 71) e11_13_71) (joinEvery (single (f:=atom 9 11 71) e11_14_71) (single (f:=atom 9 11 71) e11_15_71))) (joinEvery (single (f:=atom 9 11 71) e11_16_71) (joinEvery (single (f:=atom 9 11 71) e11_17_71) (single (f:=atom 9 11 71) e11_18_71)))) (joinEvery (joinEvery (single (f:=atom 9 11 71) e11_19_71) (joinEvery (single (f:=atom 9 11 71) e11_20_71) (single (f:=atom 9 11 71) e11_21_71))) (joinEvery (joinEvery (single (f:=atom 9 11 71) e11_22_71) (single (f:=atom 9 11 71) e11_23_71)) (joinEvery (single (f:=atom 9 11 71) e11_24_71) (single (f:=atom 9 11 71) e11_25_71))))))
private theorem row71_11 : every 1 25 (atom 9 71 11)=true := (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 9 71 11) e71_1_11) (joinEvery (single (f:=atom 9 71 11) e71_2_11) (single (f:=atom 9 71 11) e71_3_11))) (joinEvery (single (f:=atom 9 71 11) e71_4_11) (joinEvery (single (f:=atom 9 71 11) e71_5_11) (single (f:=atom 9 71 11) e71_6_11)))) (joinEvery (joinEvery (single (f:=atom 9 71 11) e71_7_11) (joinEvery (single (f:=atom 9 71 11) e71_8_11) (single (f:=atom 9 71 11) e71_9_11))) (joinEvery (single (f:=atom 9 71 11) e71_10_11) (joinEvery (single (f:=atom 9 71 11) e71_11_11) (single (f:=atom 9 71 11) e71_12_11))))) (joinEvery (joinEvery (joinEvery (single (f:=atom 9 71 11) e71_13_11) (joinEvery (single (f:=atom 9 71 11) e71_14_11) (single (f:=atom 9 71 11) e71_15_11))) (joinEvery (single (f:=atom 9 71 11) e71_16_11) (joinEvery (single (f:=atom 9 71 11) e71_17_11) (single (f:=atom 9 71 11) e71_18_11)))) (joinEvery (joinEvery (single (f:=atom 9 71 11) e71_19_11) (joinEvery (single (f:=atom 9 71 11) e71_20_11) (single (f:=atom 9 71 11) e71_21_11))) (joinEvery (joinEvery (single (f:=atom 9 71 11) e71_22_11) (single (f:=atom 9 71 11) e71_23_11)) (joinEvery (single (f:=atom 9 71 11) e71_24_11) (single (f:=atom 9 71 11) e71_25_11))))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 71<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*71^b*r^c)≠(σ 1 (512*11^a*71^b*r^c):ℤ) :=
  close (k:=9) (l:=26) (u:=26) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_71 row71_11
end OMA.NineNative245212.FiveTwelveMoving11P71

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P73
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_1_73 : atom 9 11 73 1=true := by
  apply small (Q:=21) (by decide +kernel)
  all_goals decide +kernel
theorem e11_2_73 : atom 9 11 73 2=true := by
  apply small (Q:=33) (by decide +kernel)
  all_goals decide +kernel
theorem e11_3_73 : atom 9 11 73 3=true := by
  apply small (Q:=47) (by decide +kernel)
  all_goals decide +kernel
theorem e11_4_73 : atom 9 11 73 4=true := by
  apply small (Q:=61) (by decide +kernel)
  all_goals decide +kernel
theorem e11_5_73 : atom 9 11 73 5=true := by
  apply small (Q:=77) (by decide +kernel)
  all_goals decide +kernel
theorem e11_6_73 : atom 9 11 73 6=true := by
  apply small (Q:=95) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_7_73 : atom 9 11 73 7=true := by
  apply small (Q:=115) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_8_73 : atom 9 11 73 8=true := by
  apply small (Q:=137) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_9_73 : atom 9 11 73 9=true := by
  apply small (Q:=161) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_10_73 : atom 9 11 73 10=true := by
  apply small (Q:=189) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_11_73 : atom 9 11 73 11=true := by
  apply far (Q:=221) (E:=35) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_12_73 : atom 9 11 73 12=true := by
  apply far (Q:=258) (E:=38) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P73

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P73
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_13_73 : atom 9 11 73 13=true := by
  apply far (Q:=301) (E:=38) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_14_73 : atom 9 11 73 14=true := by
  apply far (Q:=352) (E:=41) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_15_73 : atom 9 11 73 15=true := by
  apply far (Q:=414) (E:=43) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_16_73 : atom 9 11 73 16=true := by
  apply far (Q:=488) (E:=44) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_17_73 : atom 9 11 73 17=true := by
  apply far (Q:=582) (E:=75) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_18_73 : atom 9 11 73 18=true := by
  apply far (Q:=701) (E:=77) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_19_73 : atom 9 11 73 19=true := by
  apply far (Q:=861) (E:=80) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_20_73 : atom 9 11 73 20=true := by
  apply far (Q:=1085) (E:=83) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_21_73 : atom 9 11 73 21=true := by
  apply far (Q:=1420) (E:=85) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_22_73 : atom 9 11 73 22=true := by
  apply far (Q:=1977) (E:=88) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_23_73 : atom 9 11 73 23=true := by
  apply far (Q:=3088) (E:=92) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_24_73 : atom 9 11 73 24=true := by
  apply far (Q:=6388) (E:=95) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P73

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P73
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_25_73 : atom 9 11 73 25=true := by
  apply far (Q:=480312) (E:=119) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_26_73 : atom 9 11 73 26=true := by
  apply high (B:=97) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_27_73 : atom 9 11 73 27=true := by
  apply high (B:=49) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_28_73 : atom 9 11 73 28=true := by
  apply high (B:=33) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_1_11 : atom 9 73 11 1=true := by
  apply far (Q:=321) (E:=69) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_2_11 : atom 9 73 11 2=true := by
  apply far (Q:=1268) (E:=83) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_3_11 : atom 9 73 11 3=true := by
  apply high (B:=266) (by decide +kernel)
  iterate 5 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_4_11 : atom 9 73 11 4=true := by
  apply high (B:=92) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_5_11 : atom 9 73 11 5=true := by
  apply high (B:=64) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_6_11 : atom 9 73 11 6=true := by
  apply high (B:=52) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_7_11 : atom 9 73 11 7=true := by
  apply high (B:=46) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_8_11 : atom 9 73 11 8=true := by
  apply high (B:=42) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P73

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P73
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e73_9_11 : atom 9 73 11 9=true := by
  apply high (B:=39) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_10_11 : atom 9 73 11 10=true := by
  apply high (B:=37) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_11_11 : atom 9 73 11 11=true := by
  apply high (B:=36) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_12_11 : atom 9 73 11 12=true := by
  apply high (B:=34) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_13_11 : atom 9 73 11 13=true := by
  apply high (B:=34) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_14_11 : atom 9 73 11 14=true := by
  apply high (B:=33) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_15_11 : atom 9 73 11 15=true := by
  apply high (B:=32) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_16_11 : atom 9 73 11 16=true := by
  apply high (B:=32) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_17_11 : atom 9 73 11 17=true := by
  apply high (B:=31) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_18_11 : atom 9 73 11 18=true := by
  apply high (B:=31) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_19_11 : atom 9 73 11 19=true := by
  apply high (B:=30) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_20_11 : atom 9 73 11 20=true := by
  apply high (B:=30) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P73

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P73
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e73_21_11 : atom 9 73 11 21=true := by
  apply high (B:=30) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_22_11 : atom 9 73 11 22=true := by
  apply high (B:=29) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_23_11 : atom 9 73 11 23=true := by
  apply high (B:=29) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_24_11 : atom 9 73 11 24=true := by
  apply high (B:=29) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_25_11 : atom 9 73 11 25=true := by
  apply high (B:=29) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_26_11 : atom 9 73 11 26=true := by
  apply high (B:=29) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_27_11 : atom 9 73 11 27=true := by
  apply high (B:=28) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e73_28_11 : atom 9 73 11 28=true := by
  apply high (B:=28) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P73

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P73
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem row11_73 : every 1 28 (atom 9 11 73)=true := (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 9 11 73) e11_1_73) (joinEvery (single (f:=atom 9 11 73) e11_2_73) (single (f:=atom 9 11 73) e11_3_73))) (joinEvery (joinEvery (single (f:=atom 9 11 73) e11_4_73) (single (f:=atom 9 11 73) e11_5_73)) (joinEvery (single (f:=atom 9 11 73) e11_6_73) (single (f:=atom 9 11 73) e11_7_73)))) (joinEvery (joinEvery (single (f:=atom 9 11 73) e11_8_73) (joinEvery (single (f:=atom 9 11 73) e11_9_73) (single (f:=atom 9 11 73) e11_10_73))) (joinEvery (joinEvery (single (f:=atom 9 11 73) e11_11_73) (single (f:=atom 9 11 73) e11_12_73)) (joinEvery (single (f:=atom 9 11 73) e11_13_73) (single (f:=atom 9 11 73) e11_14_73))))) (joinEvery (joinEvery (joinEvery (single (f:=atom 9 11 73) e11_15_73) (joinEvery (single (f:=atom 9 11 73) e11_16_73) (single (f:=atom 9 11 73) e11_17_73))) (joinEvery (joinEvery (single (f:=atom 9 11 73) e11_18_73) (single (f:=atom 9 11 73) e11_19_73)) (joinEvery (single (f:=atom 9 11 73) e11_20_73) (single (f:=atom 9 11 73) e11_21_73)))) (joinEvery (joinEvery (single (f:=atom 9 11 73) e11_22_73) (joinEvery (single (f:=atom 9 11 73) e11_23_73) (single (f:=atom 9 11 73) e11_24_73))) (joinEvery (joinEvery (single (f:=atom 9 11 73) e11_25_73) (single (f:=atom 9 11 73) e11_26_73)) (joinEvery (single (f:=atom 9 11 73) e11_27_73) (single (f:=atom 9 11 73) e11_28_73))))))
private theorem row73_11 : every 1 28 (atom 9 73 11)=true := (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 9 73 11) e73_1_11) (joinEvery (single (f:=atom 9 73 11) e73_2_11) (single (f:=atom 9 73 11) e73_3_11))) (joinEvery (joinEvery (single (f:=atom 9 73 11) e73_4_11) (single (f:=atom 9 73 11) e73_5_11)) (joinEvery (single (f:=atom 9 73 11) e73_6_11) (single (f:=atom 9 73 11) e73_7_11)))) (joinEvery (joinEvery (single (f:=atom 9 73 11) e73_8_11) (joinEvery (single (f:=atom 9 73 11) e73_9_11) (single (f:=atom 9 73 11) e73_10_11))) (joinEvery (joinEvery (single (f:=atom 9 73 11) e73_11_11) (single (f:=atom 9 73 11) e73_12_11)) (joinEvery (single (f:=atom 9 73 11) e73_13_11) (single (f:=atom 9 73 11) e73_14_11))))) (joinEvery (joinEvery (joinEvery (single (f:=atom 9 73 11) e73_15_11) (joinEvery (single (f:=atom 9 73 11) e73_16_11) (single (f:=atom 9 73 11) e73_17_11))) (joinEvery (joinEvery (single (f:=atom 9 73 11) e73_18_11) (single (f:=atom 9 73 11) e73_19_11)) (joinEvery (single (f:=atom 9 73 11) e73_20_11) (single (f:=atom 9 73 11) e73_21_11)))) (joinEvery (joinEvery (single (f:=atom 9 73 11) e73_22_11) (joinEvery (single (f:=atom 9 73 11) e73_23_11) (single (f:=atom 9 73 11) e73_24_11))) (joinEvery (joinEvery (single (f:=atom 9 73 11) e73_25_11) (single (f:=atom 9 73 11) e73_26_11)) (joinEvery (single (f:=atom 9 73 11) e73_27_11) (single (f:=atom 9 73 11) e73_28_11))))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 73<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*73^b*r^c)≠(σ 1 (512*11^a*73^b*r^c):ℤ) :=
  close (k:=9) (l:=29) (u:=29) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_73 row73_11
end OMA.NineNative245212.FiveTwelveMoving11P73

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P79
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_1_79 : atom 9 11 79 1=true := by
  apply small (Q:=21) (by decide +kernel)
  all_goals decide +kernel
theorem e11_2_79 : atom 9 11 79 2=true := by
  apply small (Q:=32) (by decide +kernel)
  all_goals decide +kernel
theorem e11_3_79 : atom 9 11 79 3=true := by
  apply small (Q:=44) (by decide +kernel)
  all_goals decide +kernel
theorem e11_4_79 : atom 9 11 79 4=true := by
  apply small (Q:=57) (by decide +kernel)
  all_goals decide +kernel
theorem e11_5_79 : atom 9 11 79 5=true := by
  apply small (Q:=71) (by decide +kernel)
  all_goals decide +kernel
theorem e11_6_79 : atom 9 11 79 6=true := by
  apply small (Q:=86) (by decide +kernel)
  all_goals decide +kernel
theorem e11_7_79 : atom 9 11 79 7=true := by
  apply small (Q:=102) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_8_79 : atom 9 11 79 8=true := by
  apply small (Q:=119) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_9_79 : atom 9 11 79 9=true := by
  apply small (Q:=138) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_10_79 : atom 9 11 79 10=true := by
  apply small (Q:=158) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_11_79 : atom 9 11 79 11=true := by
  apply small (Q:=179) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_12_79 : atom 9 11 79 12=true := by
  apply small (Q:=203) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P79

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P79
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_13_79 : atom 9 11 79 13=true := by
  apply far (Q:=229) (E:=38) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_14_79 : atom 9 11 79 14=true := by
  apply far (Q:=257) (E:=41) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_15_79 : atom 9 11 79 15=true := by
  apply far (Q:=288) (E:=41) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_16_79 : atom 9 11 79 16=true := by
  apply far (Q:=322) (E:=44) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_17_79 : atom 9 11 79 17=true := by
  apply far (Q:=361) (E:=44) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_18_79 : atom 9 11 79 18=true := by
  apply far (Q:=403) (E:=47) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_19_79 : atom 9 11 79 19=true := by
  apply far (Q:=451) (E:=50) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_20_79 : atom 9 11 79 20=true := by
  apply far (Q:=506) (E:=82) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_21_79 : atom 9 11 79 21=true := by
  apply far (Q:=569) (E:=85) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_22_79 : atom 9 11 79 22=true := by
  apply far (Q:=641) (E:=87) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_23_79 : atom 9 11 79 23=true := by
  apply far (Q:=726) (E:=90) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_24_79 : atom 9 11 79 24=true := by
  apply far (Q:=826) (E:=93) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P79

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P79
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_25_79 : atom 9 11 79 25=true := by
  apply far (Q:=947) (E:=95) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_26_79 : atom 9 11 79 26=true := by
  apply far (Q:=1095) (E:=98) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_27_79 : atom 9 11 79 27=true := by
  apply far (Q:=1281) (E:=100) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_28_79 : atom 9 11 79 28=true := by
  apply far (Q:=1522) (E:=103) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_29_79 : atom 9 11 79 29=true := by
  apply far (Q:=1846) (E:=107) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_30_79 : atom 9 11 79 30=true := by
  apply far (Q:=2305) (E:=110) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_31_79 : atom 9 11 79 31=true := by
  apply far (Q:=3006) (E:=112) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_32_79 : atom 9 11 79 32=true := by
  apply far (Q:=4207) (E:=115) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_33_79 : atom 9 11 79 33=true := by
  apply far (Q:=6742) (E:=118) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_34_79 : atom 9 11 79 34=true := by
  apply far (Q:=15615) (E:=120) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P79

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P79
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_35_79 : atom 9 11 79 35=true := by
  apply high (B:=823) (by decide +kernel)
  iterate 6 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P79

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P79
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e11_36_79 : atom 9 11 79 36=true := by
  apply high (B:=140) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_37_79 : atom 9 11 79 37=true := by
  apply high (B:=78) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_38_79 : atom 9 11 79 38=true := by
  apply high (B:=54) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_39_79 : atom 9 11 79 39=true := by
  apply high (B:=42) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_1_11 : atom 9 79 11 1=true := by
  apply far (Q:=275) (E:=69) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_2_11 : atom 9 79 11 2=true := by
  apply far (Q:=673) (E:=83) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_3_11 : atom 9 79 11 3=true := by
  apply far (Q:=2421) (E:=97) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P79

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P79
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e79_4_11 : atom 9 79 11 4=true := by
  apply high (B:=434) (by decide +kernel)
  iterate 5 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P79

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P79
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e79_5_11 : atom 9 79 11 5=true := by
  apply high (B:=150) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_6_11 : atom 9 79 11 6=true := by
  apply high (B:=102) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_7_11 : atom 9 79 11 7=true := by
  apply high (B:=82) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_8_11 : atom 9 79 11 8=true := by
  apply high (B:=71) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_9_11 : atom 9 79 11 9=true := by
  apply high (B:=65) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_10_11 : atom 9 79 11 10=true := by
  apply high (B:=60) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_11_11 : atom 9 79 11 11=true := by
  apply high (B:=56) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_12_11 : atom 9 79 11 12=true := by
  apply high (B:=54) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_13_11 : atom 9 79 11 13=true := by
  apply high (B:=52) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_14_11 : atom 9 79 11 14=true := by
  apply high (B:=50) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_15_11 : atom 9 79 11 15=true := by
  apply high (B:=49) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_16_11 : atom 9 79 11 16=true := by
  apply high (B:=48) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P79

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P79
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e79_17_11 : atom 9 79 11 17=true := by
  apply high (B:=47) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_18_11 : atom 9 79 11 18=true := by
  apply high (B:=46) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_19_11 : atom 9 79 11 19=true := by
  apply high (B:=45) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_20_11 : atom 9 79 11 20=true := by
  apply high (B:=44) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_21_11 : atom 9 79 11 21=true := by
  apply high (B:=44) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_22_11 : atom 9 79 11 22=true := by
  apply high (B:=43) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_23_11 : atom 9 79 11 23=true := by
  apply high (B:=43) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_24_11 : atom 9 79 11 24=true := by
  apply high (B:=42) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_25_11 : atom 9 79 11 25=true := by
  apply high (B:=42) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_26_11 : atom 9 79 11 26=true := by
  apply high (B:=42) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_27_11 : atom 9 79 11 27=true := by
  apply high (B:=41) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_28_11 : atom 9 79 11 28=true := by
  apply high (B:=41) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P79

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P79
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
theorem e79_29_11 : atom 9 79 11 29=true := by
  apply high (B:=41) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_30_11 : atom 9 79 11 30=true := by
  apply high (B:=41) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_31_11 : atom 9 79 11 31=true := by
  apply high (B:=40) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_32_11 : atom 9 79 11 32=true := by
  apply high (B:=40) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_33_11 : atom 9 79 11 33=true := by
  apply high (B:=40) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_34_11 : atom 9 79 11 34=true := by
  apply high (B:=40) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_35_11 : atom 9 79 11 35=true := by
  apply high (B:=40) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_36_11 : atom 9 79 11 36=true := by
  apply high (B:=39) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_37_11 : atom 9 79 11 37=true := by
  apply high (B:=39) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_38_11 : atom 9 79 11 38=true := by
  apply high (B:=39) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e79_39_11 : atom 9 79 11 39=true := by
  apply high (B:=39) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P79

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P79
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open OMA.NineNative245212.CofactorEulerPair245212 (every)
open OMA.NineNative245212.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
private theorem row11_79 : every 1 39 (atom 9 11 79)=true := (joinEvery (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 9 11 79) e11_1_79) (single (f:=atom 9 11 79) e11_2_79)) (joinEvery (single (f:=atom 9 11 79) e11_3_79) (single (f:=atom 9 11 79) e11_4_79))) (joinEvery (joinEvery (single (f:=atom 9 11 79) e11_5_79) (single (f:=atom 9 11 79) e11_6_79)) (joinEvery (single (f:=atom 9 11 79) e11_7_79) (joinEvery (single (f:=atom 9 11 79) e11_8_79) (single (f:=atom 9 11 79) e11_9_79))))) (joinEvery (joinEvery (joinEvery (single (f:=atom 9 11 79) e11_10_79) (single (f:=atom 9 11 79) e11_11_79)) (joinEvery (single (f:=atom 9 11 79) e11_12_79) (joinEvery (single (f:=atom 9 11 79) e11_13_79) (single (f:=atom 9 11 79) e11_14_79)))) (joinEvery (joinEvery (single (f:=atom 9 11 79) e11_15_79) (single (f:=atom 9 11 79) e11_16_79)) (joinEvery (single (f:=atom 9 11 79) e11_17_79) (joinEvery (single (f:=atom 9 11 79) e11_18_79) (single (f:=atom 9 11 79) e11_19_79)))))) (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 9 11 79) e11_20_79) (single (f:=atom 9 11 79) e11_21_79)) (joinEvery (single (f:=atom 9 11 79) e11_22_79) (joinEvery (single (f:=atom 9 11 79) e11_23_79) (single (f:=atom 9 11 79) e11_24_79)))) (joinEvery (joinEvery (single (f:=atom 9 11 79) e11_25_79) (single (f:=atom 9 11 79) e11_26_79)) (joinEvery (single (f:=atom 9 11 79) e11_27_79) (joinEvery (single (f:=atom 9 11 79) e11_28_79) (single (f:=atom 9 11 79) e11_29_79))))) (joinEvery (joinEvery (joinEvery (single (f:=atom 9 11 79) e11_30_79) (single (f:=atom 9 11 79) e11_31_79)) (joinEvery (single (f:=atom 9 11 79) e11_32_79) (joinEvery (single (f:=atom 9 11 79) e11_33_79) (single (f:=atom 9 11 79) e11_34_79)))) (joinEvery (joinEvery (single (f:=atom 9 11 79) e11_35_79) (single (f:=atom 9 11 79) e11_36_79)) (joinEvery (single (f:=atom 9 11 79) e11_37_79) (joinEvery (single (f:=atom 9 11 79) e11_38_79) (single (f:=atom 9 11 79) e11_39_79)))))))
private theorem row79_11 : every 1 39 (atom 9 79 11)=true := (joinEvery (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 9 79 11) e79_1_11) (single (f:=atom 9 79 11) e79_2_11)) (joinEvery (single (f:=atom 9 79 11) e79_3_11) (single (f:=atom 9 79 11) e79_4_11))) (joinEvery (joinEvery (single (f:=atom 9 79 11) e79_5_11) (single (f:=atom 9 79 11) e79_6_11)) (joinEvery (single (f:=atom 9 79 11) e79_7_11) (joinEvery (single (f:=atom 9 79 11) e79_8_11) (single (f:=atom 9 79 11) e79_9_11))))) (joinEvery (joinEvery (joinEvery (single (f:=atom 9 79 11) e79_10_11) (single (f:=atom 9 79 11) e79_11_11)) (joinEvery (single (f:=atom 9 79 11) e79_12_11) (joinEvery (single (f:=atom 9 79 11) e79_13_11) (single (f:=atom 9 79 11) e79_14_11)))) (joinEvery (joinEvery (single (f:=atom 9 79 11) e79_15_11) (single (f:=atom 9 79 11) e79_16_11)) (joinEvery (single (f:=atom 9 79 11) e79_17_11) (joinEvery (single (f:=atom 9 79 11) e79_18_11) (single (f:=atom 9 79 11) e79_19_11)))))) (joinEvery (joinEvery (joinEvery (joinEvery (single (f:=atom 9 79 11) e79_20_11) (single (f:=atom 9 79 11) e79_21_11)) (joinEvery (single (f:=atom 9 79 11) e79_22_11) (joinEvery (single (f:=atom 9 79 11) e79_23_11) (single (f:=atom 9 79 11) e79_24_11)))) (joinEvery (joinEvery (single (f:=atom 9 79 11) e79_25_11) (single (f:=atom 9 79 11) e79_26_11)) (joinEvery (single (f:=atom 9 79 11) e79_27_11) (joinEvery (single (f:=atom 9 79 11) e79_28_11) (single (f:=atom 9 79 11) e79_29_11))))) (joinEvery (joinEvery (joinEvery (single (f:=atom 9 79 11) e79_30_11) (single (f:=atom 9 79 11) e79_31_11)) (joinEvery (single (f:=atom 9 79 11) e79_32_11) (joinEvery (single (f:=atom 9 79 11) e79_33_11) (single (f:=atom 9 79 11) e79_34_11)))) (joinEvery (joinEvery (single (f:=atom 9 79 11) e79_35_11) (single (f:=atom 9 79 11) e79_36_11)) (joinEvery (single (f:=atom 9 79 11) e79_37_11) (joinEvery (single (f:=atom 9 79 11) e79_38_11) (single (f:=atom 9 79 11) e79_39_11)))))))
theorem exclude {r a b c : ℕ} (pr : r.Prime) (large : 79<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*79^b*r^c)≠(σ 1 (512*11^a*79^b*r^c):ℤ) :=
  close (k:=9) (l:=40) (u:=40) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row11_79 row79_11
end OMA.NineNative245212.FiveTwelveMoving11P79

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P83
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e11_1_83 : OMA.RankThreeFlexibleRows245212.No 9 11 1 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=21) (by decide +kernel)
  all_goals decide +kernel
theorem e11_2_83 : OMA.RankThreeFlexibleRows245212.No 9 11 2 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=32) (by decide +kernel)
  all_goals decide +kernel
theorem e11_3_83 : OMA.RankThreeFlexibleRows245212.No 9 11 3 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=43) (by decide +kernel)
  all_goals decide +kernel
theorem e11_4_83 : OMA.RankThreeFlexibleRows245212.No 9 11 4 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=55) (by decide +kernel)
  all_goals decide +kernel
theorem e11_5_83 : OMA.RankThreeFlexibleRows245212.No 9 11 5 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=68) (by decide +kernel)
  all_goals decide +kernel
theorem e11_6_83 : OMA.RankThreeFlexibleRows245212.No 9 11 6 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=82) (by decide +kernel)
  all_goals decide +kernel
theorem e11_7_83 : OMA.RankThreeFlexibleRows245212.No 9 11 7 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=96) (by decide +kernel)
  all_goals decide +kernel
theorem e11_8_83 : OMA.RankThreeFlexibleRows245212.No 9 11 8 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=111) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_9_83 : OMA.RankThreeFlexibleRows245212.No 9 11 9 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=127) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_10_83 : OMA.RankThreeFlexibleRows245212.No 9 11 10 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=144) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_11_83 : OMA.RankThreeFlexibleRows245212.No 9 11 11 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=162) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_12_83 : OMA.RankThreeFlexibleRows245212.No 9 11 12 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=180) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P83

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P83
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e11_13_83 : OMA.RankThreeFlexibleRows245212.No 9 11 13 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=200) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_14_83 : OMA.RankThreeFlexibleRows245212.No 9 11 14 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=222) (E:=39) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_15_83 : OMA.RankThreeFlexibleRows245212.No 9 11 15 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=244) (E:=41) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_16_83 : OMA.RankThreeFlexibleRows245212.No 9 11 16 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=269) (E:=44) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_17_83 : OMA.RankThreeFlexibleRows245212.No 9 11 17 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=295) (E:=44) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_18_83 : OMA.RankThreeFlexibleRows245212.No 9 11 18 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=323) (E:=47) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_19_83 : OMA.RankThreeFlexibleRows245212.No 9 11 19 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=353) (E:=47) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_20_83 : OMA.RankThreeFlexibleRows245212.No 9 11 20 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=386) (E:=50) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_21_83 : OMA.RankThreeFlexibleRows245212.No 9 11 21 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=421) (E:=83) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_22_83 : OMA.RankThreeFlexibleRows245212.No 9 11 22 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=459) (E:=85) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_23_83 : OMA.RankThreeFlexibleRows245212.No 9 11 23 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=501) (E:=90) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_24_83 : OMA.RankThreeFlexibleRows245212.No 9 11 24 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=547) (E:=92) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P83

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P83
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e11_25_83 : OMA.RankThreeFlexibleRows245212.No 9 11 25 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=597) (E:=95) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_26_83 : OMA.RankThreeFlexibleRows245212.No 9 11 26 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=653) (E:=97) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_27_83 : OMA.RankThreeFlexibleRows245212.No 9 11 27 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=715) (E:=100) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_28_83 : OMA.RankThreeFlexibleRows245212.No 9 11 28 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=784) (E:=103) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_29_83 : OMA.RankThreeFlexibleRows245212.No 9 11 29 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=863) (E:=105) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_30_83 : OMA.RankThreeFlexibleRows245212.No 9 11 30 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=951) (E:=108) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_31_83 : OMA.RankThreeFlexibleRows245212.No 9 11 31 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1052) (E:=110) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_32_83 : OMA.RankThreeFlexibleRows245212.No 9 11 32 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1169) (E:=113) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_33_83 : OMA.RankThreeFlexibleRows245212.No 9 11 33 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1306) (E:=117) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_34_83 : OMA.RankThreeFlexibleRows245212.No 9 11 34 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1467) (E:=120) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_35_83 : OMA.RankThreeFlexibleRows245212.No 9 11 35 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1661) (E:=122) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_36_83 : OMA.RankThreeFlexibleRows245212.No 9 11 36 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1898) (E:=125) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P83

end

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1 : every 1 160 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at161 : every 161 320 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at321 : every 321 480 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at481 : every 481 640 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at641 : every 641 800 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at801 : every 801 960 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at961 : every 961 1120 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1121 : every 1121 1280 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1281 : every 1281 1440 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1441 : every 1441 1600 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1601 : every 1601 1760 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1761 : every 1761 1920 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1921 : every 1921 2080 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at2081 : every 2081 2240 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at2241 : every 2241 2400 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at2401 : every 2401 2560 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at2561 : every 2561 2720 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at2721 : every 2721 2880 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at2881 : every 2881 3040 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at3041 : every 3041 3200 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at3201 : every 3201 3360 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at3361 : every 3361 3520 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at3521 : every 3521 3680 (verify 9 11 45 83)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at3681 : every 3681 3755 (verify 9 11 45 83)=true := by
  iterate 4 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E45P83

namespace OMA.NineFlexS11E45P83
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open OMA.RankThreeMiddle245212 (joinEvery)
theorem reject : OMA.RankThreeFlexibleRows245212.No 9 11 45 83 := by
  apply OMA.RankThreeFlexibleRows245212.fast (cap:=3755) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact (joinEvery (joinEvery (joinEvery (joinEvery at1 (joinEvery at161 at321)) (joinEvery at481 (joinEvery at641 at801))) (joinEvery (joinEvery at961 (joinEvery at1121 at1281)) (joinEvery at1441 (joinEvery at1601 at1761)))) (joinEvery (joinEvery (joinEvery at1921 (joinEvery at2081 at2241)) (joinEvery at2401 (joinEvery at2561 at2721))) (joinEvery (joinEvery at2881 (joinEvery at3041 at3201)) (joinEvery at3361 (joinEvery at3521 at3681)))))
end OMA.NineFlexS11E45P83

section

namespace OMA.NineNative245212.FiveTwelveMoving11P83
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e11_37_83 : OMA.RankThreeFlexibleRows245212.No 9 11 37 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=2195) (E:=128) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_38_83 : OMA.RankThreeFlexibleRows245212.No 9 11 38 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=2578) (E:=130) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_39_83 : OMA.RankThreeFlexibleRows245212.No 9 11 39 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=3090) (E:=135) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_40_83 : OMA.RankThreeFlexibleRows245212.No 9 11 40 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=3810) (E:=137) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_41_83 : OMA.RankThreeFlexibleRows245212.No 9 11 41 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=4896) (E:=140) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_42_83 : OMA.RankThreeFlexibleRows245212.No 9 11 42 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=6722) (E:=142) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_43_83 : OMA.RankThreeFlexibleRows245212.No 9 11 43 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=10440) (E:=145) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_44_83 : OMA.RankThreeFlexibleRows245212.No 9 11 44 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=22139) (E:=147) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_45_83 : OMA.RankThreeFlexibleRows245212.No 9 11 45 83 := by
  exact OMA.NineFlexS11E45P83.reject
theorem e11_46_83 : OMA.RankThreeFlexibleRows245212.No 9 11 46 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=244) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_47_83 : OMA.RankThreeFlexibleRows245212.No 9 11 47 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=128) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_48_83 : OMA.RankThreeFlexibleRows245212.No 9 11 48 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=88) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P83

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P83
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e11_49_83 : OMA.RankThreeFlexibleRows245212.No 9 11 49 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=67) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_50_83 : OMA.RankThreeFlexibleRows245212.No 9 11 50 83 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=83) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=55) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_1_11 : OMA.RankThreeFlexibleRows245212.No 9 83 1 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=254) (E:=69) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_2_11 : OMA.RankThreeFlexibleRows245212.No 9 83 2 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=528) (E:=83) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_3_11 : OMA.RankThreeFlexibleRows245212.No 9 83 3 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1144) (E:=97) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_4_11 : OMA.RankThreeFlexibleRows245212.No 9 83 4 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=3810) (E:=111) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P83

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P83
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e83_5_11 : OMA.RankThreeFlexibleRows245212.No 9 83 5 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=689) (by decide +kernel)
  iterate 6 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P83

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P83
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e83_6_11 : OMA.RankThreeFlexibleRows245212.No 9 83 6 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=228) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_7_11 : OMA.RankThreeFlexibleRows245212.No 9 83 7 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=151) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_8_11 : OMA.RankThreeFlexibleRows245212.No 9 83 8 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=120) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_9_11 : OMA.RankThreeFlexibleRows245212.No 9 83 9 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=103) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_10_11 : OMA.RankThreeFlexibleRows245212.No 9 83 10 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=92) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_11_11 : OMA.RankThreeFlexibleRows245212.No 9 83 11 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=85) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_12_11 : OMA.RankThreeFlexibleRows245212.No 9 83 12 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=79) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_13_11 : OMA.RankThreeFlexibleRows245212.No 9 83 13 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=75) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_14_11 : OMA.RankThreeFlexibleRows245212.No 9 83 14 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=72) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_15_11 : OMA.RankThreeFlexibleRows245212.No 9 83 15 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=69) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_16_11 : OMA.RankThreeFlexibleRows245212.No 9 83 16 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=67) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_17_11 : OMA.RankThreeFlexibleRows245212.No 9 83 17 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=65) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P83

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P83
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e83_18_11 : OMA.RankThreeFlexibleRows245212.No 9 83 18 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=64) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_19_11 : OMA.RankThreeFlexibleRows245212.No 9 83 19 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=62) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_20_11 : OMA.RankThreeFlexibleRows245212.No 9 83 20 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=61) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_21_11 : OMA.RankThreeFlexibleRows245212.No 9 83 21 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=60) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_22_11 : OMA.RankThreeFlexibleRows245212.No 9 83 22 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=59) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_23_11 : OMA.RankThreeFlexibleRows245212.No 9 83 23 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=58) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_24_11 : OMA.RankThreeFlexibleRows245212.No 9 83 24 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=58) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_25_11 : OMA.RankThreeFlexibleRows245212.No 9 83 25 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=57) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_26_11 : OMA.RankThreeFlexibleRows245212.No 9 83 26 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=56) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_27_11 : OMA.RankThreeFlexibleRows245212.No 9 83 27 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=56) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_28_11 : OMA.RankThreeFlexibleRows245212.No 9 83 28 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=55) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_29_11 : OMA.RankThreeFlexibleRows245212.No 9 83 29 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=55) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P83

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P83
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e83_30_11 : OMA.RankThreeFlexibleRows245212.No 9 83 30 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=55) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_31_11 : OMA.RankThreeFlexibleRows245212.No 9 83 31 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=54) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_32_11 : OMA.RankThreeFlexibleRows245212.No 9 83 32 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=54) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_33_11 : OMA.RankThreeFlexibleRows245212.No 9 83 33 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=53) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_34_11 : OMA.RankThreeFlexibleRows245212.No 9 83 34 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=53) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_35_11 : OMA.RankThreeFlexibleRows245212.No 9 83 35 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=53) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_36_11 : OMA.RankThreeFlexibleRows245212.No 9 83 36 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=53) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_37_11 : OMA.RankThreeFlexibleRows245212.No 9 83 37 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=52) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_38_11 : OMA.RankThreeFlexibleRows245212.No 9 83 38 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=52) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_39_11 : OMA.RankThreeFlexibleRows245212.No 9 83 39 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=52) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_40_11 : OMA.RankThreeFlexibleRows245212.No 9 83 40 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=52) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_41_11 : OMA.RankThreeFlexibleRows245212.No 9 83 41 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=51) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P83

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P83
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e83_42_11 : OMA.RankThreeFlexibleRows245212.No 9 83 42 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=51) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_43_11 : OMA.RankThreeFlexibleRows245212.No 9 83 43 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=51) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_44_11 : OMA.RankThreeFlexibleRows245212.No 9 83 44 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=51) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_45_11 : OMA.RankThreeFlexibleRows245212.No 9 83 45 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=51) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_46_11 : OMA.RankThreeFlexibleRows245212.No 9 83 46 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=51) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_47_11 : OMA.RankThreeFlexibleRows245212.No 9 83 47 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=50) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_48_11 : OMA.RankThreeFlexibleRows245212.No 9 83 48 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=50) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_49_11 : OMA.RankThreeFlexibleRows245212.No 9 83 49 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=50) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e83_50_11 : OMA.RankThreeFlexibleRows245212.No 9 83 50 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=83) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=50) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P83

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P83
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem exclude {r a b c : ℕ} (pr:r.Prime) (large:83<r) (ap:0<a) (bp:0<b) (cp:0<c) :
    OeisA245212.a (512*11^a*83^b*r^c)≠(σ 1 (512*11^a*83^b*r^c):ℤ) := by
  apply OMA.RankThreeFlexibleRows245212.close (k:=9) (l:=51) (u:=51) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel)
  · intro j jp ju
    interval_cases j
    · exact e11_1_83
    · exact e11_2_83
    · exact e11_3_83
    · exact e11_4_83
    · exact e11_5_83
    · exact e11_6_83
    · exact e11_7_83
    · exact e11_8_83
    · exact e11_9_83
    · exact e11_10_83
    · exact e11_11_83
    · exact e11_12_83
    · exact e11_13_83
    · exact e11_14_83
    · exact e11_15_83
    · exact e11_16_83
    · exact e11_17_83
    · exact e11_18_83
    · exact e11_19_83
    · exact e11_20_83
    · exact e11_21_83
    · exact e11_22_83
    · exact e11_23_83
    · exact e11_24_83
    · exact e11_25_83
    · exact e11_26_83
    · exact e11_27_83
    · exact e11_28_83
    · exact e11_29_83
    · exact e11_30_83
    · exact e11_31_83
    · exact e11_32_83
    · exact e11_33_83
    · exact e11_34_83
    · exact e11_35_83
    · exact e11_36_83
    · exact e11_37_83
    · exact e11_38_83
    · exact e11_39_83
    · exact e11_40_83
    · exact e11_41_83
    · exact e11_42_83
    · exact e11_43_83
    · exact e11_44_83
    · exact e11_45_83
    · exact e11_46_83
    · exact e11_47_83
    · exact e11_48_83
    · exact e11_49_83
    · exact e11_50_83
  · intro j jp ju
    interval_cases j
    · exact e83_1_11
    · exact e83_2_11
    · exact e83_3_11
    · exact e83_4_11
    · exact e83_5_11
    · exact e83_6_11
    · exact e83_7_11
    · exact e83_8_11
    · exact e83_9_11
    · exact e83_10_11
    · exact e83_11_11
    · exact e83_12_11
    · exact e83_13_11
    · exact e83_14_11
    · exact e83_15_11
    · exact e83_16_11
    · exact e83_17_11
    · exact e83_18_11
    · exact e83_19_11
    · exact e83_20_11
    · exact e83_21_11
    · exact e83_22_11
    · exact e83_23_11
    · exact e83_24_11
    · exact e83_25_11
    · exact e83_26_11
    · exact e83_27_11
    · exact e83_28_11
    · exact e83_29_11
    · exact e83_30_11
    · exact e83_31_11
    · exact e83_32_11
    · exact e83_33_11
    · exact e83_34_11
    · exact e83_35_11
    · exact e83_36_11
    · exact e83_37_11
    · exact e83_38_11
    · exact e83_39_11
    · exact e83_40_11
    · exact e83_41_11
    · exact e83_42_11
    · exact e83_43_11
    · exact e83_44_11
    · exact e83_45_11
    · exact e83_46_11
    · exact e83_47_11
    · exact e83_48_11
    · exact e83_49_11
    · exact e83_50_11
end OMA.NineNative245212.FiveTwelveMoving11P83

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e11_1_89 : OMA.RankThreeFlexibleRows245212.No 9 11 1 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=20) (by decide +kernel)
  all_goals decide +kernel
theorem e11_2_89 : OMA.RankThreeFlexibleRows245212.No 9 11 2 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=31) (by decide +kernel)
  all_goals decide +kernel
theorem e11_3_89 : OMA.RankThreeFlexibleRows245212.No 9 11 3 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=42) (by decide +kernel)
  all_goals decide +kernel
theorem e11_4_89 : OMA.RankThreeFlexibleRows245212.No 9 11 4 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=53) (by decide +kernel)
  all_goals decide +kernel
theorem e11_5_89 : OMA.RankThreeFlexibleRows245212.No 9 11 5 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=65) (by decide +kernel)
  all_goals decide +kernel
theorem e11_6_89 : OMA.RankThreeFlexibleRows245212.No 9 11 6 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=77) (by decide +kernel)
  all_goals decide +kernel
theorem e11_7_89 : OMA.RankThreeFlexibleRows245212.No 9 11 7 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=89) (by decide +kernel)
  all_goals decide +kernel
theorem e11_8_89 : OMA.RankThreeFlexibleRows245212.No 9 11 8 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=102) (by decide +kernel)
  all_goals decide +kernel
theorem e11_9_89 : OMA.RankThreeFlexibleRows245212.No 9 11 9 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=115) (by decide +kernel)
  iterate 1 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_10_89 : OMA.RankThreeFlexibleRows245212.No 9 11 10 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=129) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_11_89 : OMA.RankThreeFlexibleRows245212.No 9 11 11 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=143) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_12_89 : OMA.RankThreeFlexibleRows245212.No 9 11 12 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=157) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P89

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e11_13_89 : OMA.RankThreeFlexibleRows245212.No 9 11 13 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=172) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_14_89 : OMA.RankThreeFlexibleRows245212.No 9 11 14 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=188) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_15_89 : OMA.RankThreeFlexibleRows245212.No 9 11 15 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply small (Q:=204) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_16_89 : OMA.RankThreeFlexibleRows245212.No 9 11 16 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=220) (E:=41) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_17_89 : OMA.RankThreeFlexibleRows245212.No 9 11 17 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=237) (E:=44) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_18_89 : OMA.RankThreeFlexibleRows245212.No 9 11 18 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=255) (E:=45) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_19_89 : OMA.RankThreeFlexibleRows245212.No 9 11 19 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=274) (E:=47) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_20_89 : OMA.RankThreeFlexibleRows245212.No 9 11 20 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=293) (E:=50) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_21_89 : OMA.RankThreeFlexibleRows245212.No 9 11 21 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=313) (E:=50) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_22_89 : OMA.RankThreeFlexibleRows245212.No 9 11 22 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=333) (E:=53) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_23_89 : OMA.RankThreeFlexibleRows245212.No 9 11 23 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=355) (E:=53) (by decide +kernel) (by decide +kernel)
  iterate 2 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_24_89 : OMA.RankThreeFlexibleRows245212.No 9 11 24 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=377) (E:=90) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P89

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e11_25_89 : OMA.RankThreeFlexibleRows245212.No 9 11 25 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=401) (E:=93) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_26_89 : OMA.RankThreeFlexibleRows245212.No 9 11 26 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=425) (E:=95) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_27_89 : OMA.RankThreeFlexibleRows245212.No 9 11 27 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=450) (E:=98) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_28_89 : OMA.RankThreeFlexibleRows245212.No 9 11 28 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=477) (E:=100) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_29_89 : OMA.RankThreeFlexibleRows245212.No 9 11 29 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=505) (E:=103) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_30_89 : OMA.RankThreeFlexibleRows245212.No 9 11 30 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=534) (E:=107) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_31_89 : OMA.RankThreeFlexibleRows245212.No 9 11 31 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=564) (E:=110) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_32_89 : OMA.RankThreeFlexibleRows245212.No 9 11 32 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=596) (E:=112) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_33_89 : OMA.RankThreeFlexibleRows245212.No 9 11 33 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=630) (E:=115) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_34_89 : OMA.RankThreeFlexibleRows245212.No 9 11 34 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=665) (E:=118) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_35_89 : OMA.RankThreeFlexibleRows245212.No 9 11 35 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=702) (E:=120) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_36_89 : OMA.RankThreeFlexibleRows245212.No 9 11 36 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=741) (E:=123) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P89

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e11_37_89 : OMA.RankThreeFlexibleRows245212.No 9 11 37 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=783) (E:=127) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_38_89 : OMA.RankThreeFlexibleRows245212.No 9 11 38 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=827) (E:=130) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_39_89 : OMA.RankThreeFlexibleRows245212.No 9 11 39 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=873) (E:=132) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_40_89 : OMA.RankThreeFlexibleRows245212.No 9 11 40 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=922) (E:=135) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_41_89 : OMA.RankThreeFlexibleRows245212.No 9 11 41 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=975) (E:=137) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_42_89 : OMA.RankThreeFlexibleRows245212.No 9 11 42 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1030) (E:=140) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_43_89 : OMA.RankThreeFlexibleRows245212.No 9 11 43 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1090) (E:=142) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_44_89 : OMA.RankThreeFlexibleRows245212.No 9 11 44 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1153) (E:=145) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_45_89 : OMA.RankThreeFlexibleRows245212.No 9 11 45 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1222) (E:=148) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_46_89 : OMA.RankThreeFlexibleRows245212.No 9 11 46 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1295) (E:=150) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_47_89 : OMA.RankThreeFlexibleRows245212.No 9 11 47 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1374) (E:=153) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_48_89 : OMA.RankThreeFlexibleRows245212.No 9 11 48 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1459) (E:=155) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P89

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e11_49_89 : OMA.RankThreeFlexibleRows245212.No 9 11 49 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1552) (E:=160) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_50_89 : OMA.RankThreeFlexibleRows245212.No 9 11 50 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1653) (E:=162) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_51_89 : OMA.RankThreeFlexibleRows245212.No 9 11 51 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1763) (E:=165) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_52_89 : OMA.RankThreeFlexibleRows245212.No 9 11 52 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1884) (E:=167) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_53_89 : OMA.RankThreeFlexibleRows245212.No 9 11 53 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=2017) (E:=170) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_54_89 : OMA.RankThreeFlexibleRows245212.No 9 11 54 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=2164) (E:=172) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_55_89 : OMA.RankThreeFlexibleRows245212.No 9 11 55 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=2328) (E:=175) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_56_89 : OMA.RankThreeFlexibleRows245212.No 9 11 56 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=2511) (E:=177) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_57_89 : OMA.RankThreeFlexibleRows245212.No 9 11 57 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=2718) (E:=180) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_58_89 : OMA.RankThreeFlexibleRows245212.No 9 11 58 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=2953) (E:=183) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_59_89 : OMA.RankThreeFlexibleRows245212.No 9 11 59 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=3222) (E:=185) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_60_89 : OMA.RankThreeFlexibleRows245212.No 9 11 60 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=3534) (E:=188) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P89

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e11_61_89 : OMA.RankThreeFlexibleRows245212.No 9 11 61 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=3899) (E:=190) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_62_89 : OMA.RankThreeFlexibleRows245212.No 9 11 62 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=4332) (E:=195) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_63_89 : OMA.RankThreeFlexibleRows245212.No 9 11 63 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=4854) (E:=197) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_64_89 : OMA.RankThreeFlexibleRows245212.No 9 11 64 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=5497) (E:=200) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_65_89 : OMA.RankThreeFlexibleRows245212.No 9 11 65 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=6306) (E:=202) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_66_89 : OMA.RankThreeFlexibleRows245212.No 9 11 66 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=7357) (E:=205) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_67_89 : OMA.RankThreeFlexibleRows245212.No 9 11 67 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=8776) (E:=207) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_68_89 : OMA.RankThreeFlexibleRows245212.No 9 11 68 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=10798) (E:=210) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_69_89 : OMA.RankThreeFlexibleRows245212.No 9 11 69 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=13914) (E:=213) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_70_89 : OMA.RankThreeFlexibleRows245212.No 9 11 70 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=19334) (E:=215) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_71_89 : OMA.RankThreeFlexibleRows245212.No 9 11 71 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=31120) (E:=218) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_72_89 : OMA.RankThreeFlexibleRows245212.No 9 11 72 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=76443) (E:=220) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P89

end

namespace OMA.NineFlexS11E73P89
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1 : every 1 160 (verify 9 11 73 89)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E73P89

namespace OMA.NineFlexS11E73P89
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at161 : every 161 320 (verify 9 11 73 89)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E73P89

namespace OMA.NineFlexS11E73P89
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at321 : every 321 480 (verify 9 11 73 89)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E73P89

namespace OMA.NineFlexS11E73P89
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at481 : every 481 640 (verify 9 11 73 89)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E73P89

namespace OMA.NineFlexS11E73P89
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at641 : every 641 800 (verify 9 11 73 89)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E73P89

namespace OMA.NineFlexS11E73P89
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at801 : every 801 960 (verify 9 11 73 89)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E73P89

namespace OMA.NineFlexS11E73P89
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at961 : every 961 1120 (verify 9 11 73 89)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E73P89

namespace OMA.NineFlexS11E73P89
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1121 : every 1121 1280 (verify 9 11 73 89)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E73P89

namespace OMA.NineFlexS11E73P89
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1281 : every 1281 1440 (verify 9 11 73 89)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E73P89

namespace OMA.NineFlexS11E73P89
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1441 : every 1441 1600 (verify 9 11 73 89)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E73P89

namespace OMA.NineFlexS11E73P89
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1601 : every 1601 1760 (verify 9 11 73 89)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E73P89

namespace OMA.NineFlexS11E73P89
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1761 : every 1761 1920 (verify 9 11 73 89)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E73P89

namespace OMA.NineFlexS11E73P89
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1921 : every 1921 2080 (verify 9 11 73 89)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS11E73P89

namespace OMA.NineFlexS11E73P89
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at2081 : every 2081 2082 (verify 9 11 73 89)=true := by
  all_goals decide +kernel
end OMA.NineFlexS11E73P89

namespace OMA.NineFlexS11E73P89
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open OMA.RankThreeMiddle245212 (joinEvery)
theorem reject : OMA.RankThreeFlexibleRows245212.No 9 11 73 89 := by
  apply OMA.RankThreeFlexibleRows245212.fast (cap:=2082) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact (joinEvery (joinEvery (joinEvery at1 (joinEvery at161 at321)) (joinEvery (joinEvery at481 at641) (joinEvery at801 at961))) (joinEvery (joinEvery at1121 (joinEvery at1281 at1441)) (joinEvery (joinEvery at1601 at1761) (joinEvery at1921 at2081))))
end OMA.NineFlexS11E73P89

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e11_73_89 : OMA.RankThreeFlexibleRows245212.No 9 11 73 89 := by
  exact OMA.NineFlexS11E73P89.reject
end OMA.NineNative245212.FiveTwelveMoving11P89

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e11_74_89 : OMA.RankThreeFlexibleRows245212.No 9 11 74 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=482) (by decide +kernel)
  iterate 5 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P89

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e11_75_89 : OMA.RankThreeFlexibleRows245212.No 9 11 75 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=275) (by decide +kernel)
  iterate 5 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_76_89 : OMA.RankThreeFlexibleRows245212.No 9 11 76 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=194) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_77_89 : OMA.RankThreeFlexibleRows245212.No 9 11 77 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=150) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_78_89 : OMA.RankThreeFlexibleRows245212.No 9 11 78 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=123) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_79_89 : OMA.RankThreeFlexibleRows245212.No 9 11 79 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=105) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_80_89 : OMA.RankThreeFlexibleRows245212.No 9 11 80 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=91) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e11_81_89 : OMA.RankThreeFlexibleRows245212.No 9 11 81 89 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=11) (p:=89) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=81) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_1_11 : OMA.RankThreeFlexibleRows245212.No 9 89 1 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=230) (E:=69) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_2_11 : OMA.RankThreeFlexibleRows245212.No 9 89 2 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=410) (E:=86) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_3_11 : OMA.RankThreeFlexibleRows245212.No 9 89 3 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=672) (E:=100) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_4_11 : OMA.RankThreeFlexibleRows245212.No 9 89 4 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1090) (E:=111) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_5_11 : OMA.RankThreeFlexibleRows245212.No 9 89 5 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=1859) (E:=128) (by decide +kernel) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P89

end

namespace OMA.NineFlexS89E8P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at1 : every 1 160 (verify 9 89 8 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS89E8P11

namespace OMA.NineFlexS89E8P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at161 : every 161 320 (verify 9 89 8 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS89E8P11

namespace OMA.NineFlexS89E8P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at321 : every 321 480 (verify 9 89 8 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS89E8P11

namespace OMA.NineFlexS89E8P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at481 : every 481 640 (verify 9 89 8 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS89E8P11

namespace OMA.NineFlexS89E8P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at641 : every 641 800 (verify 9 89 8 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS89E8P11

namespace OMA.NineFlexS89E8P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at801 : every 801 960 (verify 9 89 8 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS89E8P11

namespace OMA.NineFlexS89E8P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
theorem at961 : every 961 1059 (verify 9 89 8 11)=true := by
  iterate 5 (all_goals apply OMA.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineFlexS89E8P11

namespace OMA.NineFlexS89E8P11
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeTensorFastLog245212 (verify)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open OMA.RankThreeMiddle245212 (joinEvery)
theorem reject : OMA.RankThreeFlexibleRows245212.No 9 89 8 11 := by
  apply OMA.RankThreeFlexibleRows245212.fast (cap:=1059) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact (joinEvery (joinEvery at1 (joinEvery at161 at321)) (joinEvery (joinEvery at481 at641) (joinEvery at801 at961)))
end OMA.NineFlexS89E8P11

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e89_6_11 : OMA.RankThreeFlexibleRows245212.No 9 89 6 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=3746) (E:=142) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_7_11 : OMA.RankThreeFlexibleRows245212.No 9 89 7 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply far (Q:=15688) (E:=166) (by decide +kernel) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_8_11 : OMA.RankThreeFlexibleRows245212.No 9 89 8 11 := by
  exact OMA.NineFlexS89E8P11.reject
end OMA.NineNative245212.FiveTwelveMoving11P89

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e89_9_11 : OMA.RankThreeFlexibleRows245212.No 9 89 9 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=452) (by decide +kernel)
  iterate 5 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P89

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e89_10_11 : OMA.RankThreeFlexibleRows245212.No 9 89 10 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=307) (by decide +kernel)
  iterate 5 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_11_11 : OMA.RankThreeFlexibleRows245212.No 9 89 11 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=242) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_12_11 : OMA.RankThreeFlexibleRows245212.No 9 89 12 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=205) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_13_11 : OMA.RankThreeFlexibleRows245212.No 9 89 13 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=182) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_14_11 : OMA.RankThreeFlexibleRows245212.No 9 89 14 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=165) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_15_11 : OMA.RankThreeFlexibleRows245212.No 9 89 15 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=153) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_16_11 : OMA.RankThreeFlexibleRows245212.No 9 89 16 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=144) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_17_11 : OMA.RankThreeFlexibleRows245212.No 9 89 17 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=136) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_18_11 : OMA.RankThreeFlexibleRows245212.No 9 89 18 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=130) (by decide +kernel)
  iterate 4 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_19_11 : OMA.RankThreeFlexibleRows245212.No 9 89 19 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=125) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_20_11 : OMA.RankThreeFlexibleRows245212.No 9 89 20 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=121) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_21_11 : OMA.RankThreeFlexibleRows245212.No 9 89 21 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=117) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P89

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e89_22_11 : OMA.RankThreeFlexibleRows245212.No 9 89 22 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=114) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_23_11 : OMA.RankThreeFlexibleRows245212.No 9 89 23 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=112) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_24_11 : OMA.RankThreeFlexibleRows245212.No 9 89 24 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=109) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_25_11 : OMA.RankThreeFlexibleRows245212.No 9 89 25 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=107) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_26_11 : OMA.RankThreeFlexibleRows245212.No 9 89 26 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=105) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_27_11 : OMA.RankThreeFlexibleRows245212.No 9 89 27 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=104) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_28_11 : OMA.RankThreeFlexibleRows245212.No 9 89 28 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=102) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_29_11 : OMA.RankThreeFlexibleRows245212.No 9 89 29 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=101) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_30_11 : OMA.RankThreeFlexibleRows245212.No 9 89 30 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=99) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_31_11 : OMA.RankThreeFlexibleRows245212.No 9 89 31 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=98) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_32_11 : OMA.RankThreeFlexibleRows245212.No 9 89 32 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=97) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_33_11 : OMA.RankThreeFlexibleRows245212.No 9 89 33 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=96) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P89

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e89_34_11 : OMA.RankThreeFlexibleRows245212.No 9 89 34 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=95) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_35_11 : OMA.RankThreeFlexibleRows245212.No 9 89 35 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=95) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_36_11 : OMA.RankThreeFlexibleRows245212.No 9 89 36 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=94) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_37_11 : OMA.RankThreeFlexibleRows245212.No 9 89 37 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=93) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_38_11 : OMA.RankThreeFlexibleRows245212.No 9 89 38 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=92) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_39_11 : OMA.RankThreeFlexibleRows245212.No 9 89 39 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=92) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_40_11 : OMA.RankThreeFlexibleRows245212.No 9 89 40 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=91) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_41_11 : OMA.RankThreeFlexibleRows245212.No 9 89 41 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=91) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_42_11 : OMA.RankThreeFlexibleRows245212.No 9 89 42 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=90) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_43_11 : OMA.RankThreeFlexibleRows245212.No 9 89 43 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=90) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_44_11 : OMA.RankThreeFlexibleRows245212.No 9 89 44 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=89) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_45_11 : OMA.RankThreeFlexibleRows245212.No 9 89 45 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=89) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P89

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e89_46_11 : OMA.RankThreeFlexibleRows245212.No 9 89 46 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=88) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_47_11 : OMA.RankThreeFlexibleRows245212.No 9 89 47 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=88) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_48_11 : OMA.RankThreeFlexibleRows245212.No 9 89 48 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=87) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_49_11 : OMA.RankThreeFlexibleRows245212.No 9 89 49 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=87) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_50_11 : OMA.RankThreeFlexibleRows245212.No 9 89 50 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=87) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_51_11 : OMA.RankThreeFlexibleRows245212.No 9 89 51 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=86) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_52_11 : OMA.RankThreeFlexibleRows245212.No 9 89 52 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=86) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_53_11 : OMA.RankThreeFlexibleRows245212.No 9 89 53 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=86) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_54_11 : OMA.RankThreeFlexibleRows245212.No 9 89 54 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=85) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_55_11 : OMA.RankThreeFlexibleRows245212.No 9 89 55 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=85) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_56_11 : OMA.RankThreeFlexibleRows245212.No 9 89 56 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=85) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_57_11 : OMA.RankThreeFlexibleRows245212.No 9 89 57 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=85) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P89

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e89_58_11 : OMA.RankThreeFlexibleRows245212.No 9 89 58 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=84) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_59_11 : OMA.RankThreeFlexibleRows245212.No 9 89 59 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=84) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_60_11 : OMA.RankThreeFlexibleRows245212.No 9 89 60 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=84) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_61_11 : OMA.RankThreeFlexibleRows245212.No 9 89 61 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=84) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_62_11 : OMA.RankThreeFlexibleRows245212.No 9 89 62 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=83) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_63_11 : OMA.RankThreeFlexibleRows245212.No 9 89 63 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=83) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_64_11 : OMA.RankThreeFlexibleRows245212.No 9 89 64 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=83) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_65_11 : OMA.RankThreeFlexibleRows245212.No 9 89 65 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=83) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_66_11 : OMA.RankThreeFlexibleRows245212.No 9 89 66 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=83) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_67_11 : OMA.RankThreeFlexibleRows245212.No 9 89 67 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=83) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_68_11 : OMA.RankThreeFlexibleRows245212.No 9 89 68 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=82) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_69_11 : OMA.RankThreeFlexibleRows245212.No 9 89 69 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=82) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P89

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem e89_70_11 : OMA.RankThreeFlexibleRows245212.No 9 89 70 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=82) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_71_11 : OMA.RankThreeFlexibleRows245212.No 9 89 71 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=82) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_72_11 : OMA.RankThreeFlexibleRows245212.No 9 89 72 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=82) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_73_11 : OMA.RankThreeFlexibleRows245212.No 9 89 73 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=82) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_74_11 : OMA.RankThreeFlexibleRows245212.No 9 89 74 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=81) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_75_11 : OMA.RankThreeFlexibleRows245212.No 9 89 75 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=81) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_76_11 : OMA.RankThreeFlexibleRows245212.No 9 89 76 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=81) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_77_11 : OMA.RankThreeFlexibleRows245212.No 9 89 77 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=81) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_78_11 : OMA.RankThreeFlexibleRows245212.No 9 89 78 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=81) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_79_11 : OMA.RankThreeFlexibleRows245212.No 9 89 79 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=81) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_80_11 : OMA.RankThreeFlexibleRows245212.No 9 89 80 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=81) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
theorem e89_81_11 : OMA.RankThreeFlexibleRows245212.No 9 89 81 11 := by
  intro r b d rp sr pr bp dp
  apply atom_sound (s:=89) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) sr pr bp dp
  apply high (B:=81) (by decide +kernel)
  iterate 3 (all_goals apply OMA.NineNative245212.RankThreePowerCert245212.half)
  all_goals decide +kernel
end OMA.NineNative245212.FiveTwelveMoving11P89

end

section

namespace OMA.NineNative245212.FiveTwelveMoving11P89
open OMA.NineNative245212.RankThreePowerCert245212 OMA.NineNative245212.RankThreePowerPrefix245212
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
theorem exclude {r a b c : ℕ} (pr:r.Prime) (large:89<r) (ap:0<a) (bp:0<b) (cp:0<c) :
    OeisA245212.a (512*11^a*89^b*r^c)≠(σ 1 (512*11^a*89^b*r^c):ℤ) := by
  apply OMA.RankThreeFlexibleRows245212.close (k:=9) (l:=82) (u:=82) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel)
  · intro j jp ju
    interval_cases j
    · exact e11_1_89
    · exact e11_2_89
    · exact e11_3_89
    · exact e11_4_89
    · exact e11_5_89
    · exact e11_6_89
    · exact e11_7_89
    · exact e11_8_89
    · exact e11_9_89
    · exact e11_10_89
    · exact e11_11_89
    · exact e11_12_89
    · exact e11_13_89
    · exact e11_14_89
    · exact e11_15_89
    · exact e11_16_89
    · exact e11_17_89
    · exact e11_18_89
    · exact e11_19_89
    · exact e11_20_89
    · exact e11_21_89
    · exact e11_22_89
    · exact e11_23_89
    · exact e11_24_89
    · exact e11_25_89
    · exact e11_26_89
    · exact e11_27_89
    · exact e11_28_89
    · exact e11_29_89
    · exact e11_30_89
    · exact e11_31_89
    · exact e11_32_89
    · exact e11_33_89
    · exact e11_34_89
    · exact e11_35_89
    · exact e11_36_89
    · exact e11_37_89
    · exact e11_38_89
    · exact e11_39_89
    · exact e11_40_89
    · exact e11_41_89
    · exact e11_42_89
    · exact e11_43_89
    · exact e11_44_89
    · exact e11_45_89
    · exact e11_46_89
    · exact e11_47_89
    · exact e11_48_89
    · exact e11_49_89
    · exact e11_50_89
    · exact e11_51_89
    · exact e11_52_89
    · exact e11_53_89
    · exact e11_54_89
    · exact e11_55_89
    · exact e11_56_89
    · exact e11_57_89
    · exact e11_58_89
    · exact e11_59_89
    · exact e11_60_89
    · exact e11_61_89
    · exact e11_62_89
    · exact e11_63_89
    · exact e11_64_89
    · exact e11_65_89
    · exact e11_66_89
    · exact e11_67_89
    · exact e11_68_89
    · exact e11_69_89
    · exact e11_70_89
    · exact e11_71_89
    · exact e11_72_89
    · exact e11_73_89
    · exact e11_74_89
    · exact e11_75_89
    · exact e11_76_89
    · exact e11_77_89
    · exact e11_78_89
    · exact e11_79_89
    · exact e11_80_89
    · exact e11_81_89
  · intro j jp ju
    interval_cases j
    · exact e89_1_11
    · exact e89_2_11
    · exact e89_3_11
    · exact e89_4_11
    · exact e89_5_11
    · exact e89_6_11
    · exact e89_7_11
    · exact e89_8_11
    · exact e89_9_11
    · exact e89_10_11
    · exact e89_11_11
    · exact e89_12_11
    · exact e89_13_11
    · exact e89_14_11
    · exact e89_15_11
    · exact e89_16_11
    · exact e89_17_11
    · exact e89_18_11
    · exact e89_19_11
    · exact e89_20_11
    · exact e89_21_11
    · exact e89_22_11
    · exact e89_23_11
    · exact e89_24_11
    · exact e89_25_11
    · exact e89_26_11
    · exact e89_27_11
    · exact e89_28_11
    · exact e89_29_11
    · exact e89_30_11
    · exact e89_31_11
    · exact e89_32_11
    · exact e89_33_11
    · exact e89_34_11
    · exact e89_35_11
    · exact e89_36_11
    · exact e89_37_11
    · exact e89_38_11
    · exact e89_39_11
    · exact e89_40_11
    · exact e89_41_11
    · exact e89_42_11
    · exact e89_43_11
    · exact e89_44_11
    · exact e89_45_11
    · exact e89_46_11
    · exact e89_47_11
    · exact e89_48_11
    · exact e89_49_11
    · exact e89_50_11
    · exact e89_51_11
    · exact e89_52_11
    · exact e89_53_11
    · exact e89_54_11
    · exact e89_55_11
    · exact e89_56_11
    · exact e89_57_11
    · exact e89_58_11
    · exact e89_59_11
    · exact e89_60_11
    · exact e89_61_11
    · exact e89_62_11
    · exact e89_63_11
    · exact e89_64_11
    · exact e89_65_11
    · exact e89_66_11
    · exact e89_67_11
    · exact e89_68_11
    · exact e89_69_11
    · exact e89_70_11
    · exact e89_71_11
    · exact e89_72_11
    · exact e89_73_11
    · exact e89_74_11
    · exact e89_75_11
    · exact e89_76_11
    · exact e89_77_11
    · exact e89_78_11
    · exact e89_79_11
    · exact e89_80_11
    · exact e89_81_11
end OMA.NineNative245212.FiveTwelveMoving11P89

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span104 {r j : ℕ} (pr : r.Prime) (a : 104≤r) (b : r≤149) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span150 {r j : ℕ} (pr : r.Prime) (a : 150≤r) (b : r≤191) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span192 {r j : ℕ} (pr : r.Prime) (a : 192≤r) (b : r≤233) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span234 {r j : ℕ} (pr : r.Prime) (a : 234≤r) (b : r≤277) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span278 {r j : ℕ} (pr : r.Prime) (a : 278≤r) (b : r≤331) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span332 {r j : ℕ} (pr : r.Prime) (a : 332≤r) (b : r≤379) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span380 {r j : ℕ} (pr : r.Prime) (a : 380≤r) (b : r≤431) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span432 {r j : ℕ} (pr : r.Prime) (a : 432≤r) (b : r≤467) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span468 {r j : ℕ} (pr : r.Prime) (a : 468≤r) (b : r≤523) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span524 {r j : ℕ} (pr : r.Prime) (a : 524≤r) (b : r≤587) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span588 {r j : ℕ} (pr : r.Prime) (a : 588≤r) (b : r≤631) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span632 {r j : ℕ} (pr : r.Prime) (a : 632≤r) (b : r≤677) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span678 {r j : ℕ} (pr : r.Prime) (a : 678≤r) (b : r≤739) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span740 {r j : ℕ} (pr : r.Prime) (a : 740≤r) (b : r≤797) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span798 {r j : ℕ} (pr : r.Prime) (a : 798≤r) (b : r≤853) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span854 {r j : ℕ} (pr : r.Prime) (a : 854≤r) (b : r≤907) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span908 {r j : ℕ} (pr : r.Prime) (a : 908≤r) (b : r≤967) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span968 {r j : ℕ} (pr : r.Prime) (a : 968≤r) (b : r≤1019) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span1020 {r j : ℕ} (pr : r.Prime) (a : 1020≤r) (b : r≤1063) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1064 {r j : ℕ} (pr : r.Prime) (a : 1064≤r) (b : r≤1117) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1118 {r j : ℕ} (pr : r.Prime) (a : 1118≤r) (b : r≤1187) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span1188 {r j : ℕ} (pr : r.Prime) (a : 1188≤r) (b : r≤1237) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1238 {r j : ℕ} (pr : r.Prime) (a : 1238≤r) (b : r≤1297) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1298 {r j : ℕ} (pr : r.Prime) (a : 1298≤r) (b : r≤1367) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span1368 {r j : ℕ} (pr : r.Prime) (a : 1368≤r) (b : r≤1433) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1434 {r j : ℕ} (pr : r.Prime) (a : 1434≤r) (b : r≤1483) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1484 {r j : ℕ} (pr : r.Prime) (a : 1484≤r) (b : r≤1543) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span1544 {r j : ℕ} (pr : r.Prime) (a : 1544≤r) (b : r≤1597) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1598 {r j : ℕ} (pr : r.Prime) (a : 1598≤r) (b : r≤1637) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1638 {r j : ℕ} (pr : r.Prime) (a : 1638≤r) (b : r≤1709) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span1710 {r j : ℕ} (pr : r.Prime) (a : 1710≤r) (b : r≤1777) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1778 {r j : ℕ} (pr : r.Prime) (a : 1778≤r) (b : r≤1847) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1848 {r j : ℕ} (pr : r.Prime) (a : 1848≤r) (b : r≤1901) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span1902 {r j : ℕ} (pr : r.Prime) (a : 1902≤r) (b : r≤1979) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1980 {r j : ℕ} (pr : r.Prime) (a : 1980≤r) (b : r≤2027) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span2028 {r j : ℕ} (pr : r.Prime) (a : 2028≤r) (b : r≤2087) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span2088 {r j : ℕ} (pr : r.Prime) (a : 2088≤r) (b : r≤2141) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span2142 {r j : ℕ} (pr : r.Prime) (a : 2142≤r) (b : r≤2221) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span2222 {r j : ℕ} (pr : r.Prime) (a : 2222≤r) (b : r≤2281) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span2282 {r j : ℕ} (pr : r.Prime) (a : 2282≤r) (b : r≤2341) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span2342 {r j : ℕ} (pr : r.Prime) (a : 2342≤r) (b : r≤2389) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span2390 {r j : ℕ} (pr : r.Prime) (a : 2390≤r) (b : r≤2447) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span2448 {r j : ℕ} (pr : r.Prime) (a : 2448≤r) (b : r≤2539) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span2540 {r j : ℕ} (pr : r.Prime) (a : 2540≤r) (b : r≤2609) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span2610 {r j : ℕ} (pr : r.Prime) (a : 2610≤r) (b : r≤2671) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span2672 {r j : ℕ} (pr : r.Prime) (a : 2672≤r) (b : r≤2711) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span2712 {r j : ℕ} (pr : r.Prime) (a : 2712≤r) (b : r≤2767) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span2768 {r j : ℕ} (pr : r.Prime) (a : 2768≤r) (b : r≤2833) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span2834 {r j : ℕ} (pr : r.Prime) (a : 2834≤r) (b : r≤2897) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span2898 {r j : ℕ} (pr : r.Prime) (a : 2898≤r) (b : r≤2963) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span2964 {r j : ℕ} (pr : r.Prime) (a : 2964≤r) (b : r≤3037) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span3038 {r j : ℕ} (pr : r.Prime) (a : 3038≤r) (b : r≤3109) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span3110 {r j : ℕ} (pr : r.Prime) (a : 3110≤r) (b : r≤3187) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span3188 {r j : ℕ} (pr : r.Prime) (a : 3188≤r) (b : r≤3253) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span3254 {r j : ℕ} (pr : r.Prime) (a : 3254≤r) (b : r≤3319) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span3320 {r j : ℕ} (pr : r.Prime) (a : 3320≤r) (b : r≤3371) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span3372 {r j : ℕ} (pr : r.Prime) (a : 3372≤r) (b : r≤3457) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span3458 {r j : ℕ} (pr : r.Prime) (a : 3458≤r) (b : r≤3517) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span3518 {r j : ℕ} (pr : r.Prime) (a : 3518≤r) (b : r≤3559) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span3560 {r j : ℕ} (pr : r.Prime) (a : 3560≤r) (b : r≤3623) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span3624 {r j : ℕ} (pr : r.Prime) (a : 3624≤r) (b : r≤3691) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span3692 {r j : ℕ} (pr : r.Prime) (a : 3692≤r) (b : r≤3761) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span3762 {r j : ℕ} (pr : r.Prime) (a : 3762≤r) (b : r≤3823) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span3824 {r j : ℕ} (pr : r.Prime) (a : 3824≤r) (b : r≤3889) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span3890 {r j : ℕ} (pr : r.Prime) (a : 3890≤r) (b : r≤3943) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span3944 {r j : ℕ} (pr : r.Prime) (a : 3944≤r) (b : r≤4019) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span4020 {r j : ℕ} (pr : r.Prime) (a : 4020≤r) (b : r≤4091) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span4092 {r j : ℕ} (pr : r.Prime) (a : 4092≤r) (b : r≤4153) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span4154 {r j : ℕ} (pr : r.Prime) (a : 4154≤r) (b : r≤4229) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span4230 {r j : ℕ} (pr : r.Prime) (a : 4230≤r) (b : r≤4273) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span4274 {r j : ℕ} (pr : r.Prime) (a : 4274≤r) (b : r≤4357) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span4358 {r j : ℕ} (pr : r.Prime) (a : 4358≤r) (b : r≤4441) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span4442 {r j : ℕ} (pr : r.Prime) (a : 4442≤r) (b : r≤4507) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span4508 {r j : ℕ} (pr : r.Prime) (a : 4508≤r) (b : r≤4567) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span4568 {r j : ℕ} (pr : r.Prime) (a : 4568≤r) (b : r≤4643) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span4644 {r j : ℕ} (pr : r.Prime) (a : 4644≤r) (b : r≤4703) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span4704 {r j : ℕ} (pr : r.Prime) (a : 4704≤r) (b : r≤4787) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span4788 {r j : ℕ} (pr : r.Prime) (a : 4788≤r) (b : r≤4861) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span4862 {r j : ℕ} (pr : r.Prime) (a : 4862≤r) (b : r≤4933) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span4934 {r j : ℕ} (pr : r.Prime) (a : 4934≤r) (b : r≤4987) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span4988 {r j : ℕ} (pr : r.Prime) (a : 4988≤r) (b : r≤5039) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span5040 {r j : ℕ} (pr : r.Prime) (a : 5040≤r) (b : r≤5107) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span5108 {r j : ℕ} (pr : r.Prime) (a : 5108≤r) (b : r≤5189) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span5190 {r j : ℕ} (pr : r.Prime) (a : 5190≤r) (b : r≤5273) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span5274 {r j : ℕ} (pr : r.Prime) (a : 5274≤r) (b : r≤5347) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span5348 {r j : ℕ} (pr : r.Prime) (a : 5348≤r) (b : r≤5386) (jp : 0<j) (js : j≤limit 9 11 103 r) : test 9 11 103 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 103, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x103
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 103<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*103^b*r^c)≠(σ 1 (512*11^a*103^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=103) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 103) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 103 r → test 9 11 103 r j=true := by
    intro j jp js
    by_cases h104:r≤149
    · exact span104 pr (by omega) h104 jp js
    by_cases h150:r≤191
    · exact span150 pr (by omega) h150 jp js
    by_cases h192:r≤233
    · exact span192 pr (by omega) h192 jp js
    by_cases h234:r≤277
    · exact span234 pr (by omega) h234 jp js
    by_cases h278:r≤331
    · exact span278 pr (by omega) h278 jp js
    by_cases h332:r≤379
    · exact span332 pr (by omega) h332 jp js
    by_cases h380:r≤431
    · exact span380 pr (by omega) h380 jp js
    by_cases h432:r≤467
    · exact span432 pr (by omega) h432 jp js
    by_cases h468:r≤523
    · exact span468 pr (by omega) h468 jp js
    by_cases h524:r≤587
    · exact span524 pr (by omega) h524 jp js
    by_cases h588:r≤631
    · exact span588 pr (by omega) h588 jp js
    by_cases h632:r≤677
    · exact span632 pr (by omega) h632 jp js
    by_cases h678:r≤739
    · exact span678 pr (by omega) h678 jp js
    by_cases h740:r≤797
    · exact span740 pr (by omega) h740 jp js
    by_cases h798:r≤853
    · exact span798 pr (by omega) h798 jp js
    by_cases h854:r≤907
    · exact span854 pr (by omega) h854 jp js
    by_cases h908:r≤967
    · exact span908 pr (by omega) h908 jp js
    by_cases h968:r≤1019
    · exact span968 pr (by omega) h968 jp js
    by_cases h1020:r≤1063
    · exact span1020 pr (by omega) h1020 jp js
    by_cases h1064:r≤1117
    · exact span1064 pr (by omega) h1064 jp js
    by_cases h1118:r≤1187
    · exact span1118 pr (by omega) h1118 jp js
    by_cases h1188:r≤1237
    · exact span1188 pr (by omega) h1188 jp js
    by_cases h1238:r≤1297
    · exact span1238 pr (by omega) h1238 jp js
    by_cases h1298:r≤1367
    · exact span1298 pr (by omega) h1298 jp js
    by_cases h1368:r≤1433
    · exact span1368 pr (by omega) h1368 jp js
    by_cases h1434:r≤1483
    · exact span1434 pr (by omega) h1434 jp js
    by_cases h1484:r≤1543
    · exact span1484 pr (by omega) h1484 jp js
    by_cases h1544:r≤1597
    · exact span1544 pr (by omega) h1544 jp js
    by_cases h1598:r≤1637
    · exact span1598 pr (by omega) h1598 jp js
    by_cases h1638:r≤1709
    · exact span1638 pr (by omega) h1638 jp js
    by_cases h1710:r≤1777
    · exact span1710 pr (by omega) h1710 jp js
    by_cases h1778:r≤1847
    · exact span1778 pr (by omega) h1778 jp js
    by_cases h1848:r≤1901
    · exact span1848 pr (by omega) h1848 jp js
    by_cases h1902:r≤1979
    · exact span1902 pr (by omega) h1902 jp js
    by_cases h1980:r≤2027
    · exact span1980 pr (by omega) h1980 jp js
    by_cases h2028:r≤2087
    · exact span2028 pr (by omega) h2028 jp js
    by_cases h2088:r≤2141
    · exact span2088 pr (by omega) h2088 jp js
    by_cases h2142:r≤2221
    · exact span2142 pr (by omega) h2142 jp js
    by_cases h2222:r≤2281
    · exact span2222 pr (by omega) h2222 jp js
    by_cases h2282:r≤2341
    · exact span2282 pr (by omega) h2282 jp js
    by_cases h2342:r≤2389
    · exact span2342 pr (by omega) h2342 jp js
    by_cases h2390:r≤2447
    · exact span2390 pr (by omega) h2390 jp js
    by_cases h2448:r≤2539
    · exact span2448 pr (by omega) h2448 jp js
    by_cases h2540:r≤2609
    · exact span2540 pr (by omega) h2540 jp js
    by_cases h2610:r≤2671
    · exact span2610 pr (by omega) h2610 jp js
    by_cases h2672:r≤2711
    · exact span2672 pr (by omega) h2672 jp js
    by_cases h2712:r≤2767
    · exact span2712 pr (by omega) h2712 jp js
    by_cases h2768:r≤2833
    · exact span2768 pr (by omega) h2768 jp js
    by_cases h2834:r≤2897
    · exact span2834 pr (by omega) h2834 jp js
    by_cases h2898:r≤2963
    · exact span2898 pr (by omega) h2898 jp js
    by_cases h2964:r≤3037
    · exact span2964 pr (by omega) h2964 jp js
    by_cases h3038:r≤3109
    · exact span3038 pr (by omega) h3038 jp js
    by_cases h3110:r≤3187
    · exact span3110 pr (by omega) h3110 jp js
    by_cases h3188:r≤3253
    · exact span3188 pr (by omega) h3188 jp js
    by_cases h3254:r≤3319
    · exact span3254 pr (by omega) h3254 jp js
    by_cases h3320:r≤3371
    · exact span3320 pr (by omega) h3320 jp js
    by_cases h3372:r≤3457
    · exact span3372 pr (by omega) h3372 jp js
    by_cases h3458:r≤3517
    · exact span3458 pr (by omega) h3458 jp js
    by_cases h3518:r≤3559
    · exact span3518 pr (by omega) h3518 jp js
    by_cases h3560:r≤3623
    · exact span3560 pr (by omega) h3560 jp js
    by_cases h3624:r≤3691
    · exact span3624 pr (by omega) h3624 jp js
    by_cases h3692:r≤3761
    · exact span3692 pr (by omega) h3692 jp js
    by_cases h3762:r≤3823
    · exact span3762 pr (by omega) h3762 jp js
    by_cases h3824:r≤3889
    · exact span3824 pr (by omega) h3824 jp js
    by_cases h3890:r≤3943
    · exact span3890 pr (by omega) h3890 jp js
    by_cases h3944:r≤4019
    · exact span3944 pr (by omega) h3944 jp js
    by_cases h4020:r≤4091
    · exact span4020 pr (by omega) h4020 jp js
    by_cases h4092:r≤4153
    · exact span4092 pr (by omega) h4092 jp js
    by_cases h4154:r≤4229
    · exact span4154 pr (by omega) h4154 jp js
    by_cases h4230:r≤4273
    · exact span4230 pr (by omega) h4230 jp js
    by_cases h4274:r≤4357
    · exact span4274 pr (by omega) h4274 jp js
    by_cases h4358:r≤4441
    · exact span4358 pr (by omega) h4358 jp js
    by_cases h4442:r≤4507
    · exact span4442 pr (by omega) h4442 jp js
    by_cases h4508:r≤4567
    · exact span4508 pr (by omega) h4508 jp js
    by_cases h4568:r≤4643
    · exact span4568 pr (by omega) h4568 jp js
    by_cases h4644:r≤4703
    · exact span4644 pr (by omega) h4644 jp js
    by_cases h4704:r≤4787
    · exact span4704 pr (by omega) h4704 jp js
    by_cases h4788:r≤4861
    · exact span4788 pr (by omega) h4788 jp js
    by_cases h4862:r≤4933
    · exact span4862 pr (by omega) h4862 jp js
    by_cases h4934:r≤4987
    · exact span4934 pr (by omega) h4934 jp js
    by_cases h4988:r≤5039
    · exact span4988 pr (by omega) h4988 jp js
    by_cases h5040:r≤5107
    · exact span5040 pr (by omega) h5040 jp js
    by_cases h5108:r≤5189
    · exact span5108 pr (by omega) h5108 jp js
    by_cases h5190:r≤5273
    · exact span5190 pr (by omega) h5190 jp js
    by_cases h5274:r≤5347
    · exact span5274 pr (by omega) h5274 jp js
    exact span5348 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=103) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x103

end

section

/-! Original equality on the bounded prime family (11, 107, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x107
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span108 {r j : ℕ} (pr : r.Prime) (a : 108≤r) (b : r≤151) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span152 {r j : ℕ} (pr : r.Prime) (a : 152≤r) (b : r≤193) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span194 {r j : ℕ} (pr : r.Prime) (a : 194≤r) (b : r≤239) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x107

end

section

/-! Original equality on the bounded prime family (11, 107, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x107
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span240 {r j : ℕ} (pr : r.Prime) (a : 240≤r) (b : r≤281) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span282 {r j : ℕ} (pr : r.Prime) (a : 282≤r) (b : r≤337) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span338 {r j : ℕ} (pr : r.Prime) (a : 338≤r) (b : r≤383) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x107

end

section

/-! Original equality on the bounded prime family (11, 107, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x107
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span384 {r j : ℕ} (pr : r.Prime) (a : 384≤r) (b : r≤433) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span434 {r j : ℕ} (pr : r.Prime) (a : 434≤r) (b : r≤479) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span480 {r j : ℕ} (pr : r.Prime) (a : 480≤r) (b : r≤541) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x107

end

section

/-! Original equality on the bounded prime family (11, 107, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x107
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span542 {r j : ℕ} (pr : r.Prime) (a : 542≤r) (b : r≤593) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span594 {r j : ℕ} (pr : r.Prime) (a : 594≤r) (b : r≤641) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span642 {r j : ℕ} (pr : r.Prime) (a : 642≤r) (b : r≤683) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x107

end

section

/-! Original equality on the bounded prime family (11, 107, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x107
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span684 {r j : ℕ} (pr : r.Prime) (a : 684≤r) (b : r≤743) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span744 {r j : ℕ} (pr : r.Prime) (a : 744≤r) (b : r≤809) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span810 {r j : ℕ} (pr : r.Prime) (a : 810≤r) (b : r≤857) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x107

end

section

/-! Original equality on the bounded prime family (11, 107, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x107
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span858 {r j : ℕ} (pr : r.Prime) (a : 858≤r) (b : r≤911) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span912 {r j : ℕ} (pr : r.Prime) (a : 912≤r) (b : r≤971) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span972 {r j : ℕ} (pr : r.Prime) (a : 972≤r) (b : r≤1021) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x107

end

section

/-! Original equality on the bounded prime family (11, 107, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x107
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span1022 {r j : ℕ} (pr : r.Prime) (a : 1022≤r) (b : r≤1069) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1070 {r j : ℕ} (pr : r.Prime) (a : 1070≤r) (b : r≤1123) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1124 {r j : ℕ} (pr : r.Prime) (a : 1124≤r) (b : r≤1193) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x107

end

section

/-! Original equality on the bounded prime family (11, 107, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x107
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span1194 {r j : ℕ} (pr : r.Prime) (a : 1194≤r) (b : r≤1249) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1250 {r j : ℕ} (pr : r.Prime) (a : 1250≤r) (b : r≤1301) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1302 {r j : ℕ} (pr : r.Prime) (a : 1302≤r) (b : r≤1373) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x107

end

section

/-! Original equality on the bounded prime family (11, 107, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x107
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span1374 {r j : ℕ} (pr : r.Prime) (a : 1374≤r) (b : r≤1439) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1440 {r j : ℕ} (pr : r.Prime) (a : 1440≤r) (b : r≤1487) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1488 {r j : ℕ} (pr : r.Prime) (a : 1488≤r) (b : r≤1549) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x107

end

section

/-! Original equality on the bounded prime family (11, 107, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x107
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span1550 {r j : ℕ} (pr : r.Prime) (a : 1550≤r) (b : r≤1601) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1602 {r j : ℕ} (pr : r.Prime) (a : 1602≤r) (b : r≤1657) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1658 {r j : ℕ} (pr : r.Prime) (a : 1658≤r) (b : r≤1721) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x107

end

section

/-! Original equality on the bounded prime family (11, 107, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x107
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span1722 {r j : ℕ} (pr : r.Prime) (a : 1722≤r) (b : r≤1783) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1784 {r j : ℕ} (pr : r.Prime) (a : 1784≤r) (b : r≤1811) (jp : 0<j) (js : j≤limit 9 11 107 r) : test 9 11 107 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x107

end

section

/-! Original equality on the bounded prime family (11, 107, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x107
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 107<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*107^b*r^c)≠(σ 1 (512*11^a*107^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=107) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 107) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 107 r → test 9 11 107 r j=true := by
    intro j jp js
    by_cases h108:r≤151
    · exact span108 pr (by omega) h108 jp js
    by_cases h152:r≤193
    · exact span152 pr (by omega) h152 jp js
    by_cases h194:r≤239
    · exact span194 pr (by omega) h194 jp js
    by_cases h240:r≤281
    · exact span240 pr (by omega) h240 jp js
    by_cases h282:r≤337
    · exact span282 pr (by omega) h282 jp js
    by_cases h338:r≤383
    · exact span338 pr (by omega) h338 jp js
    by_cases h384:r≤433
    · exact span384 pr (by omega) h384 jp js
    by_cases h434:r≤479
    · exact span434 pr (by omega) h434 jp js
    by_cases h480:r≤541
    · exact span480 pr (by omega) h480 jp js
    by_cases h542:r≤593
    · exact span542 pr (by omega) h542 jp js
    by_cases h594:r≤641
    · exact span594 pr (by omega) h594 jp js
    by_cases h642:r≤683
    · exact span642 pr (by omega) h642 jp js
    by_cases h684:r≤743
    · exact span684 pr (by omega) h684 jp js
    by_cases h744:r≤809
    · exact span744 pr (by omega) h744 jp js
    by_cases h810:r≤857
    · exact span810 pr (by omega) h810 jp js
    by_cases h858:r≤911
    · exact span858 pr (by omega) h858 jp js
    by_cases h912:r≤971
    · exact span912 pr (by omega) h912 jp js
    by_cases h972:r≤1021
    · exact span972 pr (by omega) h972 jp js
    by_cases h1022:r≤1069
    · exact span1022 pr (by omega) h1022 jp js
    by_cases h1070:r≤1123
    · exact span1070 pr (by omega) h1070 jp js
    by_cases h1124:r≤1193
    · exact span1124 pr (by omega) h1124 jp js
    by_cases h1194:r≤1249
    · exact span1194 pr (by omega) h1194 jp js
    by_cases h1250:r≤1301
    · exact span1250 pr (by omega) h1250 jp js
    by_cases h1302:r≤1373
    · exact span1302 pr (by omega) h1302 jp js
    by_cases h1374:r≤1439
    · exact span1374 pr (by omega) h1374 jp js
    by_cases h1440:r≤1487
    · exact span1440 pr (by omega) h1440 jp js
    by_cases h1488:r≤1549
    · exact span1488 pr (by omega) h1488 jp js
    by_cases h1550:r≤1601
    · exact span1550 pr (by omega) h1550 jp js
    by_cases h1602:r≤1657
    · exact span1602 pr (by omega) h1602 jp js
    by_cases h1658:r≤1721
    · exact span1658 pr (by omega) h1658 jp js
    by_cases h1722:r≤1783
    · exact span1722 pr (by omega) h1722 jp js
    exact span1784 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=107) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x107

end

section

/-! Original equality on the bounded prime family (11, 109, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x109
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span110 {r j : ℕ} (pr : r.Prime) (a : 110≤r) (b : r≤157) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span158 {r j : ℕ} (pr : r.Prime) (a : 158≤r) (b : r≤197) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span198 {r j : ℕ} (pr : r.Prime) (a : 198≤r) (b : r≤241) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x109

end

section

/-! Original equality on the bounded prime family (11, 109, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x109
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span242 {r j : ℕ} (pr : r.Prime) (a : 242≤r) (b : r≤283) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span284 {r j : ℕ} (pr : r.Prime) (a : 284≤r) (b : r≤347) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span348 {r j : ℕ} (pr : r.Prime) (a : 348≤r) (b : r≤389) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x109

end

section

/-! Original equality on the bounded prime family (11, 109, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x109
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span390 {r j : ℕ} (pr : r.Prime) (a : 390≤r) (b : r≤439) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span440 {r j : ℕ} (pr : r.Prime) (a : 440≤r) (b : r≤487) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span488 {r j : ℕ} (pr : r.Prime) (a : 488≤r) (b : r≤547) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x109

end

section

/-! Original equality on the bounded prime family (11, 109, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x109
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span548 {r j : ℕ} (pr : r.Prime) (a : 548≤r) (b : r≤599) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span600 {r j : ℕ} (pr : r.Prime) (a : 600≤r) (b : r≤643) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span644 {r j : ℕ} (pr : r.Prime) (a : 644≤r) (b : r≤691) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x109

end

section

/-! Original equality on the bounded prime family (11, 109, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x109
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span692 {r j : ℕ} (pr : r.Prime) (a : 692≤r) (b : r≤751) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span752 {r j : ℕ} (pr : r.Prime) (a : 752≤r) (b : r≤811) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span812 {r j : ℕ} (pr : r.Prime) (a : 812≤r) (b : r≤859) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x109

end

section

/-! Original equality on the bounded prime family (11, 109, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x109
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span860 {r j : ℕ} (pr : r.Prime) (a : 860≤r) (b : r≤919) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span920 {r j : ℕ} (pr : r.Prime) (a : 920≤r) (b : r≤977) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span978 {r j : ℕ} (pr : r.Prime) (a : 978≤r) (b : r≤1031) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x109

end

section

/-! Original equality on the bounded prime family (11, 109, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x109
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span1032 {r j : ℕ} (pr : r.Prime) (a : 1032≤r) (b : r≤1087) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1088 {r j : ℕ} (pr : r.Prime) (a : 1088≤r) (b : r≤1129) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1130 {r j : ℕ} (pr : r.Prime) (a : 1130≤r) (b : r≤1201) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x109

end

section

/-! Original equality on the bounded prime family (11, 109, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x109
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span1202 {r j : ℕ} (pr : r.Prime) (a : 1202≤r) (b : r≤1259) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1260 {r j : ℕ} (pr : r.Prime) (a : 1260≤r) (b : r≤1303) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span1304 {r j : ℕ} (pr : r.Prime) (a : 1304≤r) (b : r≤1379) (jp : 0<j) (js : j≤limit 9 11 109 r) : test 9 11 109 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x109

end

section

/-! Original equality on the bounded prime family (11, 109, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x109
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 109<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*109^b*r^c)≠(σ 1 (512*11^a*109^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=109) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 109) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 109 r → test 9 11 109 r j=true := by
    intro j jp js
    by_cases h110:r≤157
    · exact span110 pr (by omega) h110 jp js
    by_cases h158:r≤197
    · exact span158 pr (by omega) h158 jp js
    by_cases h198:r≤241
    · exact span198 pr (by omega) h198 jp js
    by_cases h242:r≤283
    · exact span242 pr (by omega) h242 jp js
    by_cases h284:r≤347
    · exact span284 pr (by omega) h284 jp js
    by_cases h348:r≤389
    · exact span348 pr (by omega) h348 jp js
    by_cases h390:r≤439
    · exact span390 pr (by omega) h390 jp js
    by_cases h440:r≤487
    · exact span440 pr (by omega) h440 jp js
    by_cases h488:r≤547
    · exact span488 pr (by omega) h488 jp js
    by_cases h548:r≤599
    · exact span548 pr (by omega) h548 jp js
    by_cases h600:r≤643
    · exact span600 pr (by omega) h600 jp js
    by_cases h644:r≤691
    · exact span644 pr (by omega) h644 jp js
    by_cases h692:r≤751
    · exact span692 pr (by omega) h692 jp js
    by_cases h752:r≤811
    · exact span752 pr (by omega) h752 jp js
    by_cases h812:r≤859
    · exact span812 pr (by omega) h812 jp js
    by_cases h860:r≤919
    · exact span860 pr (by omega) h860 jp js
    by_cases h920:r≤977
    · exact span920 pr (by omega) h920 jp js
    by_cases h978:r≤1031
    · exact span978 pr (by omega) h978 jp js
    by_cases h1032:r≤1087
    · exact span1032 pr (by omega) h1032 jp js
    by_cases h1088:r≤1129
    · exact span1088 pr (by omega) h1088 jp js
    by_cases h1130:r≤1201
    · exact span1130 pr (by omega) h1130 jp js
    by_cases h1202:r≤1259
    · exact span1202 pr (by omega) h1202 jp js
    by_cases h1260:r≤1303
    · exact span1260 pr (by omega) h1260 jp js
    exact span1304 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=109) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x109

end

section

/-! Original equality on the bounded prime family (11, 113, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x113
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span114 {r j : ℕ} (pr : r.Prime) (a : 114≤r) (b : r≤163) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span164 {r j : ℕ} (pr : r.Prime) (a : 164≤r) (b : r≤199) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span200 {r j : ℕ} (pr : r.Prime) (a : 200≤r) (b : r≤251) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x113

end

section

/-! Original equality on the bounded prime family (11, 113, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x113
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span252 {r j : ℕ} (pr : r.Prime) (a : 252≤r) (b : r≤293) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span294 {r j : ℕ} (pr : r.Prime) (a : 294≤r) (b : r≤349) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span350 {r j : ℕ} (pr : r.Prime) (a : 350≤r) (b : r≤397) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x113

end

section

/-! Original equality on the bounded prime family (11, 113, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x113
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span398 {r j : ℕ} (pr : r.Prime) (a : 398≤r) (b : r≤443) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span444 {r j : ℕ} (pr : r.Prime) (a : 444≤r) (b : r≤491) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span492 {r j : ℕ} (pr : r.Prime) (a : 492≤r) (b : r≤557) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x113

end

section

/-! Original equality on the bounded prime family (11, 113, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x113
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span558 {r j : ℕ} (pr : r.Prime) (a : 558≤r) (b : r≤601) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span602 {r j : ℕ} (pr : r.Prime) (a : 602≤r) (b : r≤647) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span648 {r j : ℕ} (pr : r.Prime) (a : 648≤r) (b : r≤701) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x113

end

section

/-! Original equality on the bounded prime family (11, 113, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x113
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span702 {r j : ℕ} (pr : r.Prime) (a : 702≤r) (b : r≤757) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span758 {r j : ℕ} (pr : r.Prime) (a : 758≤r) (b : r≤821) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span822 {r j : ℕ} (pr : r.Prime) (a : 822≤r) (b : r≤863) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x113

end

section

/-! Original equality on the bounded prime family (11, 113, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x113
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span864 {r j : ℕ} (pr : r.Prime) (a : 864≤r) (b : r≤929) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span930 {r j : ℕ} (pr : r.Prime) (a : 930≤r) (b : r≤950) (jp : 0<j) (js : j≤limit 9 11 113 r) : test 9 11 113 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x113

end

section

/-! Original equality on the bounded prime family (11, 113, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x113
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 113<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*113^b*r^c)≠(σ 1 (512*11^a*113^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=113) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 113) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 113 r → test 9 11 113 r j=true := by
    intro j jp js
    by_cases h114:r≤163
    · exact span114 pr (by omega) h114 jp js
    by_cases h164:r≤199
    · exact span164 pr (by omega) h164 jp js
    by_cases h200:r≤251
    · exact span200 pr (by omega) h200 jp js
    by_cases h252:r≤293
    · exact span252 pr (by omega) h252 jp js
    by_cases h294:r≤349
    · exact span294 pr (by omega) h294 jp js
    by_cases h350:r≤397
    · exact span350 pr (by omega) h350 jp js
    by_cases h398:r≤443
    · exact span398 pr (by omega) h398 jp js
    by_cases h444:r≤491
    · exact span444 pr (by omega) h444 jp js
    by_cases h492:r≤557
    · exact span492 pr (by omega) h492 jp js
    by_cases h558:r≤601
    · exact span558 pr (by omega) h558 jp js
    by_cases h602:r≤647
    · exact span602 pr (by omega) h602 jp js
    by_cases h648:r≤701
    · exact span648 pr (by omega) h648 jp js
    by_cases h702:r≤757
    · exact span702 pr (by omega) h702 jp js
    by_cases h758:r≤821
    · exact span758 pr (by omega) h758 jp js
    by_cases h822:r≤863
    · exact span822 pr (by omega) h822 jp js
    by_cases h864:r≤929
    · exact span864 pr (by omega) h864 jp js
    exact span930 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=113) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x113

end

section

/-! Original equality on the bounded prime family (11, 127, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x127
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span128 {r j : ℕ} (pr : r.Prime) (a : 128≤r) (b : r≤167) (jp : 0<j) (js : j≤limit 9 11 127 r) : test 9 11 127 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span168 {r j : ℕ} (pr : r.Prime) (a : 168≤r) (b : r≤211) (jp : 0<j) (js : j≤limit 9 11 127 r) : test 9 11 127 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span212 {r j : ℕ} (pr : r.Prime) (a : 212≤r) (b : r≤257) (jp : 0<j) (js : j≤limit 9 11 127 r) : test 9 11 127 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x127

end

section

/-! Original equality on the bounded prime family (11, 127, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x127
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span258 {r j : ℕ} (pr : r.Prime) (a : 258≤r) (b : r≤307) (jp : 0<j) (js : j≤limit 9 11 127 r) : test 9 11 127 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span308 {r j : ℕ} (pr : r.Prime) (a : 308≤r) (b : r≤353) (jp : 0<j) (js : j≤limit 9 11 127 r) : test 9 11 127 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span354 {r j : ℕ} (pr : r.Prime) (a : 354≤r) (b : r≤401) (jp : 0<j) (js : j≤limit 9 11 127 r) : test 9 11 127 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x127

end

section

/-! Original equality on the bounded prime family (11, 127, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x127
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span402 {r j : ℕ} (pr : r.Prime) (a : 402≤r) (b : r≤449) (jp : 0<j) (js : j≤limit 9 11 127 r) : test 9 11 127 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span450 {r j : ℕ} (pr : r.Prime) (a : 450≤r) (b : r≤491) (jp : 0<j) (js : j≤limit 9 11 127 r) : test 9 11 127 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x127

end

section

/-! Original equality on the bounded prime family (11, 127, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x127
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 127<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*127^b*r^c)≠(σ 1 (512*11^a*127^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=127) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 127) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 127 r → test 9 11 127 r j=true := by
    intro j jp js
    by_cases h128:r≤167
    · exact span128 pr (by omega) h128 jp js
    by_cases h168:r≤211
    · exact span168 pr (by omega) h168 jp js
    by_cases h212:r≤257
    · exact span212 pr (by omega) h212 jp js
    by_cases h258:r≤307
    · exact span258 pr (by omega) h258 jp js
    by_cases h308:r≤353
    · exact span308 pr (by omega) h308 jp js
    by_cases h354:r≤401
    · exact span354 pr (by omega) h354 jp js
    by_cases h402:r≤449
    · exact span402 pr (by omega) h402 jp js
    exact span450 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=127) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x127

end

section

/-! Original equality on the bounded prime family (11, 131, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x131
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span132 {r j : ℕ} (pr : r.Prime) (a : 132≤r) (b : r≤173) (jp : 0<j) (js : j≤limit 9 11 131 r) : test 9 11 131 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span174 {r j : ℕ} (pr : r.Prime) (a : 174≤r) (b : r≤223) (jp : 0<j) (js : j≤limit 9 11 131 r) : test 9 11 131 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span224 {r j : ℕ} (pr : r.Prime) (a : 224≤r) (b : r≤263) (jp : 0<j) (js : j≤limit 9 11 131 r) : test 9 11 131 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x131

end

section

/-! Original equality on the bounded prime family (11, 131, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x131
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span264 {r j : ℕ} (pr : r.Prime) (a : 264≤r) (b : r≤311) (jp : 0<j) (js : j≤limit 9 11 131 r) : test 9 11 131 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span312 {r j : ℕ} (pr : r.Prime) (a : 312≤r) (b : r≤359) (jp : 0<j) (js : j≤limit 9 11 131 r) : test 9 11 131 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span360 {r j : ℕ} (pr : r.Prime) (a : 360≤r) (b : r≤409) (jp : 0<j) (js : j≤limit 9 11 131 r) : test 9 11 131 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x131

end

section

/-! Original equality on the bounded prime family (11, 131, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x131
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span410 {r j : ℕ} (pr : r.Prime) (a : 410≤r) (b : r≤439) (jp : 0<j) (js : j≤limit 9 11 131 r) : test 9 11 131 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x131

end

section

/-! Original equality on the bounded prime family (11, 131, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x131
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 131<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*131^b*r^c)≠(σ 1 (512*11^a*131^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=131) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 131) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 131 r → test 9 11 131 r j=true := by
    intro j jp js
    by_cases h132:r≤173
    · exact span132 pr (by omega) h132 jp js
    by_cases h174:r≤223
    · exact span174 pr (by omega) h174 jp js
    by_cases h224:r≤263
    · exact span224 pr (by omega) h224 jp js
    by_cases h264:r≤311
    · exact span264 pr (by omega) h264 jp js
    by_cases h312:r≤359
    · exact span312 pr (by omega) h312 jp js
    by_cases h360:r≤409
    · exact span360 pr (by omega) h360 jp js
    exact span410 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=131) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x131

end

section

/-! Original equality on the bounded prime family (11, 137, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x137
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span138 {r j : ℕ} (pr : r.Prime) (a : 138≤r) (b : r≤179) (jp : 0<j) (js : j≤limit 9 11 137 r) : test 9 11 137 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span180 {r j : ℕ} (pr : r.Prime) (a : 180≤r) (b : r≤227) (jp : 0<j) (js : j≤limit 9 11 137 r) : test 9 11 137 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span228 {r j : ℕ} (pr : r.Prime) (a : 228≤r) (b : r≤269) (jp : 0<j) (js : j≤limit 9 11 137 r) : test 9 11 137 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x137

end

section

/-! Original equality on the bounded prime family (11, 137, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x137
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span270 {r j : ℕ} (pr : r.Prime) (a : 270≤r) (b : r≤313) (jp : 0<j) (js : j≤limit 9 11 137 r) : test 9 11 137 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span314 {r j : ℕ} (pr : r.Prime) (a : 314≤r) (b : r≤367) (jp : 0<j) (js : j≤limit 9 11 137 r) : test 9 11 137 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span368 {r j : ℕ} (pr : r.Prime) (a : 368≤r) (b : r≤382) (jp : 0<j) (js : j≤limit 9 11 137 r) : test 9 11 137 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x137

end

section

/-! Original equality on the bounded prime family (11, 137, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x137
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 137<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*137^b*r^c)≠(σ 1 (512*11^a*137^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=137) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 137) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 137 r → test 9 11 137 r j=true := by
    intro j jp js
    by_cases h138:r≤179
    · exact span138 pr (by omega) h138 jp js
    by_cases h180:r≤227
    · exact span180 pr (by omega) h180 jp js
    by_cases h228:r≤269
    · exact span228 pr (by omega) h228 jp js
    by_cases h270:r≤313
    · exact span270 pr (by omega) h270 jp js
    by_cases h314:r≤367
    · exact span314 pr (by omega) h314 jp js
    exact span368 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=137) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x137

end

section

/-! Original equality on the bounded prime family (11, 139, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x139
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span140 {r j : ℕ} (pr : r.Prime) (a : 140≤r) (b : r≤181) (jp : 0<j) (js : j≤limit 9 11 139 r) : test 9 11 139 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span182 {r j : ℕ} (pr : r.Prime) (a : 182≤r) (b : r≤229) (jp : 0<j) (js : j≤limit 9 11 139 r) : test 9 11 139 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span230 {r j : ℕ} (pr : r.Prime) (a : 230≤r) (b : r≤271) (jp : 0<j) (js : j≤limit 9 11 139 r) : test 9 11 139 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x139

end

section

/-! Original equality on the bounded prime family (11, 139, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x139
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span272 {r j : ℕ} (pr : r.Prime) (a : 272≤r) (b : r≤317) (jp : 0<j) (js : j≤limit 9 11 139 r) : test 9 11 139 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span318 {r j : ℕ} (pr : r.Prime) (a : 318≤r) (b : r≤367) (jp : 0<j) (js : j≤limit 9 11 139 r) : test 9 11 139 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x139

end

section

/-! Original equality on the bounded prime family (11, 139, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x139
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 139<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*139^b*r^c)≠(σ 1 (512*11^a*139^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=139) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 139) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 139 r → test 9 11 139 r j=true := by
    intro j jp js
    by_cases h140:r≤181
    · exact span140 pr (by omega) h140 jp js
    by_cases h182:r≤229
    · exact span182 pr (by omega) h182 jp js
    by_cases h230:r≤271
    · exact span230 pr (by omega) h230 jp js
    by_cases h272:r≤317
    · exact span272 pr (by omega) h272 jp js
    exact span318 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=139) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x139

end

section

/-! Original equality on the bounded prime family (11, 149, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x149
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span150 {r j : ℕ} (pr : r.Prime) (a : 150≤r) (b : r≤191) (jp : 0<j) (js : j≤limit 9 11 149 r) : test 9 11 149 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span192 {r j : ℕ} (pr : r.Prime) (a : 192≤r) (b : r≤233) (jp : 0<j) (js : j≤limit 9 11 149 r) : test 9 11 149 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span234 {r j : ℕ} (pr : r.Prime) (a : 234≤r) (b : r≤277) (jp : 0<j) (js : j≤limit 9 11 149 r) : test 9 11 149 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x149

end

section

/-! Original equality on the bounded prime family (11, 149, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x149
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span278 {r j : ℕ} (pr : r.Prime) (a : 278≤r) (b : r≤312) (jp : 0<j) (js : j≤limit 9 11 149 r) : test 9 11 149 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x149

end

section

/-! Original equality on the bounded prime family (11, 149, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x149
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 149<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*149^b*r^c)≠(σ 1 (512*11^a*149^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=149) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 149) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 149 r → test 9 11 149 r j=true := by
    intro j jp js
    by_cases h150:r≤191
    · exact span150 pr (by omega) h150 jp js
    by_cases h192:r≤233
    · exact span192 pr (by omega) h192 jp js
    by_cases h234:r≤277
    · exact span234 pr (by omega) h234 jp js
    exact span278 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=149) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x149

end

section

/-! Original equality on the bounded prime family (11, 151, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x151
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span152 {r j : ℕ} (pr : r.Prime) (a : 152≤r) (b : r≤193) (jp : 0<j) (js : j≤limit 9 11 151 r) : test 9 11 151 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span194 {r j : ℕ} (pr : r.Prime) (a : 194≤r) (b : r≤239) (jp : 0<j) (js : j≤limit 9 11 151 r) : test 9 11 151 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span240 {r j : ℕ} (pr : r.Prime) (a : 240≤r) (b : r≤281) (jp : 0<j) (js : j≤limit 9 11 151 r) : test 9 11 151 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x151

end

section

/-! Original equality on the bounded prime family (11, 151, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x151
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span282 {r j : ℕ} (pr : r.Prime) (a : 282≤r) (b : r≤303) (jp : 0<j) (js : j≤limit 9 11 151 r) : test 9 11 151 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x151

end

section

/-! Original equality on the bounded prime family (11, 151, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x151
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 151<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*151^b*r^c)≠(σ 1 (512*11^a*151^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=151) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 151) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 151 r → test 9 11 151 r j=true := by
    intro j jp js
    by_cases h152:r≤193
    · exact span152 pr (by omega) h152 jp js
    by_cases h194:r≤239
    · exact span194 pr (by omega) h194 jp js
    by_cases h240:r≤281
    · exact span240 pr (by omega) h240 jp js
    exact span282 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=151) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x151

end

section

/-! Original equality on the bounded prime family (11, 157, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x157
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span158 {r j : ℕ} (pr : r.Prime) (a : 158≤r) (b : r≤197) (jp : 0<j) (js : j≤limit 9 11 157 r) : test 9 11 157 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span198 {r j : ℕ} (pr : r.Prime) (a : 198≤r) (b : r≤241) (jp : 0<j) (js : j≤limit 9 11 157 r) : test 9 11 157 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span242 {r j : ℕ} (pr : r.Prime) (a : 242≤r) (b : r≤282) (jp : 0<j) (js : j≤limit 9 11 157 r) : test 9 11 157 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x157

end

section

/-! Original equality on the bounded prime family (11, 157, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x157
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 157<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*157^b*r^c)≠(σ 1 (512*11^a*157^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=157) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 157) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 157 r → test 9 11 157 r j=true := by
    intro j jp js
    by_cases h158:r≤197
    · exact span158 pr (by omega) h158 jp js
    by_cases h198:r≤241
    · exact span198 pr (by omega) h198 jp js
    exact span242 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=157) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x157

end

section

/-! Original equality on the bounded prime family (11, 163, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x163
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span164 {r j : ℕ} (pr : r.Prime) (a : 164≤r) (b : r≤199) (jp : 0<j) (js : j≤limit 9 11 163 r) : test 9 11 163 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span200 {r j : ℕ} (pr : r.Prime) (a : 200≤r) (b : r≤251) (jp : 0<j) (js : j≤limit 9 11 163 r) : test 9 11 163 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span252 {r j : ℕ} (pr : r.Prime) (a : 252≤r) (b : r≤264) (jp : 0<j) (js : j≤limit 9 11 163 r) : test 9 11 163 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x163

end

section

/-! Original equality on the bounded prime family (11, 163, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x163
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 163<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*163^b*r^c)≠(σ 1 (512*11^a*163^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=163) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 163) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 163 r → test 9 11 163 r j=true := by
    intro j jp js
    by_cases h164:r≤199
    · exact span164 pr (by omega) h164 jp js
    by_cases h200:r≤251
    · exact span200 pr (by omega) h200 jp js
    exact span252 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=163) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x163

end

section

/-! Original equality on the bounded prime family (11, 167, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x167
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span168 {r j : ℕ} (pr : r.Prime) (a : 168≤r) (b : r≤211) (jp : 0<j) (js : j≤limit 9 11 167 r) : test 9 11 167 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span212 {r j : ℕ} (pr : r.Prime) (a : 212≤r) (b : r≤254) (jp : 0<j) (js : j≤limit 9 11 167 r) : test 9 11 167 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x167

end

section

/-! Original equality on the bounded prime family (11, 167, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x167
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 167<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*167^b*r^c)≠(σ 1 (512*11^a*167^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=167) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 167) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 167 r → test 9 11 167 r j=true := by
    intro j jp js
    by_cases h168:r≤211
    · exact span168 pr (by omega) h168 jp js
    exact span212 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=167) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x167

end

section

/-! Original equality on the bounded prime family (11, 173, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x173
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span174 {r j : ℕ} (pr : r.Prime) (a : 174≤r) (b : r≤223) (jp : 0<j) (js : j≤limit 9 11 173 r) : test 9 11 173 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span224 {r j : ℕ} (pr : r.Prime) (a : 224≤r) (b : r≤241) (jp : 0<j) (js : j≤limit 9 11 173 r) : test 9 11 173 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x173

end

section

/-! Original equality on the bounded prime family (11, 173, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x173
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 173<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*173^b*r^c)≠(σ 1 (512*11^a*173^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=173) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 173) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 173 r → test 9 11 173 r j=true := by
    intro j jp js
    by_cases h174:r≤223
    · exact span174 pr (by omega) h174 jp js
    exact span224 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=173) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x173

end

section

/-! Original equality on the bounded prime family (11, 179, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x179
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span180 {r j : ℕ} (pr : r.Prime) (a : 180≤r) (b : r≤227) (jp : 0<j) (js : j≤limit 9 11 179 r) : test 9 11 179 r j=true := by
  apply within pr a b jp js <;> decide +kernel
theorem span228 {r j : ℕ} (pr : r.Prime) (a : 228≤r) (b : r≤230) (jp : 0<j) (js : j≤limit 9 11 179 r) : test 9 11 179 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x179

end

section

/-! Original equality on the bounded prime family (11, 179, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x179
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 179<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*179^b*r^c)≠(σ 1 (512*11^a*179^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=179) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 179) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 179 r → test 9 11 179 r j=true := by
    intro j jp js
    by_cases h180:r≤227
    · exact span180 pr (by omega) h180 jp js
    exact span228 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=179) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x179

end

section

/-! Original equality on the bounded prime family (11, 181, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x181
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span182 {r j : ℕ} (pr : r.Prime) (a : 182≤r) (b : r≤227) (jp : 0<j) (js : j≤limit 9 11 181 r) : test 9 11 181 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x181

end

section

/-! Original equality on the bounded prime family (11, 181, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x181
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 181<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*181^b*r^c)≠(σ 1 (512*11^a*181^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=181) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 181) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 181 r → test 9 11 181 r j=true := by
    intro j jp js
    exact span182 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=181) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x181

end

section

/-! Original equality on the bounded prime family (11, 191, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x191
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span192 {r j : ℕ} (pr : r.Prime) (a : 192≤r) (b : r≤213) (jp : 0<j) (js : j≤limit 9 11 191 r) : test 9 11 191 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x191

end

section

/-! Original equality on the bounded prime family (11, 191, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x191
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 191<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*191^b*r^c)≠(σ 1 (512*11^a*191^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=191) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 191) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 191 r → test 9 11 191 r j=true := by
    intro j jp js
    exact span192 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=191) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x191

end

section

/-! Original equality on the bounded prime family (11, 193, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x193
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span194 {r j : ℕ} (pr : r.Prime) (a : 194≤r) (b : r≤211) (jp : 0<j) (js : j≤limit 9 11 193 r) : test 9 11 193 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x193

end

section

/-! Original equality on the bounded prime family (11, 193, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x193
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 193<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*193^b*r^c)≠(σ 1 (512*11^a*193^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=193) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 193) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 193 r → test 9 11 193 r j=true := by
    intro j jp js
    exact span194 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=193) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x193

end

section

/-! Original equality on the bounded prime family (11, 197, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x197
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem span198 {r j : ℕ} (pr : r.Prime) (a : 198≤r) (b : r≤206) (jp : 0<j) (js : j≤limit 9 11 197 r) : test 9 11 197 r j=true := by
  apply within pr a b jp js <;> decide +kernel
end OMA.NineNative245212.FiveTwelveFamily11x197

end

section

/-! Original equality on the bounded prime family (11, 197, r). -/
namespace OMA.NineNative245212.FiveTwelveFamily11x197
open OMA.NineNative245212.RankThreePointSlots245212
open OMA.NineNative245212.RankThreePointHeight245212 (limit)
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem original {r a b c : ℕ} (pr : r.Prime) (large : 197<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    OeisA245212.a (512*11^a*197^b*r^c)≠(σ 1 (512*11^a*197^b*r^c):ℤ) := by
  intro eqn
  have ec:=cap (p:=11) (q:=197) (by decide) (by decide) pr (by decide) (by decide) large ap eqn
  have num:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 197) pr ec
  have yes : ∀j,0<j → j≤limit 9 11 197 r → test 9 11 197 r j=true := by
    intro j jp js
    exact span198 pr (by omega) (by omega) jp js
  exact OMA.NineNative245212.RankThreePointSlots245212.original (k:=9) (p:=11) (q:=197) (by decide) (by omega) (by decide) (by decide) pr (by decide) (by decide) large ap bp cp yes eqn
end OMA.NineNative245212.FiveTwelveFamily11x197

end

section

namespace OMA.NineNative245212.RankThreeNineEleven245212
open OMA.NineNative245212.RankThreeNineElevenSupport245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
theorem middle {q r a b c : ℕ} (qp : q.Prime) (rp : r.Prime) (pq : 11<q) (qr : q<r)
    (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (eqn : OeisA245212.a (512*11^a*q^b*r^c)=(σ 1 (512*11^a*q^b*r^c):ℤ)) :
    q=97 ∨ q=101 := by
  have ec:=cap (by decide : Nat.Prime 11) qp rp le_rfl pq qr ap eqn
  have mem:=cover (by decide : Nat.Prime 11) qp rp le_rfl pq qr ec
  let pick (x : ℕ×ℕ) : Option ℕ := if x.1=11 then some x.2 else none
  have val : q∈pairs.filterMap pick:=List.mem_filterMap.mpr ⟨(11,q),mem,by simp [pick]⟩
  rw [show pairs.filterMap pick=[13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199] by decide +kernel] at val
  simp only [List.mem_cons,List.not_mem_nil,or_false] at val
  rcases val with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (OMA.NineNative245212.FiveTwelveMoving11P13.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P17.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P19.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P23.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P29.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P31.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P37.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P41.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P43.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P47.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P53.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P59.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P61.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P67.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P71.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P73.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P79.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P83.exclude rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveMoving11P89.exclude rp qr ap bp cp eqn).elim
  · left; rfl
  · right; rfl
  · exact (OMA.NineNative245212.FiveTwelveFamily11x103.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x107.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x109.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x113.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x127.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x131.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x137.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x139.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x149.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x151.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x157.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x163.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x167.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x173.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x179.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x181.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x191.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x193.original rp qr ap bp cp eqn).elim
  · exact (OMA.NineNative245212.FiveTwelveFamily11x197.original rp qr ap bp cp eqn).elim
  · have bound:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime 199) rp ec
    have small : r≤204 := by omega
    interval_cases r <;> norm_num at rp
end OMA.NineNative245212.RankThreeNineEleven245212

end

#print axioms OMA.NineNative245212.RankThreeNineEleven245212.middle

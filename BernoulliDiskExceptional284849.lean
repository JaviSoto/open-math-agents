import BernoulliDiskShape284849
import BernoulliDiskRows284849

/-! Exact upper-half counts and the complete unit-circle classification. -/
noncomputable section
namespace OMA.BernoulliDiskExceptional284849

open OMA.BernoulliDiskShape284849 OMA.BernoulliDiskFinite284849
open OMA.BernoulliDiskRows284849 OMA.BernoulliDiskTable284849 OMA.BernoulliDisk284849

private def data : ℕ → ℚ × ℚ × Finset Point
  | 0 => (1,1/64,row0)
  | 1 => (1,1/64,row1)
  | 2 => (1,1/64,row2)
  | 3 => (2,1/256,row3)
  | 4 => (2,1/1024,row4)
  | 5 => (2,1/16384,row5)
  | 6 => (2,1/16384,row6)
  | 7 => (2,1/65536,row7)
  | 8 => (2,1/262144,row8)
  | 9 => (2,1/262144,row9)
  | 10 => (3,1/16777216,row10)
  | 11 => (3,1/67108864,row11)
  | 12 => (3,1/67108864,row12)
  | 13 => (3,1/268435456,row13)
  | 14 => (3,1/268435456,row14)
  | 15 => (3,1/268435456,row15)
  | 16 => (4,1/17179869184,row16)
  | 17 => (4,1/68719476736,row17)
  | 18 => (4,1/68719476736,row18)
  | 19 => (4,1/68719476736,row19)
  | 20 => (4,1/274877906944,row20)
  | 21 => (4,1/274877906944,row21)
  | 22 => (5,1/17592186044416,row22)
  | 23 => (5,1/17592186044416,row23)
  | 24 => (5,1/70368744177664,row24)
  | 25 => (5,1/70368744177664,row25)
  | 26 => (5,1/70368744177664,row26)
  | 27 => (5,1/281474976710656,row27)
  | 28 => (6,1/18014398509481984,row28)
  | _ => (1,1/2,∅)

/-- Number of conjugate pairs strictly inside the unit disk. -/
def pairs (n : ℕ) : ℕ :=
  if n=12 then 2 else if 6≤n ∧ n≤17 ∧ n≠16 then 1 else 0

private def valid (n : ℕ) : Prop :=
  let (M,r,cs) := data n
  0<r ∧ r<1 ∧ n≤cs.card ∧ checked M r (terms n) cs ∧
  (∀ c∈cs, c.2=0 ∨ r < |c.2|) ∧ ((1,0)∈cs → Odd n ∧ 1<n) ∧
  (cs.filter (upperCenter r)).card=pairs n
deriving instance Decidable for valid

set_option maxRecDepth 16384 in
private theorem rowValid0 : valid 0 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid1 : valid 1 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid2 : valid 2 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid3 : valid 3 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid4 : valid 4 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid5 : valid 5 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid6 : valid 6 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid7 : valid 7 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid8 : valid 8 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid9 : valid 9 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid10 : valid 10 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid11 : valid 11 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid12 : valid 12 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid13 : valid 13 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid14 : valid 14 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid15 : valid 15 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid16 : valid 16 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid17 : valid 17 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid18 : valid 18 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid19 : valid 19 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid20 : valid 20 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid21 : valid 21 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid22 : valid 22 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid23 : valid 23 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid24 : valid 24 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid25 : valid 25 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid26 : valid 26 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid27 : valid 27 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem rowValid28 : valid 28 := by decide +kernel

private theorem certificates (n : ℕ) (hn : n≤28) : valid n := by
  interval_cases n
  · exact rowValid0
  · exact rowValid1
  · exact rowValid2
  · exact rowValid3
  · exact rowValid4
  · exact rowValid5
  · exact rowValid6
  · exact rowValid7
  · exact rowValid8
  · exact rowValid9
  · exact rowValid10
  · exact rowValid11
  · exact rowValid12
  · exact rowValid13
  · exact rowValid14
  · exact rowValid15
  · exact rowValid16
  · exact rowValid17
  · exact rowValid18
  · exact rowValid19
  · exact rowValid20
  · exact rowValid21
  · exact rowValid22
  · exact rowValid23
  · exact rowValid24
  · exact rowValid25
  · exact rowValid26
  · exact rowValid27
  · exact rowValid28

private theorem all_shape (n : ℕ) :
    upperCount n=pairs n ∧ ∀ z∈(poly n).roots, ‖z‖=1 → z=1 ∧ Odd n ∧ 1<n := by
  by_cases large : 29≤n
  · simpa [pairs,show n≠12 by omega,show ¬n≤17 by omega] using large_shape large
  have h := certificates n (by omega)
  unfold valid at h
  obtain ⟨M,r,cs⟩ := data n
  obtain ⟨rp,rs,sz,pass,axis,one,value⟩ := h
  exact finite_shape (by omega) rp rs sz pass axis one value

theorem inside_pairs (n : ℕ) : upperCount n=pairs n := (all_shape n).1

theorem simple_disk (n : ℕ) : ((poly n).roots.filter (fun z => ‖z‖<1)).Nodup := by
  by_cases large : 29≤n
  · exact large_simple large
  have h := certificates n (by omega)
  unfold valid at h
  obtain ⟨M,r,cs⟩ := data n
  exact (finite_simple (by omega : n≤28) h.1 h.2.2.1 h.2.2.2.1).filter _

theorem nonreal_iff (n : ℕ) :
    (∃ z∈(poly n).roots, ‖z‖<1 ∧ z.im≠0) ↔ 6≤n ∧ n≤17 ∧ n≠16 := by
  classical
  have positive : 0<upperCount n ↔ 6≤n ∧ n≤17 ∧ n≠16 := by
    rw [inside_pairs]
    unfold pairs
    split_ifs <;> omega
  have witness : 0<upperCount n ↔ ∃ z∈(poly n).roots, ‖z‖<1 ∧ 0<z.im := by
    simp only [upperCount,Multiset.card_pos_iff_exists_mem,Multiset.mem_filter]
  rw [←positive,witness]
  constructor
  · rintro ⟨z,hz,inside,notReal⟩
    rcases lt_or_gt_of_ne notReal with below|above
    · let c := starRingEnd ℂ
      have hit := (Polynomial.mem_roots (Polynomial.ne_zero_of_mem_roots hz)).1 hz
      have conjugate := Polynomial.eval_map_apply (p:=poly n) (c : ℂ →+* ℂ) z
      have fixed : (poly n).map (c : ℂ →+* ℂ)=poly n := by
        rw [poly,Polynomial.map_map]
        rw [show c.comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ from Subsingleton.elim _ _]
      rw [fixed,show (poly n).eval z=0 from hit,map_zero] at conjugate
      refine ⟨c z,(Polynomial.mem_roots (Polynomial.ne_zero_of_mem_roots hz)).2 conjugate,?_,?_⟩
      · simpa [c] using inside
      · simpa [c] using below
    · exact ⟨z,hz,inside,above⟩
  · rintro ⟨z,hz,inside,above⟩
    exact ⟨z,hz,inside,above.ne'⟩

theorem unit_circle (n : ℕ) (z : ℂ) :
    z∈(poly n).roots ∧ ‖z‖=1 ↔ z=1 ∧ Odd n ∧ 1<n := by
  constructor
  · rintro ⟨root,boundary⟩
    exact (all_shape n).2 z root boundary
  · rintro ⟨rfl,odd,gt⟩
    exact ⟨one_root odd gt,norm_one⟩

end OMA.BernoulliDiskExceptional284849

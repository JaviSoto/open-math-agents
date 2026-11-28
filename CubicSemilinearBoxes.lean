import Mathlib

/-! Independent coordinate splicing over finitely many eventually periodic tags. -/
namespace OMA.SemilinearBoxes
open Finset

def Hits (r : ℕ × ℕ) (n : ℕ) : Prop := ∃ k, n = r.1 + r.2 * k

def BoxUnion {ι : Type*} (S : (ι → ℕ) → Prop) : Prop :=
  ∃ B : Finset (ι → ℕ × ℕ), ∀ a, S a ↔ ∃ b ∈ B, ∀ i, Hits (b i) (a i)

private theorem axis {C : Type*} (tag : ℕ → C) (c : C) (allow : ℕ → Prop)
    (down : ∀ {i j}, i ≤ j → allow j → allow i) {t d : ℕ} (hd : 0 < d)
    (period : ∀ n ≥ t, tag (n+d) = tag n) :
    ∃ B : Finset (ℕ × ℕ), ∀ n, allow n ∧ tag n = c ↔ ∃ r ∈ B, Hits r n := by
  classical
  by_cases all : ∀ n, allow n
  · let ray (n : ℕ) : ℕ × ℕ := (n, if n < t then 0 else d)
    refine ⟨((range (t+d)).filter (fun x => tag x = c)).image ray, ?_⟩
    have repeatTag (n : ℕ) (hn : t ≤ n) (k : ℕ) : tag (n+d*k) = tag n := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, period _ (by omega), ih]
    intro n
    simp only [mem_image, mem_filter, mem_range, exists_exists_and_eq_and]
    constructor
    · rintro ⟨_, hc⟩
      by_cases h : n < t
      · exact ⟨n, ⟨by omega, hc⟩, 0, by simp [ray]⟩
      · let z := t+(n-t)%d
        have small := Nat.mod_lt (n-t) hd
        have div := Nat.mod_add_div (n-t) d
        have hz : n = z + d*((n-t)/d) := by dsimp [z]; omega
        have zt : t ≤ z := by simp [z]
        refine ⟨z, ⟨by dsimp [z]; omega, ?_⟩, (n-t)/d, ?_⟩
        · exact (repeatTag z zt _).symm.trans (hz ▸ hc)
        · simpa [ray, Nat.not_lt.mpr zt] using hz
    · rintro ⟨i, ⟨_, hi⟩, k, hk⟩
      refine ⟨all n, ?_⟩
      by_cases h : i < t
      · have he : n=i := by simpa [ray,h] using hk
        exact he ▸ hi
      · have he : n = i+d*k := by simpa [ray, h] using hk
        exact he ▸ (repeatTag i (by omega) k).trans hi
  · obtain ⟨k, hk⟩ := not_forall.mp all
    refine ⟨((range k).filter (fun i => allow i ∧ tag i=c)).image (fun i => (i,0)), ?_⟩
    intro n
    simp only [mem_image, mem_filter, mem_range, exists_exists_and_eq_and]
    constructor
    · intro h
      exact ⟨n, ⟨by by_contra! le; exact hk (down le h.1), h⟩, 0, by simp⟩
    · rintro ⟨i, ⟨_, hi⟩, j, hj⟩
      simp at hj
      exact hj ▸ hi

/-- Each coordinate may be witnessed by a different solution of the same tag vector. -/
theorem of_splicing {ι C : Type*} [Fintype ι] [Fintype C]
    (tag : ι → ℕ → C) (period : ∀ i, ∃ t d : ℕ, 0 < d ∧ ∀ n ≥ t, tag i (n+d)=tag i n)
    (S : (ι → ℕ) → Prop)
    (splice : ∀ a, (∀ i, ∃ b, S b ∧ (∀ j, tag j (b j) = tag j (a j)) ∧ a i ≤ b i) → S a) :
    BoxUnion S := by
  classical
  let allow (c : ι → C) (i : ι) (z : ℕ) := ∃ b, S b ∧ (∀ j, tag j (b j)=c j) ∧ z ≤ b i
  have h (c : ι → C) (i : ι) : ∃ B : Finset (ℕ × ℕ),
      ∀ n, allow c i n ∧ tag i n = c i ↔ ∃ r ∈ B, Hits r n := by
    obtain ⟨t,d,hd,hp⟩ := period i
    apply axis (tag i) (c i) (allow c i) ?_ hd hp
    rintro x y xy ⟨b,hb,hc,hy⟩
    exact ⟨b,hb,hc,xy.trans hy⟩
  choose B hB using h
  refine ⟨univ.biUnion (fun c => Fintype.piFinset (B c)), ?_⟩
  intro a
  constructor
  · intro ha
    let c (i : ι) := tag i (a i)
    have each (i : ι) := (hB c i (a i)).mp ⟨⟨a,ha,fun _ => rfl,le_rfl⟩,rfl⟩
    choose b hb he using each
    exact ⟨b, mem_biUnion.mpr ⟨c,mem_univ _,Fintype.mem_piFinset.mpr hb⟩, he⟩
  · rintro ⟨b, hb, he⟩
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp hb
    have each (i : ι) := (hB c i (a i)).mpr ⟨b i,Fintype.mem_piFinset.mp hc i,he i⟩
    apply splice
    intro i
    obtain ⟨w,hw,hc,le⟩ := (each i).1
    exact ⟨w,hw,fun j => (hc j).trans (each j).2.symm,le⟩

/-- Powers in a finite monoid are eventually periodic, also for nonunits. -/
theorem periodic_pow {C : Type*} [Monoid C] [Finite C] (x : C) :
    ∃ t d : ℕ, 0 < d ∧ ∀ n ≥ t, x^(n+d) = x^n := by
  obtain ⟨a,b,hne,hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun j : ℕ => x^j)
  have go {u v : ℕ} (h : u < v) (e : x^u=x^v) :
      ∃ t d : ℕ, 0 < d ∧ ∀ n ≥ t, x^(n+d) = x^n := by
    refine ⟨u,v-u,by omega,?_⟩
    intro n hn
    rw [show n+(v-u)=v+(n-u) by omega,pow_add,← e,← pow_add,show u+(n-u)=n by omega]
  rcases lt_or_gt_of_ne hne with h|h
  · exact go h hab
  · exact go h hab.symm

/-- An infinite finite union of boxes contains a full ray parallel to a coordinate axis. -/
theorem infinite_ray {ι : Type*} [DecidableEq ι] {S : (ι → ℕ) → Prop}
    (boxes : BoxUnion S) (infinite : Set.Infinite {a | S a}) :
    ∃ a : ι → ℕ, ∃ i : ι, ∃ d : ℕ, 0 < d ∧
      ∀ k : ℕ, S (fun j => if j=i then a j+d*k else a j) := by
  classical
  obtain ⟨B, law⟩ := boxes
  have good : ∃ b ∈ B, ∃ i, 0 < (b i).2 := by
    by_contra! hz
    apply infinite
    apply (B.finite_toSet.image (fun b : ι → ℕ × ℕ => fun j => (b j).1)).subset
    rintro a ha
    obtain ⟨b,hb,within⟩ := (law a).mp ha
    refine ⟨b,hb,funext fun j => ?_⟩
    obtain ⟨k,eq⟩ := within j
    have zero := hz b hb j
    simpa [Nat.eq_zero_of_le_zero zero] using eq.symm
  obtain ⟨b,hb,i,dpos⟩ := good
  refine ⟨fun j => (b j).1,i,(b i).2,dpos,fun k => (law _).mpr ⟨b,hb,?_⟩⟩
  intro j
  by_cases h : j=i
  · subst j; exact ⟨k,by simp⟩
  · exact ⟨0,by simp [h]⟩

end OMA.SemilinearBoxes

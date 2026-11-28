import Erdos1052Case19423Bound
import KernelModPower1052

/-! With no repeated prime below 6.5 million, the least extra simple prime
is one of eight explicitly checked integers. -/
namespace OMA.Erdos1052Case19423Seeds
open Nat Finset OMA.Erdos1052Case19423Bound
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private def leaves : Finset ℕ := {223,3967,8191,19423}

def seeds : Finset ℕ := {126943,131071,155383,262111,524287,1048447,1769281,2031103}

def small_simple : Finset ℕ :=
  {126943,131071,155383,262111,524221,524287,1048447,1048573,1769281,2031103,2096893,4194271}

private def compositeWitness : List (ℕ×ℕ) := [
  (57087,3),(63471,3),(65527,7),(65535,3),(77691,3),(114175,5),(131055,3),
  (228351,3),(253887,3),(262143,3),(310767,3),(456703,13),(507775,5),(524223,3),
  (621535,5),(884640,2),(913407,3),(1015551,3),(1048575,3),(1243071,3),(1826592,2),
  (1826815,5),(2096895,3),(2097151,7),(2486143,11),(3538563,3),(3653185,5),
  (3653631,3),(4062207,3),(4193791,7),(4194303,3),(4331328,2),(4972287,3)]

private def upperWitness : List (ℕ×ℕ) := [
  (253885,5),(262141,11),(310765,5),(507771,3),(524283,3),(621531,3),(1015543,211),
  (1048441,17),(1048443,3),(1048567,13),(1243063,89),(2031087,3),(2096883,3),
  (2096887,13),(2097135,3),(2097145,5),(2097147,3),(2486127,3),(3538561,13),
  (4062175,5),(4062205,5),(4193767,41),(4193775,3),(4193785,5),(4193787,3),
  (4194291,3),(4194295,5),(4972255,5)]

private theorem check_upper : ∀ c∈small_simple, ∀ e∈range 23, 0<e →
    let p:=2^e*c-1
    p<6500000 → p∈small_simple ∨ ∃ v∈upperWitness,v.1=p ∧ 1<v.2 ∧ v.2<p ∧ v.2∣p := by
  set_option maxRecDepth 20000 in
  decide +kernel

private theorem check_seeds : ∀ A∈leaves.powerset, ∀ e∈range 23,
    let p:=2^e*(∏r∈A,r)-1
    41348≤p → p<6500000 →
      p∈seeds ∨ ∃ v∈compositeWitness,v.1=p ∧ 1<v.2 ∧ v.2<p ∧ v.2∣p := by
  set_option maxRecDepth 20000 in
  decide +kernel

private theorem edges : ∀ c∈forced, c∈leaves ∨ ∃ x∈forced,c∣x+1 := by
  -- The witness is chosen from the ten known primes.
  intro c hc
  simp only [forced,mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr ⟨5,by decide,by decide⟩
  · exact Or.inr ⟨19,by decide,by decide⟩
  · exact Or.inr ⟨223,by decide,by decide⟩
  · exact Or.inr ⟨607,by decide,by decide⟩
  · exact Or.inr ⟨3967,by decide,by decide⟩
  · exact Or.inl (by decide)
  · exact Or.inr ⟨19423,by decide,by decide⟩
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)

theorem minimal {m K K' p : ℕ} {N P : Finset ℕ} (prime : ∀ q∈P,q.Prime ∧ q≠2)
    (small_free : ∀ z∈N,6500000≤z) (kp : ∀ c:ℕ,c.Prime → c∣K → c∈N)
    (eqn : (2 ^ m + 1) * K' * (∏ q ∈ P, (q + 1)) = 2 ^ (m + 1) * K * (∏ q ∈ P, q))
    (fixed : forced⊆P) (mem : p∈P) (pf : p∉forced)
    (least : ∀ q∈P,q∉forced → p≤q) (lo:41348≤p) (hi:p<6500000) : p∈seeds := by
  obtain ⟨present,_,unique,_,_,nosquares,_,_⟩ := facts (m:=m) (K':=K') prime kp eqn
  let h:=ordCompl[2] (p+1)
  let e:=(p+1).factorization 2
  have nz : p+1≠0 := by omega
  have hp : 0<h := Nat.ordCompl_pos 2 nz
  have hd : h∣p+1 := Nat.ordCompl_dvd _ _
  have no2 : ¬2∣h := Nat.not_dvd_ordCompl Nat.prime_two nz
  have support : h.primeFactors⊆leaves := by
    intro c hc
    have pr:=Nat.prime_of_mem_primeFactors hc
    have cdh:=Nat.dvd_of_mem_primeFactors hc
    have odd : c≠2 := fun c2=>no2 (c2 ▸ cdh)
    have cd:=cdh.trans hd
    have halved:=two_mul_le pr odd (prime p mem).1 (prime p mem).2 cd
    have outN : c∉N := fun hN=>by have := small_free c hN;omega
    have cP := present c pr odd outN p mem cd
    have cf : c∈forced := by by_contra outF; have hge:=least c cP outF;have := pr.two_le;omega
    rcases edges c cf with leaf|⟨x,xf,hx⟩
    · exact leaf
    · exact (pf ((unique c pr odd outN p mem x (fixed xf) cd hx).symm ▸ xf)).elim
  have squarefree_exp (c : ℕ) (hc : c ∈ h.primeFactors) : h.factorization c = 1 := by
    have pr:=Nat.prime_of_mem_primeFactors hc
    have d:=Nat.dvd_of_mem_primeFactors hc
    have odd : c≠2 := fun eq=>no2 (eq ▸ d)
    have out : c∉N := fun hN=>by
      have l:=small_free c hN
      have strict:=two_mul_le pr odd (prime p mem).1 (prime p mem).2 (d.trans hd)
      omega
    have p1:=pr.factorization_pos_of_dvd hp.ne' d
    by_contra hne
    have d2: c^2∣h := (pr.pow_dvd_iff_le_factorization hp.ne').mpr (by omega)
    exact nosquares c pr odd out p mem (by simpa [pow_two] using d2.trans hd)
  have rep : (∏ r ∈ h.primeFactors, r) = h := by
    calc
      _ = ∏ r ∈ h.primeFactors, r ^ h.factorization r :=
        prod_congr rfl (fun c hc=>by rw [squarefree_exp c hc,pow_one])
      _ = h := (Nat.prod_primeFactors_pow_factorization hp.ne').symm
  have base := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  change 2^e*h=p+1 at base
  have elev : e<23 := by
    by_contra! too
    have big:=Nat.pow_le_pow_right (by decide : 0<2) too
    have up := Nat.le_mul_of_pos_right (2^e) hp
    norm_num at big
    omega
  have same : 2^e*(∏r∈h.primeFactors,r)-1=p := by rw [rep,base];omega
  have done := check_seeds h.primeFactors (mem_powerset.mpr support) e (mem_range.mpr elev)
  rw [same] at done
  rcases done lo hi with h | ⟨v,_,_,lb,ub,dvd⟩
  · exact h
  · have impossible := (Nat.dvd_prime (prime p mem).1).mp dvd
    omega

#print axioms minimal

theorem every_small {m K K' : ℕ} {N P : Finset ℕ} (prime : ∀ q∈P,q.Prime ∧ q≠2)
    (small_free : ∀ z∈N,6500000≤z) (kp : ∀ c:ℕ,c.Prime → c∣K → c∈N)
    (eqn : (2 ^ m + 1) * K' * (∏ q ∈ P, (q + 1)) = 2 ^ (m + 1) * K * (∏ q ∈ P, q))
    (fixed : forced⊆P) (gap : ∀ q∈P,q∉forced → 41348≤q) :
    ∀ p∈P,p∉forced → p<6500000 → p∈small_simple := by
  obtain ⟨present,_,unique,_,_,nosquares,_,_⟩ := facts (m:=m) (K':=K') prime kp eqn
  have small_forced : ∀ c∈forced, c<6500000 := by decide +kernel
  have size : ∀ c∈small_simple,126943≤c := by decide +kernel
  have leaves_bound : ∀ c∈leaves,223≤c := by decide +kernel
  have seeds_sub : seeds⊆small_simple := by decide +kernel
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro mem out hi
    let h:=ordCompl[2] (p+1)
    let e:=(p+1).factorization 2
    have nz : p+1≠0 := by omega
    have hp : 0<h := Nat.ordCompl_pos 2 nz
    have hd : h∣p+1 := Nat.ordCompl_dvd _ _
    have no2 : ¬2∣h := Nat.not_dvd_ordCompl Nat.prime_two nz
    have split_factor (c : ℕ) (hc:c∈h.primeFactors) : c∈leaves ∨ c∈small_simple := by
      have pr := prime_of_mem_primeFactors hc
      have d := dvd_of_mem_primeFactors hc
      have odd : c≠2 := fun e=>no2 (e ▸ d)
      have dv := d.trans hd
      have bound := two_mul_le pr odd (prime p mem).1 (prime p mem).2 dv
      have smaller : c<p := by have := pr.two_le;omega
      have rn : c∉N := fun hN=>(small_free c hN).not_gt (smaller.trans hi)
      have cP := present c pr odd rn p mem dv
      by_cases cf : c∈forced
      · rcases edges c cf with leaf|⟨x,xf,xd⟩
        · exact Or.inl leaf
        · exact (out ((unique c pr odd rn p mem x (fixed xf) dv xd).symm ▸ xf)).elim
      · exact Or.inr (ih c smaller cP cf (smaller.trans hi))
    have exp_one (c:ℕ) (hc:c∈h.primeFactors) : h.factorization c=1 := by
      have pr := prime_of_mem_primeFactors hc
      have d := dvd_of_mem_primeFactors hc
      have odd : c≠2 := fun e=>no2 (e ▸ d)
      have bound := two_mul_le pr odd (prime p mem).1 (prime p mem).2 (d.trans hd)
      have rn : c∉N := fun hN=>by have := small_free c hN;omega
      have pos := pr.factorization_pos_of_dvd hp.ne' d
      by_contra no
      have dv : c^2∣h := (pr.pow_dvd_iff_le_factorization hp.ne').mpr (by omega)
      exact nosquares c pr odd rn p mem (by simpa [pow_two] using dv.trans hd)
    have rep : (∏ r∈h.primeFactors,r)=h := by
      calc
        _ = ∏ r∈h.primeFactors,r^h.factorization r := prod_congr rfl fun c hc=>by rw [exp_one c hc,pow_one]
        _ = h := (Nat.prod_primeFactors_pow_factorization hp.ne').symm
    have base := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
    change 2^e*h=p+1 at base
    have elev : e<23 := by
      by_contra! too
      have big := Nat.pow_le_pow_right (by decide : 0<2) too
      have up := Nat.le_mul_of_pos_right (2^e) hp
      norm_num at big;omega
    have same : 2^e*(∏r∈h.primeFactors,r)-1=p := by rw [rep,base];omega
    have excludes (c d:ℕ) (one:1<d) (less:d<c) (pr:c.Prime) (dv:d∣c) : False := by
      have := (Nat.dvd_prime pr).mp dv;omega
    by_cases down : h.primeFactors⊆leaves
    · have test := check_seeds h.primeFactors (mem_powerset.mpr down) e (mem_range.mpr elev)
      rw [same] at test
      rcases test (gap p mem out) hi with good | ⟨v,_,_,one,less,dv⟩
      · exact seeds_sub good
      · exact (excludes p _ one less (prime p mem).1 dv).elim
    · obtain ⟨c,hc,rare⟩:=Finset.not_subset.mp down
      have cs := (split_factor c hc).resolve_left rare
      have unique_factor : h.primeFactors={c} := by
        apply subset_antisymm _ (singleton_subset_iff.mpr hc)
        intro d dh
        rw [mem_singleton]
        by_contra ne
        have dl : 223≤d := (split_factor d dh).elim (leaves_bound d) (fun h=> (by decide : 223≤126943).trans (size d h))
        have cd : c*d∣h := Nat.Coprime.mul_dvd_of_dvd_of_dvd
          ((Nat.coprime_primes (prime_of_mem_primeFactors hc) (prime_of_mem_primeFactors dh)).mpr (Ne.symm ne))
          (dvd_of_mem_primeFactors hc) (dvd_of_mem_primeFactors dh)
        have ge := Nat.mul_le_mul (size c cs) dl
        have sm := Nat.le_of_dvd (by positivity : 0<p+1) (cd.trans hd)
        norm_num at ge;omega
      rw [unique_factor,prod_singleton] at same
      have ep : 0<e := by
        have od := (prime p mem).1.odd_of_ne_two (prime p mem).2
        have pn : 2∣p+1 := by have := Nat.odd_iff.mp od;omega
        exact Nat.prime_two.factorization_pos_of_dvd nz pn
      have test := check_upper c cs e (mem_range.mpr elev) ep
      rw [same] at test
      rcases test hi with good|⟨v,_,_,one,less,dv⟩
      · exact good
      · exact (excludes p _ one less (prime p mem).1 dv).elim

#print axioms every_small

private def oddPeriods : List (ℕ×ℕ) := [(126943,63471),(131071,65535),(155383,77691),
  (262111,131055),(524221,131055),(524287,262143),(1048447,524223),(1048573,262143),
  (1769281,27645),(2031103,1015551),(2096893,524223),(4194271,2097135)]

private theorem period_check : ∀ q∈small_simple, 2<q ∧ ∃ v∈oddPeriods,
    v.1=q ∧ Odd v.2 ∧ OMA.KernelModPower1052.residue q 2 (16*v.2)=1 := by
  decide +kernel

theorem cannot_be_seed {q m:ℕ} (bounded:q∈small_simple) (a16:16∣m) : ¬q∣2^m+1 := by
  obtain ⟨hq,v,_,same,od,check⟩:=period_check q bounded
  obtain ⟨t,mt⟩:=a16
  have small : (2:ZMod q)^(16*v.2)=1 := by
    rw [OMA.KernelModPower1052.correct] at check
    have z:=congrArg (fun v:ℕ=>(v:ZMod q)) check
    rw [ZMod.natCast_mod] at z
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using z
  intro bad
  have value : (2:ZMod q)^m = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr bad
    push_cast at z
    linear_combination z
  have eq : ((2:ZMod q)^m)^v.2=1 := by
    rw [mt,←pow_mul,show 16*t*v.2=16*v.2*t by ring,pow_mul,small,one_pow]
  rw [value,od.neg_pow,one_pow] at eq
  have two : (2:ZMod q)=0 := by linear_combination -eq
  have d : q∣2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact two)
  exact hq.not_ge (Nat.le_of_dvd (by decide : 0<2) d)

#print axioms cannot_be_seed
end OMA.Erdos1052Case19423Seeds

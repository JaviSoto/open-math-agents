import CountResidue245212

/-! Soundness of a list of modular exponent obstructions and its improved
upper bound on the smaller moving prime. -/
namespace OMA.CountResidueBound245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.FixedLeastPair245212 OMA.CountResidue245212
open scoped ArithmeticFunction.sigma
open private OMA.Large245212.moments from LargeExact245212

abbrev Row:=ℕ×ℕ×ℕ
def proved (a:ℕ) (r:Row) : Prop := if z:r.2.2=0 then False else
  letI : NeZero r.2.2:=⟨z⟩
  harmless r.2.2 ∧ veto r.2.2 a r.1 r.2.1
instance (a:ℕ) (r:Row) : Decidable (proved a r):=by unfold proved;split <;> infer_instance

def covers (rows:List Row) (lo hi:ℕ) : Prop :=
  ∀ b∈Ico 1 hi, ∀ c∈Ico 1 hi, b≤c → lo≤(b+1)*(c+1) → (b+1)*(c+1)<hi →
    (rows.any fun r=>decide (r.1=b ∧ r.2.1=c))=true
instance (rows:List Row) (lo hi:ℕ) : Decidable (covers rows lo hi):=by unfold covers;infer_instance

private theorem swap {m a b c:ℕ} [NeZero m] (v:veto m a b c):veto m a c b:=by
  intro x y hx hy h
  apply v y x hy hx
  unfold permitted at h ⊢
  simpa only [mul_right_comm] using h

private theorem apply_rows {a b c p q lo hi:ℕ} {rows:List Row}
    (tested:∀r∈rows,proved a r) (cover:covers rows lo hi)
    (pp:p.Prime) (qp:q.Prime) (gt:7<p) (pq:p<q) (bp:0<b) (cp:0<c) (base:lo≤(b+1)*(c+1))
    (hit:OeisA245212.a (2^6*7^a*p^b*q^c)=(σ 1 (2^6*7^a*p^b*q^c):ℤ)) : hi≤(b+1)*(c+1) := by
  by_contra! small
  have bl:b<hi:=by have :=Nat.le_mul_of_pos_right (b+1) (by omega : 0<c+1);omega
  have cl:c<hi:=by have :=Nat.le_mul_of_pos_left (c+1) (by omega : 0<b+1);omega
  have pair {i j:ℕ} (t:(rows.any fun r=>decide (r.1=i ∧ r.2.1=j))=true) :
      ∃m:ℕ, ∃nz:NeZero m, harmless m ∧ @veto m a i j nz := by
    obtain ⟨⟨u,v,m⟩,h,eq⟩:=List.any_eq_true.mp t
    obtain ⟨rfl,rfl⟩:=of_decide_eq_true eq
    have cert:=tested _ h
    unfold proved at cert
    split at cert
    · contradiction
    · rename_i nz;exact ⟨m,⟨nz⟩,cert⟩
  rcases le_total b c with bc|cb
  · obtain ⟨m,nz,ok,v⟩:=pair (cover b (mem_Ico.mpr ⟨bp,bl⟩) c (mem_Ico.mpr ⟨cp,cl⟩) bc base small)
    exact sound ok v pp qp gt pq hit
  · rw [mul_comm (b+1) (c+1)] at base small
    obtain ⟨m,nz,ok,v⟩:=pair (cover c (mem_Ico.mpr ⟨cp,cl⟩) b (mem_Ico.mpr ⟨bp,bl⟩) cb base small)
    exact sound ok (swap v) pp qp gt pq hit

private theorem rational_cap {p D S H n L:ℕ} (np:0<n) (ln:L≤n) (pos:S<D*L)
    (cap:p*(D*n-S)≤2*H*n) : p≤2*H*L/(D*L-S) := by
  have ns:S≤D*n:=pos.le.trans (Nat.mul_le_mul_left _ ln)
  have key:=Nat.sub_add_cancel ns
  have sub:=Nat.sub_add_cancel pos.le
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt pos)).mpr
  apply Nat.le_of_mul_le_mul_right (c:=n) _ np
  nlinarith only [Nat.mul_le_mul_right L cap,Nat.mul_le_mul_left (p*S) ln,
    congrArg (fun z:ℕ=>p*z*L) key,congrArg (fun z:ℕ=>p*z*n) sub]

theorem improved {a b c p q lo hi:ℕ} {rows:List Row}
    (tested:∀r∈rows,proved a r) (cover:covers rows lo hi)
    (start:lo=max 4 (sg 7 6 a/(2*ta 7 6 a-wt 7 6 a)+1))
    (positive:sg 7 6 a < (2*ta 7 6 a-wt 7 6 a)*hi)
    (pp:p.Prime) (qp:q.Prime) (gt:7<p) (pq:p<q) (bp:0<b) (cp:0<c)
    (hit:OeisA245212.a (2^6*7^a*p^b*q^c)=(σ 1 (2^6*7^a*p^b*q^c):ℤ)) :
    hi≤(b+1)*(c+1) ∧ p≤4*ta 7 6 a*hi/((2*ta 7 6 a-wt 7 6 a)*hi-sg 7 6 a) := by
  let h:=2^6*7^a
  have pos:0<h:=by dsimp [h];positivity
  have inner:=((coprime_primes prime_two (by decide : Nat.Prime 7)).mpr (by decide)).pow_left 6 |>.pow_right a
  have cop (r:ℕ) (rp:r.Prime) (gr:7<r) : h.Coprime r :=
    (((coprime_primes prime_two rp).mpr (by omega)).pow_left 6).mul_left
      (((coprime_primes (by decide : Nat.Prime 7) rp).mpr (by omega)).pow_left a)
  have w:W h=wt 7 6 a:=by dsimp [h,wt];rw [w_mult.map_mul_of_coprime inner,(OMA.Large245212.moments prime_two 6).2,(OMA.Large245212.moments (by decide : Nat.Prime 7) a).2]
  have s:σ 1 h=sg 7 6 a:=by dsimp [h,sg];rw [isMultiplicative_sigma.map_mul_of_coprime inner,(OMA.Large245212.moments prime_two 6).1,(OMA.Large245212.moments (by decide : Nat.Prime 7) a).1]
  have t:h*σ 0 h=ta 7 6 a:=by dsimp [h,ta,OMA.Large245212.tax];rw [isMultiplicative_sigma.map_mul_of_coprime inner,sigma_zero_apply_prime_pow prime_two,sigma_zero_apply_prime_pow (by decide : Nat.Prime 7)];ring
  have z:=OMA.RankThreeFourSmallHarmonic245212.count_cap pos pp qp (cop p pp gt) (cop q qp (gt.trans pq)) pq bp cp hit
  dsimp only at z
  rw [w,s,t] at z
  have n4:=Nat.mul_le_mul (show 2≤b+1 by omega) (show 2≤c+1 by omega)
  have gap:0<2*ta 7 6 a-wt 7 6 a:=by by_contra! no;rw [Nat.eq_zero_of_le_zero no,zero_mul] at positive;omega
  have base:lo≤(b+1)*(c+1):=by rw [start];exact max_le n4 ((Nat.div_lt_iff_lt_mul gap).mpr (by simpa only [Nat.mul_comm (2*ta 7 6 a-wt 7 6 a)] using z.1))
  have lb:=apply_rows tested cover pp qp gt pq bp cp base hit
  exact ⟨lb,by simpa only [←Nat.mul_assoc,show 2*2=4 by decide] using rational_cap (by positivity) lb positive z.2⟩

#print axioms improved
end OMA.CountResidueBound245212

import DyadicThirteenPole245212
import DyadicOddTwoLengths245212

/-! Terminal exponent bounds on the order-twelve branch with least prime 13. -/
namespace OMA.DyadicThirteenHeight245212
open Nat ArithmeticFunction OMA.Smooth245212 OMA.DyadicOddPole245212
open OMA.DyadicThirteenPole245212 (mass lead)
open scoped ArithmeticFunction.sigma
open private OMA.PairHeight245212.combine from PairHeight245212
set_option exponentiation.threshold 32800

private theorem no_mass_factor {a s : ℕ} (sp : s.Prime) (big : 13<s) (late : a+1<s) :
    ¬s∣mass a := by
  have value : mass a=2^17*3^2*(a+1) := by
    change 8192*(a+1)*144=2^17*3^2*(a+1)
    ring
  intro dvd
  rcases sp.dvd_mul.mp (value ▸ dvd) with constant | len
  · rcases sp.dvd_mul.mp constant with ht | hh
    · have bound := Nat.le_of_dvd (by decide : 0<2) (sp.dvd_of_dvd_pow ht)
      omega
    · have bound := Nat.le_of_dvd (by decide : 0<3) (sp.dvd_of_dvd_pow hh)
      omega
  · exact late.not_ge (Nat.le_of_dvd (Nat.succ_pos _) len)

private theorem separated {a q r : ℕ} (qr : q.Prime) (rr : r.Prime) (big : 13<q) (ord : q<r)
    (late : a+1<q) : (lead a:ℤ)*q≠mass a ∧
      (lead a:ℤ)*q*r≠(mass a:ℤ)*(q+r-1) := by
  refine ⟨?_,?_⟩
  · intro eq
    exact no_mass_factor qr big late ((show lead a*q=mass a by exact_mod_cast eq) ▸ dvd_mul_left q _)
  · intro eq
    have sum : (q:ℤ)+r-1=((r+(q-1):ℕ):ℤ) := by push_cast [Nat.cast_sub qr.pos]; ring
    rw [sum] at eq
    have value : lead a*q*r=mass a*(r+(q-1)) := by exact_mod_cast eq
    have dvd : r∣mass a*(r+(q-1)) := value ▸ dvd_mul_left r _
    have tail := ((Nat.dvd_add_right (dvd_refl r)).mp
      ((rr.dvd_mul.mp dvd).resolve_left (no_mass_factor rr (big.trans ord) (late.trans ord))))
    have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt qr.one_lt) tail
    omega

private theorem prefix_power {h s e A B E : ℕ} (hb : h≤2^A) (sb : s≤2^B) (eb : e≤E) :
    h*s^e≤(2:ℕ)^(A+B*E) := calc
  _ ≤ 2^A*(2^B:ℕ)^E := Nat.mul_le_mul hb
    ((Nat.pow_le_pow_left sb _).trans (Nat.pow_le_pow_right (by positivity) eb))
  _ = _ := by rw [←pow_mul,←pow_add]

private theorem finish_power {h s t e f L : ℕ} (hp : 0<h) (sp : s.Prime) (tp : t.Prime)
    (odd : 2<t) (ne : s≠t) (fp : 0<f) (tc : h.Coprime t) (small : h*s^e≤2^L)
    (eqn : OeisA245212.a (h*s^e*t^f)=(σ 1 (h*s^e*t^f):ℤ)) : h*s^e*t^f≤(2:ℕ)^(2+7*L) := calc
  _ ≤ 4*((2:ℕ)^L)^7 := OMA.PairHeight245212.combine (Nat.mul_pos hp (pow_pos sp.pos _)) small
    (OMA.PairHeight245212.last_square (Nat.mul_pos hp (pow_pos sp.pos _)) tp odd.ne'
      (tc.mul_left (((coprime_primes sp tp).mpr ne).pow_left e)) fp eqn)
  _ = _ := by rw [←pow_mul,show (4:ℕ)=2^2 by decide,←pow_add,Nat.mul_comm L 7]

private theorem lengths_from_power {h q r b d L : ℕ} (hp : 0<h) (qr : q.Prime) (rr : r.Prime)
    (volume : h*q^b*r^d≤2^L) : b≤L ∧ d≤L := by
  have qpower : q^b≤h*q^b*r^d :=
    (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_mul_of_pos_right _ (pow_pos rr.pos _))
  have rpower : r^d≤h*q^b*r^d := Nat.le_mul_of_pos_left _ (Nat.mul_pos hp (pow_pos qr.pos _))
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
      ((Nat.pow_le_pow_left qr.two_le _).trans (qpower.trans volume)),
    (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
      ((Nat.pow_le_pow_left rr.two_le _).trans (rpower.trans volume))⟩

/-- Both terminal exponent lengths are bounded independently of the last
prime. The calculation keeps the rational pole coefficients small. -/
theorem lengths {a q r b d : ℕ} (long : 64≤a) (qr : q.Prime) (rr : r.Prime)
    (pq : 13<q) (ord : q<r) (bp : 0<b) (dp : 0<d)
    (hit : OeisA245212.a (base 12 13 a*q^b*r^d)=(σ 1 (base 12 13 a*q^b*r^d):ℤ)) :
    b≤2^166 ∧ d≤2^166 := by
  let h := base 12 13 a
  let M := mass a
  let V := lead a
  let g := G 12 13 a
  let H0 := H 12 13 a
  obtain ⟨az,qlo,qhi,qc,rc,below⟩ := OMA.DyadicThirteenPole245212.window long qr rr pq ord bp dp hit
  obtain ⟨_,Mc,Vp,Vc,left,right⟩ := OMA.DyadicThirteenPole245212.precision long below
  have hp : 0<h := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have gp : 0<g := Nat.sub_pos_of_lt below
  have Mpos : 0<M := by change 0<8192*(a+1)*144; positivity
  have upper : H0≤(M+1)*g := by
    have small : V*H0-M*g < g := (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (by decide : 0<16) (pow_pos (Nat.succ_pos M) 2))).trans_lt right
    nlinarith only [small,Nat.sub_add_cancel left,Nat.le_mul_of_pos_left H0 Vp]
  have nonzero := separated qr rr pq ord (by omega : a+1<q)
  have gap := OMA.DyadicRationalEuler245212.perturb (G:=(g:ℤ)) (H:=(H0:ℤ))
    (by exact_mod_cast gp) (by exact_mod_cast Mpos) (by exact_mod_cast Vp)
    (by exact_mod_cast qr.one_lt) (by exact_mod_cast ord.le) nonzero.1 nonzero.2
    (by exact_mod_cast left) (by exact_mod_cast right)
  have one : (g:ℚ)≤2*V*|(q:ℚ)*g-H0| := by exact_mod_cast gap.1
  have two : (g:ℚ)*(q+r-1)≤16*(V*(M+1):ℕ)^2*|(H0:ℚ)*(q+r-1)-(g:ℚ)*q*r| := by
    have weaker : (g:ℚ)*(q+r-1)≤16*(V:ℚ)*((M:ℚ)+1)^2*|(H0:ℚ)*(q+r-1)-(g:ℚ)*q*r| :=
      by exact_mod_cast gap.2
    apply weaker.trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    push_cast
    have v2 : (V:ℚ) ≤ V^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2≠0) V
    nlinarith only [mul_le_mul_of_nonneg_right v2 (sq_nonneg ((M:ℚ)+1))]
  obtain ⟨minimum,alternative⟩ := OMA.DyadicOddTwoLengths245212.transfer hp qr rr qc rc ord hit
    gp upper (Nat.succ_pos M) Vp one two
  have limit : V*(M+1)≤2^50 := calc
    _ ≤ 100000*((10:ℕ)^10+1) := Nat.mul_le_mul Vc (Nat.succ_le_succ Mc)
    _ ≤ _ := by decide
  have min_cap : min b d≤2^156 := calc
    _ ≤ min b d+1 := Nat.le_succ _
    _ ≤ _ := minimum
    _ ≤ 64*(2^50:ℕ)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left limit 3)
    _ = _ := by decide
  have choice : b≤2^156 ∨ r≤2^104 := by
    rcases alternative with short | small
    · left
      have first : b+1≤8*(V*(M+1))*q := by simpa only [Nat.mul_assoc] using short
      have cap : 8*(2:ℕ)^50*2^52≤2^156 := by decide
      exact (Nat.le_succ b).trans (first.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 8 limit) qhi).trans cap))
    · right
      have second : r≤4*(V*(M+1))*q := by simpa only [Nat.mul_assoc] using small
      have cap : 4*(2:ℕ)^50*2^52≤2^104 := by decide
      exact second.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 4 limit) qhi).trans cap)
  have hb : h≤2^32780 := calc
    _ ≤ 2^12*(16:ℕ)^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 13≤16) a)
    _ = 2^(12+4*a) := by rw [show (16:ℕ)=2^4 by decide,←pow_mul,←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  let L := 32780+104*(2:ℕ)^156
  have core {s e : ℕ} (sb : s≤2^104) (eb : e≤2^156) : h*s^e ≤ (2:ℕ)^L :=
    prefix_power hb sb eb
  have volume : h*q^b*r^d≤(2:ℕ)^(2+7*L) := by
    by_cases short : b≤2^156
    · exact finish_power hp qr rr (by omega) ord.ne dp rc (core (qhi.trans (by decide)) short) hit
    · have re := choice.resolve_left short
      have ds : d≤2^156 := by
        rw [Nat.min_eq_right (by omega)] at min_cap
        exact min_cap
      simpa only [mul_right_comm h] using finish_power hp rr qr (by omega) ord.ne' bp qc (core re ds)
        (by simpa only [mul_right_comm h] using hit)
  obtain ⟨ub,ud⟩ := lengths_from_power hp qr rr volume
  have cap : 2+7*L≤2^166 := by decide
  exact ⟨ub.trans cap,ud.trans cap⟩

#print axioms lengths
end OMA.DyadicThirteenHeight245212

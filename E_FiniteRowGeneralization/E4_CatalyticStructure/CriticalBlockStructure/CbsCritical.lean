import CbsClosure
import CbsPeriod
import CbsRate
import CbsFloor

namespace CriticalBlockStructure
open QuantumCommon CatalystCenterPetz
open scoped ENNReal

variable {F : ℕ → ℕ → Prop} {p q g : ℕ} {f : ℕ → ℕ}

/-- The fraction is reduced, has the actual operational value and
the full period law holds for the maximal feasible row sizes. -/
def PeriodData (F : ℕ → ℕ → Prop) : Prop :=
  ∃ (p q : ℕ) (f : ℕ → ℕ) (g : ℕ), 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧
    asymptoticRateOf F = ENNReal.ofReal ((p:ℝ) / q) ∧ PeriodLaw F p q f g

theorem attained_iff_fg (hs : BlockStable F) (hr : 0 < asymptoticRateOf F)
    (ht : asymptoticRateOf F ≠ ⊤) :
    Attained F ↔ (blockMonoid F hs).FG :=
  (attained_iff_generated hs hr ht).trans (generated_iff_fg hs)

theorem attained_iff_period (hs : BlockStable F) (hr : 0 < asymptoticRateOf F) :
    Attained F ↔ PeriodData F := by
  constructor
  · intro ha
    obtain ⟨a,b,h⟩ := (attained_iff_peak hs hr).mp ha
    let d := b.gcd a
    have hd : 0 < d := Nat.gcd_pos_of_pos_left a h.2.1
    let p := b/d
    let q := a/d
    have hp : 0 < p := Nat.div_gcd_pos_of_pos_left a h.2.1
    have hq : 0 < q := Nat.div_gcd_pos_of_pos_right b h.1
    have hc : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hd
    have e₁ : p*d = b := Nat.div_mul_cancel (Nat.gcd_dvd_left b a)
    have e₂ : q*d = a := Nat.div_mul_cancel (Nat.gcd_dvd_right b a)
    have hpk : Peak F (q*d) (p*d) := by rwa [e₁,e₂]
    obtain ⟨f,g,law⟩ := period_law hs hpk hc
    refine ⟨p,q,f,g,hp,hq,hc,?_,law⟩
    rw [peak_rate hs hpk, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by positivity)]
  · rintro ⟨p,q,f,g,_,hq,_,he,law⟩
    obtain ⟨N,hN⟩ := law.indices
    let k := g*(N+1)
    have hk : N < k := Nat.le_mul_of_pos_left (N+1) law.pos
    have hpos : 0 < k := by omega
    refine ⟨q*k,p*k,Nat.mul_pos hq hpos,(hN k hk.le).mpr (dvd_mul_right _ _),?_⟩
    rw [he, Nat.cast_mul p k, Nat.cast_mul q k, mul_div_mul_right _ _ (by positivity)]

theorem consecutive_iff_one (hs : BlockStable F) (law : PeriodLaw F p q f g) :
    (∃ k : ℕ, 0 < k ∧ F (k*q) (k*p) ∧ F ((k+1)*q) ((k+1)*p)) ↔ g = 1 := by
  constructor
  · rintro ⟨k,_,hx,hy⟩
    rw [Nat.mul_comm k q, Nat.mul_comm k p] at hx
    rw [Nat.mul_comm (k+1) q, Nat.mul_comm (k+1) p] at hy
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (law.gcd.1 k hx)).mpr
      (law.gcd.1 (k+1) hy))
  · rintro rfl
    obtain ⟨N,hN⟩ := law.indices
    apply (proportional_blocks_iff_consecutive hs p q).mp
    refine ⟨N,fun k hk => ?_⟩
    rw [Nat.mul_comm k q, Nat.mul_comm k p]
    exact (hN k hk).mpr (one_dvd _)

theorem floor_iff_gcd_gap (hs : BlockStable F) (hp : 0 < p) (hq : 0 < q)
    (hc : Nat.Coprime p q) (law : PeriodLaw F p q f g) :
    EventuallyFloor F ((p:ℝ) / q) ↔
      g = 1 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ F u v ∧ p*u = q*v+1 := by
  rw [floor_iff_tests hs hp hq hc, TwoTests, consecutive_iff_one hs law]

theorem equal_iff_gcd (hs : BlockStable F) (law : PeriodLaw F 1 1 f g) :
    EventuallyFloor F 1 ↔ g = 1 := by
  simpa only [Nat.mul_one, eventual_one_iff_consecutive hs] using
    (consecutive_iff_one hs law)

end CriticalBlockStructure

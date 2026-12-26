import QuantumCommon.BandTipRank
import QuantumCommon.PhaseZone

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open Real
variable {x y η L M γ κ α₀ w H z s c T g β σ B E F A K t u : ℝ} {n m R h : ℕ}

theorem band_interior (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (ha : 0 < η) (hb : 0 < β) (hk : β ≤ K) (hw : 0 ≤ w)
    (hm : B/(β*η) ≤ M)
    (ht : phaseTop x y η β σ B M L h E F w K t u c A) :
    w ≤ η*h := by
  obtain ⟨hh,hr,hd,hM,hK,_⟩ := ht
  let d := √(phaseDeficit x y ((t-E)/β/h) ((u-F)/σ/h))
  have h₁ : d ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (phase_deficit_one hx hy hu (by positivity) hr)
  have h₀ : 0 < d := Real.sqrt_pos.mpr hd
  have hh' : 0 ≤ (h:ℝ) := Nat.cast_nonneg _
  have hb' : B ≤ (h:ℝ)*d*(β*η) :=
    (div_le_iff₀ (mul_pos hb ha)).mp
      ((hm.trans hM).trans (mul_le_mul_of_nonneg_left
        (pow_le_of_le_one h₀.le h₁ (by decide : 3 ≠ 0)) hh'))
  apply (mul_le_mul_iff_left₀ (mul_pos hb h₀)).mp
  have hh₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hw) h₀.le
  change K*w*d ≤ B at hK
  linarith only [hh₁,hK,hb']

theorem band_interior_row (hb : 0 < β) (ha : 0 < η) (hh : 0 < h)
    (hw : w ≤ η*h) (ht : (t-E)/β/h ∈ Set.Icc (2*η) (1-2*η)) :
    E+β*w ≤ t ∧ t < E+β*h := by
  have hh' : 0 < (h:ℝ) := by positivity
  have hlo := (le_div_iff₀ hb).mp ((le_div_iff₀ hh').mp ht.1)
  have hhi := (div_lt_iff₀ hb).mp ((div_lt_iff₀ hh').mp
    (lt_of_le_of_lt ht.2 (by linarith : 1-2*η < 1)))
  constructor
  · have hp : w ≤ 2*η*h := hw.trans (by nlinarith)
    linarith only [hlo,mul_le_mul_of_nonneg_right hp hb.le]
  · linarith

end QuantumCommon

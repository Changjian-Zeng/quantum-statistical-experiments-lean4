import QuantumCommon.SpinAngle
import QuantumCommon.SpinGrowth
import QuantumCommon.SpinNormal
import QuantumCommon.SpinProduct

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {c s : ℝ} {h j m : ℕ}

theorem spin_positive (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hj : j ≤ h) (hm : m ≤ h)
    (hg : c * Real.sqrt m ≤ s * Real.sqrt ((h : ℝ) - m))
    (he : (j : ℝ) ≤ (s * Real.sqrt ((h : ℝ) - m) - c * Real.sqrt m)^2) :
    0 < spinEntry c s h m j := by
  apply spin_entry_pos hm hj
  by_cases hm' : m = 0
  · rw [hm', spin_coeff_zero]; positivity
  have hh : m < h := by
    refine lt_of_le_of_ne hm ?_
    rintro rfl
    rw [sub_self, Real.sqrt_zero, mul_zero] at hg
    have : 0 < m := Nat.pos_of_ne_zero hm'
    exact (not_lt.mpr hg) (by positivity)
  obtain ⟨r,hr,hw,hb⟩ := spin_edge hc hs (Nat.pos_of_ne_zero hm') hh hg he
  exact (spin_constant hc hs hu hj hm hr hw hb _ le_rfl).1

open Real in
theorem spin_angle_positive {θ φ ψ : ℝ} (hh : 0 < h)
    (ht0 : 0 < θ) (ht1 : θ < π/2)
    (hφ : 0 ≤ φ) (hψ : 0 ≤ ψ) (ht : φ + ψ ≤ θ)
    (hi : m ≤ h) (hk : j ≤ h)
    (hm : (m : ℝ)/h = sin φ ^ 2) (hj : (j : ℝ)/h = sin ψ ^ 2) :
    0 < spinEntry (cos θ) (sin θ) h m j := by
  obtain ⟨ha,hb⟩ := spin_angle hh hφ hψ ht ht1.le hm hj
  exact spin_positive (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ht1⟩)
    (sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])) (cos_sq_add_sin_sq θ) hk hi ha hb

def spinFactor (c s : ℝ) (h m j : ℕ) (r : ℕ → ℝ) : ℝ :=
  Real.sqrt ((h.choose j:ℝ) / (h.choose m:ℝ)) *
    ((h.choose m:ℝ) * (∏ i ∈ Finset.range m, r i) * (c^(h-j)*s^j))

theorem spin_factor_le (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hj : j ≤ h) (hm : m ≤ h) (r : ℕ → ℝ)
    (hr : ∀ i < m, 0 < r i) (hd : ∀ i, i+1 < m → r (i+1) ≤ r i)
    (he : ∀ i < m, spinBarrier c s h j i (r i)) :
    spinFactor c s h m j r ≤ spinEntry c s h m j := by
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hprod := spin_product (spinCoeff c s h j) r hm (fun i hi => (hr i hi).le)
    (fun i hi => (spin_growth hc hs hu hj hm r hr hd he i hi.le).2 hi)
  rwa [spin_coeff_zero] at hprod

end QuantumCommon

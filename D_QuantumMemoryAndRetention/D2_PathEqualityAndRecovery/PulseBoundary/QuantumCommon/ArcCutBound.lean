import QuantumCommon.ArcDeviation
import QuantumCommon.ArcGap

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q c s u v ℓ a b r z i j : ℝ}

def arcFactor (p r u : ℝ) : ℝ :=
  (4+(r*(1-r))⁻¹ + |spinSlope p-spinSlope r-2*spinSlope p*u^2|) /
    ((1/2-r)*spinSlope p)

theorem arc_factor_pos (hp : 0 < p) (hp' : p < 1/2) (hr : 0 < r) (hr' : r < 1/2)
    (u : ℝ) : 0 < arcFactor p r u := by
  have hp₀ := spin_slope_pos hp hp'
  have hr₀ := sub_pos.mpr hr'
  have hr₁ : 0 < 1-r := by linarith
  unfold arcFactor
  positivity

theorem arc_cut_bound {t d : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hr : 0 < r) (hr' : r < 1/2) (hz : 0 < z) (hz' : 1/2-r ≤ 1-2*z)
    (hd : 0 ≤ d) (ht : |t-arcEnergy p r u| ≤ 4*d) :
    |arcCut p z t-u^2| ≤ arcFactor p r u * (d+|z-r|) := by
  have hhalf : z < 1/2 := by linarith
  let A := spinSlope p-spinSlope r-2*spinSlope p*u^2
  let K := (r*(1-r))⁻¹
  have hk : 0 < K := inv_pos.mpr (mul_pos hr (by linarith))
  have he : (1-2*z)*spinSlope p*(arcCut p z t-u^2) =
      (t-arcEnergy p r u) - spinDiv z r - (z-r)*A := by
    unfold A
    have h := arc_energy_shift hp hp' hr hr' hz hhalf u 0
    have hh := arc_cut_eq (t:=t) hp hp' hhalf
    unfold arcEnergy at h ⊢
    linear_combination hh - h
  have h₁ : |z-r| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₂ : |spinDiv z r| ≤ K*|z-r| := by
    rw [abs_of_nonneg ((show 0 ≤ (z-r)^2/4 by positivity).trans
      (arc_div hz (by linarith) hr (by linarith)))]
    apply (arc_div_upper hz (by linarith) hr (by linarith)).trans
    apply mul_le_mul_of_nonneg_left _ hk.le
    simpa only [sq_abs] using (show |z-r|^2 ≤ |z-r| by
      rw [sq]; exact mul_le_of_le_one_right (abs_nonneg _) h₁)
  have h₃ : |(t-arcEnergy p r u)-spinDiv z r-(z-r)*A| ≤
      (4+K+|A|)*(d+|z-r|) := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith only [abs_sub (t-arcEnergy p r u) (spinDiv z r),ht,h₂,abs_nonneg (z-r),
      mul_nonneg hk.le hd,mul_nonneg (abs_nonneg A) hd]
  have h₄ := spin_slope_pos hp hp'
  rw [← he,abs_mul,abs_of_pos (mul_pos (show 0 < 1-2*z by linarith) h₄)] at h₃
  unfold arcFactor
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (sub_pos.mpr hr') h₄),mul_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz' h₄.le)
    (abs_nonneg _)).trans h₃

end QuantumCommon

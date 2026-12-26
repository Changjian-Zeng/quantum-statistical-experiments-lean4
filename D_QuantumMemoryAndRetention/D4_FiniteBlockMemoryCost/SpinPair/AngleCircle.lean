import CircleModes

noncomputable section
namespace AngleCircle
open Real Polynomial MeasureTheory
open Complex (I)
set_option maxHeartbeats 700000

def angular (c s : ℝ) (h j : ℕ) : ℝ[X] :=
  (C c + C s * X)^(h-j) * (C s - C c * X)^j

def normFactor (h i j : ℕ) : ℝ := Real.sqrt ((h.choose j : ℝ)/(h.choose i : ℝ))

def entry (c s : ℝ) (h i j : ℕ) := normFactor h i j * (angular c s h j).coeff i

def orbit (c s r : ℝ) (h i j : ℕ) (t : ℝ) : ℂ :=
  ((c:ℂ) + s * position r t)^(h-j) * ((s:ℂ) - c * position r t)^j * wave (-(i:ℤ)) t

theorem orbit_eq (c s r : ℝ) (h i j : ℕ) (t : ℝ) :
    mode (angular c s h j) r i t = orbit c s r h i j t := by
  simp [mode,angular,orbit,eval₂_mul,eval₂_pow]

theorem continuous_orbit (c s r : ℝ) (h i j : ℕ) : Continuous (orbit c s r h i j) := by
  unfold orbit position wave
  fun_prop

theorem normFactor_pos {h i j : ℕ} (hi : i ≤ h) (hj : j ≤ h) : 0 < normFactor h i j := by
  unfold normFactor
  exact Real.sqrt_pos.mpr (div_pos (by exact_mod_cast Nat.choose_pos hj)
    (by exact_mod_cast Nat.choose_pos hi))

theorem integral_full (c s r : ℝ) (h i j : ℕ) :
    (∫ t in -π..π, orbit c s r h i j t) = ((angular c s h j).coeff i : ℂ) * r^i * (2 * (π:ℂ)) := by
  simp_rw [← orbit_eq]
  exact filter_mode _ _ _

def arc (c s r : ℝ) (h i j : ℕ) (a : ℝ) :=
  (2*π)⁻¹ * ∫ t in -a..a, (orbit c s r h i j t).re

theorem extract (c s r : ℝ) (h i j : ℕ) :
    arc c s r h i j π = (angular c s h j).coeff i * r^i := by
  have e := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
    ((continuous_orbit c s r h i j).intervalIntegrable (-π) π)
  rw [integral_full,← Complex.ofReal_pow,← Complex.ofReal_mul,
    show (2:ℂ)*π = ((2*π:ℝ):ℂ) by push_cast; rfl, ← Complex.ofReal_mul] at e
  unfold arc
  rw [show (∫ t in -π..π,(orbit c s r h i j t).re) =
      (angular c s h j).coeff i * r^i * (2*π) from e]
  field_simp

theorem full_entry (c s : ℝ) {r : ℝ} (hr : 0 < r) (h i j : ℕ) :
    entry c s h i j = (normFactor h i j / r^i) * arc c s r h i j π := by
  rw [entry,extract]
  field_simp

end AngleCircle

import QuantumCommon.DriftPower

noncomputable section
namespace QuantumCommon
open Real

def driftLower (a μ : ℝ) : ℝ := μ/4*min (√a) (√(μ/2))

def driftUpper (A N : ℝ) : ℝ := N*max (√A) (√(N/2))

variable {X Y a A w μ N d : ℝ}

theorem drift_cubic_lower (hw : 0 < w) (ha : 0 ≤ a) (hμ : 0 ≤ μ)
    (hX : a/w^2 ≤ X) (hd : μ/2*d^2 ≤ Y-X) :
    driftLower a μ * (d^2/w + |d|^3) ≤ Y*√Y-X*√X := by
  have h₀ : 0 ≤ X := le_trans (by positivity) hX
  have h₁ : X ≤ Y := sub_nonneg.mp (le_trans (by positivity) hd)
  let K := min (√a) (√(μ/2))
  have hK : 0 ≤ K := by unfold K; positivity
  have hs : (K/w + K*|d|)/2 ≤ √Y := by
    refine le_trans ?_ (drift_root_pair h₀ h₁).1
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine le_trans ?_ (add_le_add (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hd))
    rw [drift_root_term ha hw hμ]
    exact add_le_add (div_le_div_of_nonneg_right (min_le_left _ _) hw.le)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  refine le_trans ?_ (drift_power h₀ h₁).1
  refine le_trans ?_ (mul_le_mul hd hs (by positivity) (sub_nonneg.mpr h₁))
  change μ/4*K*(d^2/w + |d|^3) ≤ _
  rw [pow_succ |d| 2,sq_abs]
  exact le_of_eq (by ring)

theorem drift_cubic_upper (hw : 0 < w) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (h₀ : 0 ≤ X) (h₁ : X ≤ Y) (hX : X ≤ A/w^2) (hd : Y-X ≤ N/2*d^2) :
    Y*√Y-X*√X ≤ driftUpper A N * (d^2/w + |d|^3) := by
  let K := max (√A) (√(N/2))
  have hs : √Y ≤ K/w + K*|d| := by
    refine (drift_root_pair h₀ h₁).2.trans ?_
    refine (add_le_add (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hd)).trans ?_
    rw [drift_root_term hA hw hN]
    exact add_le_add (div_le_div_of_nonneg_right (le_max_left _ _) hw.le)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  refine (drift_power h₀ h₁).2.trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
    hs (by positivity) (by positivity)).trans ?_
  change _ ≤ N*K*(d^2/w + |d|^3)
  rw [pow_succ |d| 2,sq_abs]
  exact le_of_eq (by ring)

end QuantumCommon

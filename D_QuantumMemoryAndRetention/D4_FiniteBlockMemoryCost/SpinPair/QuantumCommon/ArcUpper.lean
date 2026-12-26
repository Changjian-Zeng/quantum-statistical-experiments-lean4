import QuantumCommon.ArcCutBound

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q c s u v ℓ a b r z i j : ℝ}


def arcSpread (p r u v : ℝ) := 2*(arcFactor p r u / min u v)^2

theorem arc_cross_sq {d : ℝ} (hu : 0 < u) (hv : 0 < v) (ht : u^2+v^2=1)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i^2+j^2=1)
    (hd : 0 ≤ d) (hd' : d ≤ 1)
    (he : |i^2-u^2| ≤ arcFactor p r u * (d+|z-r|)) :
    (u*j-v*i)^2 ≤ arcSpread p r u v * (d+(z-r)^2) := by
  have h : |u*j-v*i| ≤ arcFactor p r u / min u v * (d+|z-r|) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (lt_min hu hv),mul_comm]
    exact (arc_cross_bound hu hv ht hi hj hij).trans he
  have h' : (d+|z-r|)^2 ≤ 2*(d+(z-r)^2) := by
    nlinarith [sq_abs (z-r),sq_nonneg (d-|z-r|)]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow] at h₁
  apply h₁.trans
  unfold arcSpread
  rw [mul_assoc, mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left h' (sq_nonneg _)

def arcUpper (p r u v a b : ℝ) : ℝ :=
  (a+b)*(4+(r*(1-r))⁻¹ + spinSlope r*arcSpread p r u v)/(1/2-r)

theorem arc_upper_pos (hr : 0 < r) (hr' : r < 1/2) (ha : 0 < a) (hb : 0 < b)
    (p u v : ℝ) : 0 < arcUpper p r u v a b := by
  have h₁ := spin_slope_pos hr hr'
  have h₂ : 0 < 1-r := by linarith
  have h₃ := sub_pos.mpr hr'
  unfold arcUpper arcSpread
  positivity

set_option maxHeartbeats 900000 in
theorem arc_gap_upper {t f d : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (h : arcTie p q c s u v ℓ a b r) (hz : 0 < z) (hz' : 1/2-r ≤ 1-2*z)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i^2+j^2=1) (ht : arcEnergy p z i=t)
    (hd : 0 ≤ d) (hd' : d ≤ 1)
    (h₁ : bandLevel p q s a b r ℓ-t ≤ 4*d) (h₂ : bandLevel p q s a b r ℓ-f ≤ 4*d)
    (hn : 0 ≤ arcGap c s i j (arcCut q z f))
    (he : |i^2-u^2| ≤ arcFactor p r u * (d+|z-r|)) :
    arcGap c s i j (arcCut q z f) ≤ arcUpper p r u v a b * (d+(z-r)^2) := by
  have htie := h
  obtain ⟨hu,_,hv,huv,_,_,ha,hb,hr,hr',_⟩ := htie
  have hh : z < 1/2 := by linarith
  have h₃ := arc_div_upper hz (by linarith) hr (by linarith)
  have h₄ := spin_slope_pos hr hr'
  have h₅ := arc_cross_sq hu hv huv hi hj hij hd hd' he
  have h₆ : (1-2*z)*spinSlope r*(u*j-v*i)^2 ≤
      spinSlope r*(arcSpread p r u v*(d+(z-r)^2)) := by
    apply mul_le_mul _ h₅ (sq_nonneg _) h₄.le
    exact mul_le_of_le_one_left h₄.le (by linarith)
  unfold arcUpper
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hr'),mul_comm]
  apply (mul_le_mul_of_nonneg_right hz' hn).trans
  rw [arc_gap_identity hp hp' hq hq' h hz hh hij ht]
  have hk : 0 ≤ (r*(1-r))⁻¹ := inv_nonneg.mpr (mul_nonneg hr.le (by linarith))
  linarith only [mul_le_mul_of_nonneg_left h₁ ha.le,mul_le_mul_of_nonneg_left h₂ hb.le,
    mul_le_mul_of_nonneg_left (add_le_add h₃ h₆) (add_pos ha hb).le,
    mul_nonneg (add_pos ha hb).le (mul_nonneg hk hd),
    mul_nonneg (add_pos ha hb).le (sq_nonneg (z-r))]

end QuantumCommon

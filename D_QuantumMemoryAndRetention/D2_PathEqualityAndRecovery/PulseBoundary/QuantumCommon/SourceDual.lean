import QuantumCommon.SourceQuadratic
import QuantumCommon.SourceGaussian
import QuantumCommon.TargetFloor

/-! Real spectral endpoints preserve the full Gaussian factor in the block label. -/
namespace QuantumCommon
open Real

variable {m : ℕ} {p q r a b e ℓ μ w γ t u H X i l : ℝ}

theorem source_dual_linear (j : Fin (m/2+1)) (hm : 0 < m)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hr : 0 < r) (hr' : r < 1/2) (ha : 0 < a) (hb : 0 < b)
    (hx : a*spinSlope p = ℓ) (hy : b*spinSlope q = 1)
    (hz : (a+b)*spinSlope r = ℓ+1-2*e)
    (hi : i ≤ targetReach p m j t) (hl : l ≤ targetReach q m j u) :
    ℓ*i+l-e*((m-2*j.val:ℕ):ℝ) ≤
      a*t+b*u-m*sourceLine p q r a b e+(a+b)*log (√(π/8)/√(r/4)) -
        (a+b)*(((j.val:ℝ)-m*r)^2/m) := by
  have ht := mul_le_mul_of_nonneg_left ((le_div_iff₀ (spin_slope_pos hp hp')).mp hi) ha.le
  have hu := mul_le_mul_of_nonneg_left ((le_div_iff₀ (spin_slope_pos hq hq')).mp hl) hb.le
  have h := source_tilt_quadratic hm (by omega : 2*j.val ≤ m)
    hp hp' hq hq' hr hr' ha hb hx hy hz
  linear_combination ht + hu + h - i*hx - l*hy

theorem source_dual (j : Fin (m/2+1)) (hm : 0 < m)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hr : 0 < r) (hr' : r < 1/2) (ha : 0 < a) (hb : 0 < b)
    (hx : a*spinSlope p = ℓ) (hy : b*spinSlope q = 1)
    (hz : (a+b)*spinSlope r = ℓ+1-2*e)
    (hμ : 0 < μ) (hw : 0 < w) (hγ : μ*(a+b)*w = γ) (hH : 0 ≤ H)
    (hi : i ≤ targetReach p m j t) (hl : l ≤ targetReach q m j u)
    (hX : X ≤ H*exp (μ*(ℓ*i+l-e*((m-2*j.val:ℕ):ℝ)))) :
    X ≤ H*exp (μ*(a*t+b*u-m*sourceLine p q r a b e+(a+b)*log (√(π/8)/√(r/4)))) *
      sourceGaussian γ √((m:ℝ)*w) (m*r) j := by
  have h := source_dual_linear j hm hp hp' hq hq' hr hr' ha hb hx hy hz hi hl
  rw [sourceGaussian, mul_assoc H, ← exp_add, div_pow, Real.sq_sqrt (by positivity), ← hγ]
  refine hX.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hH)
  refine (mul_le_mul_of_nonneg_left h hμ.le).trans_eq ?_
  field_simp
  ring

theorem source_dual_reach (j : Fin (m/2+1)) (hm : 0 < m)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hr : 0 < r) (hr' : r < 1/2) (ha : 0 < a) (hb : 0 < b)
    (hx : a*spinSlope p = ℓ) (hy : b*spinSlope q = 1)
    (hz : (a+b)*spinSlope r = ℓ+1-2*e)
    (hμ : 0 < μ) (hw : 0 < w) (hγ : μ*(a+b)*w = γ) (hH : 0 ≤ H)
    (hX : X ≤ H*exp (μ*(ℓ*targetReach p m j t + targetReach q m j u-e*((m-2*j.val:ℕ):ℝ)))) :
    X ≤ H*exp (μ*(a*t+b*u-m*sourceLine p q r a b e+(a+b)*log (√(π/8)/√(r/4)))) *
      sourceGaussian γ √((m:ℝ)*w) (m*r) j :=
  source_dual j hm hp hp' hq hq' hr hr' ha hb hx hy hz hμ hw hγ hH le_rfl le_rfl hX

end QuantumCommon

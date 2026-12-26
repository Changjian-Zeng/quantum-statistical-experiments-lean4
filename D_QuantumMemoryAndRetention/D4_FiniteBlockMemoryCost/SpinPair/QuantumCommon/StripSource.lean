import QuantumCommon.ArcComparison

noncomputable section
namespace QuantumCommon
open Real

def stripSourceCost (n : ℕ) (p q x y _w t f : ℝ) (k : Fin (n/2+1)) : ℝ :=
  let h := n-2*k.val
  (h:ℝ) * phaseRate x y ((t-spinEnergy p n k.val)/spinSlope p/h)
    ((f-spinEnergy q n k.val)/spinSlope q/h)

theorem strip_source_scale {h : ℕ} {n w B E J c s x y : ℝ}
    (hn : 0 < n) (hh : 0 < h) (hhn : (h:ℝ) ≤ n) (hw : 0 < w) (hB : 0 < B)
    (hd : 0 < phaseDeficit c s x y) (hb : w*√(phaseDeficit c s x y) ≤ B)
    (he : (h:ℝ)*phaseRate c s x y ≤ n*J+E) :
    (exp (-E)/√B) * (√(n/w^3))⁻¹ * exp (-n*J) ≤ w*phaseScale c s h x y := by
  have hm : √((h:ℝ)*√(phaseDeficit c s x y)) ≤ w*√(n/w^3)*√B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt hB.le]
    rw [show w^2*(n/w^3)=n/w by field_simp]
    calc
      _ ≤ n*√(phaseDeficit c s x y) := mul_le_mul_of_nonneg_right hhn (by positivity)
      _ = n/w*(w*√(phaseDeficit c s x y)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have hv : 0 < √(n/w^3) := by positivity
  have hx : exp (-E)*exp (-n*J) ≤ exp (-(h:ℝ)*phaseRate c s x y) := by
    rw [← exp_add,exp_le_exp]
    linarith only [he]
  rw [phaseScale,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ _ * (w*√(n/w^3)*√B) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = w*(exp (-E)*exp (-n*J)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hx hw.le

end QuantumCommon

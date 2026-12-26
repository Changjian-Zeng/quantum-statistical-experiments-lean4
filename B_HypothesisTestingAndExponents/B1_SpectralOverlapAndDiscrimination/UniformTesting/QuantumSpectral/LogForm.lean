import QuantumSpectral.Moment
import Mathlib.Data.EReal.Operations

/-! Converting a strict moment inequality into a logarithmic threshold. -/
noncomputable section
namespace QuantumSpectral

def valueAt (r t z : ℝ) : EReal :=
  if z ≤ 0 then ⊤ else (((-(1-t)*r - Real.log z)/t : ℝ) : EReal)

private theorem exp_condition {z : ℝ} (hz : 0 < z) (a : ℝ) :
    Real.exp a * z < 1 ↔ a + Real.log z < 0 := by
  rw [← Real.exp_lt_one_iff, Real.exp_add, Real.exp_log hz]

theorem valueAt_iff (d r t z : ℝ) (ht : 0 < t) :
    (d : EReal) < valueAt r t z ↔ Real.exp (t*d+(1-t)*r) * z < 1 := by
  by_cases hz : z ≤ 0
  · have low := (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (t*d+(1-t)*r)).le hz).trans_lt
      zero_lt_one
    simp [valueAt,hz,low]
  simp only [valueAt, hz, ↓reduceIte, EReal.coe_lt_coe_iff, lt_div_iff₀ ht,
    exp_condition (lt_of_not_ge hz)]
  constructor <;> intro h <;> linarith

theorem perturb (d r t z : ℝ) (h : Real.exp (t*d+(1-t)*r) * z < 1) :
    ∃ u > d, ∃ v > r, Real.exp (t*u+(1-t)*v) * z < 1 := by
  by_cases hz : z ≤ 0
  · refine ⟨d+1,by linarith,r+1,by linarith,?_⟩
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hz).trans_lt zero_lt_one
  rw [exp_condition (lt_of_not_ge hz)] at h
  obtain ⟨e,he,slack⟩ := exists_between (neg_pos.mpr h)
  refine ⟨d+e,by linarith,r+e,by linarith,?_⟩
  rw [exp_condition (lt_of_not_ge hz)]
  linarith only [slack]

end QuantumSpectral

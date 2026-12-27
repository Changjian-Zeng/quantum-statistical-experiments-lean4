import NobEffect
import NobExMinimum

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

theorem cross_identity {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (W V : CPTPMap I J) :
    ∑ a, ∑ b, (W.kraus a)ᴴ * (W.kraus a * (V.kraus b)ᴴ) * V.kraus b = 1 := by
  have hw : ∑ a, (W.kraus a)ᴴ * W.kraus a = 1 := W.trace_preserving
  have hv : ∑ b, (V.kraus b)ᴴ * V.kraus b = 1 := V.trace_preserving
  simp only [Matrix.mul_assoc,← Matrix.mul_sum,hv,Matrix.mul_one,hw]

theorem small_defect (m g h b d : ℕ) (hh : 0 < h) (hb : 0 < b) (hd : 0 < d)
    {θ η : ℝ} (ht : 0 ≤ θ) (he : 0 ≤ η)
    (hc : 2*(η+θ)*(h:ℝ)*b * slotCount m g d * (maskCount m g:ℝ)^2 *
      (d:ℝ)^(2*g) ≤ 1/2) : θ ≤ 1/2 := by
  have aux (a : ℝ) (ha : 0 ≤ a) (k : ℕ) (hk : 0 < k) : a ≤ a * k :=
    le_mul_of_one_le_right ha (by exact_mod_cast hk)
  have hs := bal_slot_pos m g d
  have hm := bal_mask_pos m g
  rw [← Nat.cast_pow,← Nat.cast_pow] at hc
  have hz : θ ≤ 2*(η+θ) := by linarith
  refine hz.trans ((aux _ (by positivity) _ hh).trans ((aux _ (by positivity) _ hb).trans ?_))
  refine (aux _ (by positivity) _ hs).trans ((aux _ (by positivity) _ (pow_pos hm 2)).trans ?_)
  exact (aux _ (by positivity) _ (pow_pos hd (2*g))).trans hc

end NonorthogonalBalancing

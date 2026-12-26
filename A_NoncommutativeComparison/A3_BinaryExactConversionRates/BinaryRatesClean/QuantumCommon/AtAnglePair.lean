import QuantumCommon.AtAngleSwap
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I J : Type} [Fintype I] [Fintype J]

theorem atAngle_sub_mul (e : J ≃ I) (X Y : Sq I) :
    X.submatrix e e * Y.submatrix e e = (X * Y).submatrix e e := by
  ext i j : 1
  simp only [Matrix.mul_apply,submatrix_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem atAngle_sub_trace (e : J ≃ I) (X : Sq I) :
    (X.submatrix e e).trace = X.trace := by
  simp only [Matrix.trace,diag_apply,submatrix_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem atAngle_pair {U A : Sq I} {r w : ℝ} (hu : U * Uᴴ * U = U)
    (hr : (Uᴴ*U).trace = (r:ℂ)) (hw : (Uᴴ*A).trace = ((r*w:ℝ):ℂ))
    {m : ℕ} (e : J ≃ (Fin m → I)) (B : Sq J)
    (he : tensorPowerMat A m = Matrix.reindex e e B) :
    ∃ V : Sq J, V * Vᴴ * V = V ∧ (Vᴴ*V).trace.re = r^m ∧
      (Vᴴ*B).trace = (((r*w)^m:ℝ):ℂ) := by
  have eb : B = (tensorPowerMat A m).submatrix e e := by
    rw [he]
    ext i j : 1
    simp
  let V := (tensorPowerMat U m).submatrix e e
  have hV : Vᴴ = (tensorPowerMat Uᴴ m).submatrix e e := by
    rw [← tensorPowerMat_conjTranspose]
    rfl
  refine ⟨V,?_,?_,?_⟩
  · rw [hV]
    unfold V
    rw [atAngle_sub_mul,atAngle_sub_mul,tensorPowerMat_mul,tensorPowerMat_mul,hu]
  · rw [hV]
    unfold V
    rw [atAngle_sub_mul,atAngle_sub_trace,tensorPowerMat_mul,tensorPowerMat_trace,hr,
      ← Complex.ofReal_pow,Complex.ofReal_re]
  · rw [hV,eb,atAngle_sub_mul,atAngle_sub_trace,tensorPowerMat_mul,tensorPowerMat_trace,hw,
      Complex.ofReal_pow]

end QuantumCommon

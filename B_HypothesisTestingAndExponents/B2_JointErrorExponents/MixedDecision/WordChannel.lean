import ZeroInterDuality.SymmetricCompression
import SpectralTruncation

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder

variable {I H K : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K]

theorem relabel_cptp {m n : ℕ} (P : ZeroInterDuality.CPTPMap m n)
    (e : H ≃ Fin m) (f : K ≃ Fin n) :
    ∃ T : CPTPMap H K, ∀ X : Mat (Fin m),
      T.apply (X.submatrix e e) = (P.apply X).submatrix f f := by
  let B := fun r => (P.K r).submatrix f e
  have tp : ∑ r, (B r)ᴴ * B r = 1 := by
    simp only [B,conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    ext a b
    rw [Matrix.sum_apply]
    simp only [Matrix.submatrix_apply,← Matrix.sum_apply,P.trace_preserving,Matrix.one_apply,
      e.injective.eq_iff]
  refine ⟨⟨⟨P.r,B⟩,tp⟩,fun X => ?_⟩
  change (∑ r, B r * X.submatrix e e * (B r)ᴴ) = _
  simp only [B,conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  ext a b
  simp only [ZeroInterDuality.CPTPMap.apply,Matrix.sum_apply,Matrix.submatrix_apply]

theorem word_channel (d n : ℕ) (hd : 0 < d) :
    ∃ (D : ℕ) (P : CPTPMap (Fin n → Fin d) (Fin D)) (R : CPTPMap (Fin D) (Fin n → Fin d)),
      0 < D ∧ D ≤ (n+1)^(d^2) ∧
      ∀ X : Mat (Fin d), R.apply (P.apply (tensorPowerMat X n)) = tensorPowerMat X n := by
  obtain ⟨C,hC⟩ := ZeroInterDuality.exists_symmetric_tensorPow_compression d n hd
  let e := (ZeroInterDuality.tupleEquivPow d n).symm
  let f := Equiv.refl (Fin C.D)
  obtain ⟨P,hP⟩ := relabel_cptp C.compress e f
  obtain ⟨R,hR⟩ := relabel_cptp C.recover f e
  refine ⟨C.D,P,R,C.hD_pos,hC,fun X => ?_⟩
  have he : tensorPowerMat X n = (ZeroInterDuality.matTensorPow X n).submatrix e e := by
    ext a b
    exact (ZeroInterDuality.matTensorPow_apply_tuple X n a b).symm
  rw [he,hP,hR,C.round_trip _ (ZeroInterDuality.matTensorPow_mem_symSubalg X n)]

end MultipleDecisions

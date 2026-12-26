import QuantumCommon.IndexEntireFrameChannel
import QuantumCommon.IndexEntireFrameSquare
import QuantumCommon.MeanDualPetz

/-! Polar factorization of a simultaneous congruence frame.
Reindexing the columns is allowed before choosing the positive factor. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1600000

variable {I : Type} [Fintype I] [DecidableEq I] {A B V : Sq I} {d : I → ℝ}

theorem index_gauge_permute (ea : A = V * Vᴴ) (eb : B = V * realDiag d * Vᴴ)
    (e : Equiv.Perm I) :
    ∃ W : Sq I, A = W * Wᴴ ∧ B = W * realDiag (d ∘ e) * Wᴴ := by
  let r := Equiv.refl I
  have hd : realDiag (d ∘ e) = (realDiag d).submatrix e e := by
    rw [realDiag, realDiag, submatrix_diagonal_equiv]
    rfl
  refine ⟨V.submatrix r e, ?_, ?_⟩
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, ← ea]
    rfl
  · rw [hd, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, ← eb]
    rfl

theorem index_gauge_factor (ha : A.PosDef) (ea : A = V * Vᴴ) :
    ∃ U S : Sq I, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ S.PosDef ∧ V = U * S ∧
      mpow A (-1/2) * V = U := by
  let P := mpow A (-1/2)
  let R := mpow A (1/2)
  let U := P * V
  have hu : U * Uᴴ = 1 := by
    change P * V * (P * V)ᴴ = 1
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc P V Vᴴ, ← ea,
      (mpow_posDef ha (-1/2)).1.eq]
    exact (mean_sqrt_products ha).2.2.2
  have hv : Uᴴ * U = 1 := mul_eq_one_comm.mp hu
  have he : R * U = V := by
    change R * (P * V) = V
    rw [← Matrix.mul_assoc, (mean_sqrt_products ha).2.1, Matrix.one_mul]
  have hs : (Uᴴ * R * U).PosDef := by
    have hi : IsUnit Uᴴ := ⟨⟨Uᴴ,U,hv,hu⟩,rfl⟩
    have h := hi.posDef_star_right_conjugate_iff.mpr (mpow_posDef ha (1/2))
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose] at h
  exact ⟨U,Uᴴ * R * U,hv,hu,hs,by
    rw [← Matrix.mul_assoc U (Uᴴ * R) U,← Matrix.mul_assoc U Uᴴ R,hu,Matrix.one_mul,he],rfl⟩

theorem index_gauge_mass {U S : Sq I} (hu : Uᴴ * U = 1) (e : V = U * S) :
    colMass V = colMass S := by
  funext i
  rw [colMass, colMass, e, conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc Sᴴ, hu, Matrix.mul_one]

theorem index_gauge_mean {U S : Sq I} (hu : Uᴴ * U = 1)
    (he : V = U * S) (hp : mpow A (-1/2) * V = U) (hs : S.PosDef)
    (eb : B = V * realDiag d * Vᴴ) :
    meanPair A B B = (realDiag d * S * realDiag d * S).trace.re := by
  have f : mpow A (-1/2) * B = U * (realDiag d * S) * Uᴴ := by
    rw [eb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, he, conjTranspose_mul, hs.1.eq]
    simp only [Matrix.mul_assoc]
  rw [meanPair, Matrix.mul_assoc _ _ B, f, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc _ U (realDiag d * S), Matrix.mul_assoc _ Uᴴ U, hu, Matrix.mul_one, trace_mul_cycle]
  simp only [← Matrix.mul_assoc,hu,Matrix.one_mul]

theorem index_gauge_channels {U S : Sq I} (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (he : V = U * S) (hs : S.PosDef) (ea : A = V * Vᴴ) (eb : B = V * realDiag d * Vᴴ) :
    Exact (binaryRows A B) (binaryRows (S * S) (S * realDiag d * S)) ∧
    Exact (binaryRows (S * S) (S * realDiag d * S)) (binaryRows A B) := by
  apply index_unitary_channels hu hv
  intro i
  fin_cases i
  · change A = U * (S * S) * Uᴴ
    rw [ea,he,conjTranspose_mul,hs.1.eq]
    simp only [Matrix.mul_assoc]
  · change B = U * (S * realDiag d * S) * Uᴴ
    rw [eb,he,conjTranspose_mul,hs.1.eq]
    simp only [Matrix.mul_assoc]

end QuantumCommon

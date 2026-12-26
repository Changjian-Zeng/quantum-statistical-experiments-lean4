import QuantumCommon.WinFaceTest

/-! Two nested frames of the same pair are related by an isometry onto
the entire anchor space. Neither frame is selected from the other. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000

variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]
    {X : Fin 2 → Sq I}

omit [Fintype I] in
private theorem winFaceSwap_cancel {M N : Matrix I D ℂ} {A : Sq D}
    (ha : A.PosDef) (h : M * A = N * A) : M = N := by
  have he := congrArg (fun Y : Matrix I D ℂ => Y * A⁻¹) h
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp ha.isUnit),
    Matrix.mul_one] using he

theorem winFaceSwap_outer (u w : WinFace X) : u.U * u.Uᴴ * w.U = w.U := by
  have he : w.U * w.weak = X 0 * w.U := by
    rw [WinFace.weak,← Matrix.mul_assoc,← Matrix.mul_assoc,w.fixed]
  apply winFaceSwap_cancel (A := w.weak) w.weakPos
  rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,u.fixed]

theorem winFaceSwap_fix (u : WinFace X) :
    u.column * u.columnᴴ * (X 1 * u.U) = X 1 * u.U := by
  have h := congrArg (fun Y => u.U * Y) u.anchor
  have he : u.U * (u.Uᴴ * X 1 * u.U) = X 1 * u.U := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,u.fixed]
  unfold WinFace.column
  rw [conjTranspose_mul]
  exact (by simpa only [Matrix.mul_assoc] using h.trans he)

theorem winFaceSwap_column (u w : WinFace X) :
    u.column * u.columnᴴ * w.column = w.column := by
  have he : w.column * w.core = X 1 * w.column := by
    have h := congrArg (fun Y => Y * w.J) (winFaceSwap_fix w)
    simpa only [WinFace.column,WinFace.core,conjTranspose_mul,Matrix.mul_assoc] using h
  have hw : w.column = u.U * (u.Uᴴ * w.column) := by
    rw [WinFace.column, ← Matrix.mul_assoc u.Uᴴ, ← Matrix.mul_assoc u.U,
      ← Matrix.mul_assoc u.U, winFaceSwap_outer]
  apply winFaceSwap_cancel (A := w.core) w.corePos
  rw [Matrix.mul_assoc,he]
  have hh := congrArg (fun Y => Y * (u.Uᴴ * w.column)) (winFaceSwap_fix u)
  simpa only [Matrix.mul_assoc, ← hw] using hh

theorem winFaceSwap_gram (u : WinFace X) : u.columnᴴ * u.column = 1 := by
  rw [WinFace.column,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc u.Uᴴ,
    u.hu,Matrix.one_mul,u.hj]

theorem winFaceSwap_basis (u w : WinFace X) :
    ∃ T : Matrix u.W w.W ℂ, Tᴴ * T = 1 ∧ T * Tᴴ = 1 ∧
      u.column * T = w.column ∧ Tᴴ * u.core * T = w.core := by
  let T := u.columnᴴ * w.column
  have he : u.column * T = w.column := by
    unfold T
    rw [← Matrix.mul_assoc,winFaceSwap_column]
  have hc (v : WinFace X) : v.core = v.columnᴴ * X 1 * v.column := by
    simp only [WinFace.core,WinFace.column,conjTranspose_mul,Matrix.mul_assoc]
  refine ⟨T,?_,?_,he,?_⟩
  · unfold T
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc u.column,winFaceSwap_column,winFaceSwap_gram]
  · unfold T
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc w.column,winFaceSwap_column,winFaceSwap_gram]
  · rw [hc u,hc w,← he,conjTranspose_mul u.column T]
    simp only [Matrix.mul_assoc]

end QuantumCommon

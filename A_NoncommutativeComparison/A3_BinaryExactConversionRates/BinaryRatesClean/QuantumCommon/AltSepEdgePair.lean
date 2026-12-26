import QuantumCommon.AltQuadPin
import QuantumCommon.AltSepEdge

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

set_option maxHeartbeats 650000

def altEdgeColumn : Matrix (Fin 2) Unit ℂ := Matrix.of fun _ _ => Real.sqrt (1/2)

def altEdgePair : Fin 2 → Sq (Fin 2) :=
  ![realDiag ![1/4, 1-(1/4 : ℝ)], altEdgeColumn * altEdgeColumnᴴ]

theorem altEdge_square : (Real.sqrt (1/2) : ℂ) * (Real.sqrt (1/2) : ℂ) = ((1/2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]

theorem altEdge_isometry : altEdgeColumnᴴ * altEdgeColumn = 1 := by
  ext i j : 1
  simp only [altEdgeColumn, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
    Matrix.of_apply, Complex.star_def, Complex.conj_ofReal, altEdge_square]
  simp
  norm_num

theorem altEdgePair_state (i : Fin 2) : IsQuantumState (altEdgePair i) := by
  fin_cases i
  · exact altPinPair_state (p := 1/4) (by norm_num) (by norm_num) 0
  · refine ⟨posSemidef_self_mul_conjTranspose altEdgeColumn, ?_⟩
    change (altEdgeColumn * altEdgeColumnᴴ).trace = 1
    rw [trace_mul_comm, altEdge_isometry]
    simp

def altEdgeSource : WinFace altEdgePair where
  H := Fin 2
  W := Unit
  U := 1
  J := altEdgeColumn
  hu := by simp
  hj := altEdge_isometry
  fixed := by simp
  anchor := by
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    change altEdgeColumn * altEdgeColumnᴴ * (altEdgeColumn * altEdgeColumnᴴ) =
      altEdgeColumn * altEdgeColumnᴴ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc altEdgeColumnᴴ, altEdge_isometry, Matrix.one_mul]
  weakPos := by
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact realDiag_pos (altPin_positive (p := 1/4) (by norm_num) (by norm_num))
  corePos := by
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    change (altEdgeColumnᴴ * (altEdgeColumn * altEdgeColumnᴴ) * altEdgeColumn).PosDef
    rw [← Matrix.mul_assoc, altEdge_isometry, Matrix.one_mul, altEdge_isometry]
    exact PosDef.one

def altEdgeTarget : WinFace (altPinPair (1/4)) := altPinFace (by norm_num) (by norm_num)

theorem altEdgeSource_core : altEdgeSource.core = (1 : Sq Unit) := by
  let U := (1 : Sq (Fin 2))
  change altEdgeColumnᴴ * (Uᴴ * (altEdgeColumn * altEdgeColumnᴴ) * U) *
    altEdgeColumn = (1 : Sq Unit)
  simp only [U, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [← Matrix.mul_assoc,
    altEdge_isometry, Matrix.one_mul, altEdge_isometry]

theorem altEdgeSource_power (r : ℝ) :
    altEdgeSource.columnᴴ * mpow (altEdgePair 0) r * altEdgeSource.column =
      (((1/4 : ℝ)^r + (3/4 : ℝ)^r) / 2) • (1 : Sq Unit) := by
  let V := (1 : Sq (Fin 2)) * altEdgeColumn
  change Vᴴ * mpow (realDiag ![1/4,1-(1/4:ℝ)]) r * V =
    (((1/4 : ℝ)^r + (3/4 : ℝ)^r) / 2) • (1 : Sq Unit)
  rw [mpow_diag (altPin_positive (p := 1/4) (by norm_num) (by norm_num))]
  ext i j : 1
  simp [V, altEdgeColumn, realDiag, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.real_smul]
  rw [show (1:ℝ) - 4⁻¹ = 3/4 by norm_num]
  have he := altEdge_square
  simp at he
  linear_combination ((((4:ℝ)⁻¹)^r : ℝ) + (((3/4:ℝ)^r : ℝ):ℂ)) * he

theorem altEdgeTarget_power (r : ℝ) :
    altEdgeTarget.columnᴴ * mpow (altPinPair (1/4) 0) r * altEdgeTarget.column =
      ((1/4 : ℝ)^r) • (1 : Sq Unit) :=
  altPinFace_power (p := 1/4) (by norm_num) (by norm_num) r

def altEdgeChannel : CPTPMap altEdgeSource.W altEdgeTarget.W := CPTPMap.id Unit

def altEdgeChoi := choiOnPairs altEdgeChannel.toLinearMap

theorem altEdge_anchor : altEdgeChannel.apply altEdgeSource.core = altEdgeTarget.core := by
  change (CPTPMap.id Unit).apply altEdgeSource.core = (altEdgeTarget.core : Sq Unit)
  rw [altEdgeSource_core, show (altEdgeTarget.core : Sq Unit) = 1 from
    altPinFace_core (p := 1/4) (by norm_num) (by norm_num)]
  change (CPTPMap.id Unit).apply (1 : Sq Unit) = (1 : Sq Unit)
  ext i j : 1
  simp

theorem altEdgeChoi_mem : altEdgeChoi ∈ altDomain altEdgeSource altEdgeTarget :=
  winSDP_iff.mpr ⟨altEdgeChannel,rfl,altEdge_anchor,by simp⟩

end QuantumCommon




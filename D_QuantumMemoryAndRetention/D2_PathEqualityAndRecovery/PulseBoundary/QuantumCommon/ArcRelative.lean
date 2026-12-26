import QuantumCommon.ArcFrame
import QuantumCommon.ArcUnique
import QuantumCommon.ArcEdge

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {U V W X Y : Matrix (Fin 2) (Fin 2) ℂ}

def arcLogGraph (X Y : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (p : ℝ),
    Uᴴ * U = 1 ∧ X = U * spinDiag p 1 * Uᴴ ∧ Y = U * arcLog p * Uᴴ

def arcQLog (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := by
  classical
  exact if h : ∃ Y, arcLogGraph X Y then h.choose else 0

theorem arc_qlog {p : ℝ} (hU : Uᴴ * U = 1) :
    arcQLog (U * spinDiag p 1 * Uᴴ) = U * arcLog p * Uᴴ := by
  have hh : ∃ Y, arcLogGraph (U * spinDiag p 1 * Uᴴ) Y :=
    ⟨_,U,p,hU,rfl,rfl⟩
  rw [arcQLog,dite_eq_left hh]
  obtain ⟨V,q,hv,he,hf⟩ := hh.choose_spec
  exact hf.trans (arc_log_unique hv hU he.symm)

/-- Used for states X and strictly positive reference states Y only. -/
def arcRelative (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (trace (X * (arcQLog X - arcQLog Y))).re

theorem arc_trace_frame (hU : Uᴴ * U = 1) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    trace ((U * X * Uᴴ) * (U * Y * Uᴴ)) = trace (X * Y) := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,hU,Matrix.one_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc U,trace_mul_comm,← Matrix.mul_assoc,hU,Matrix.one_mul]

theorem arc_relative_formula {z p : ℝ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1/2) (hp : 0 < p) (hp' : p < 1/2) :
    arcRelative (V * spinDiag z 1 * Vᴴ) (U * spinDiag p 1 * Uᴴ) =
      arcField p z ((Uᴴ * V) 1 0) := by
  have ht (M : Matrix (Fin 2) (Fin 2) ℂ) :
      V * M * Vᴴ = U * ((Uᴴ*V) * M * (Uᴴ*V)ᴴ) * Uᴴ := by
    rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc U,← Matrix.mul_assoc U,
      mul_eq_one_comm.mp hU,Matrix.one_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc _ (Vᴴ*U), Matrix.mul_assoc Vᴴ, mul_eq_one_comm.mp hU,Matrix.mul_one]
  rw [arcRelative,arc_qlog hV,arc_qlog hU,ht (spinDiag z 1),ht (arcLog z),
    ← Matrix.sub_mul,← Matrix.mul_sub,arc_trace_frame hU]
  exact arc_trace (arc_change hU hV) hz hz' hp hp'

end QuantumCommon

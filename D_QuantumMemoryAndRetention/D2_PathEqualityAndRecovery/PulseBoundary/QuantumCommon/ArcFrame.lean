import QuantumCommon.ArcGrid

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {U V W X Y : Matrix (Fin 2) (Fin 2) ℂ}

theorem arc_unit_pair (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (U * V)ᴴ * (U * V) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ,hU, Matrix.one_mul,hV]

theorem arc_change (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (Uᴴ * V)ᴴ * (Uᴴ * V) = 1 :=
  arc_unit_pair (by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hU) hV

theorem arc_column (hU : Uᴴ * U = 1) :
    Complex.normSq (U 1 0) + Complex.normSq (U 0 0) = 1 := by
  have ht := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hU
  simp [Matrix.mul_apply, Fin.sum_univ_two,Complex.normSq_apply] at ht ⊢
  linarith

theorem arc_minor (c s : ℝ) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    ((U * spinBits c s)ᴴ * V) 1 0 = s * (Uᴴ * V) 0 0 - c * (Uᴴ * V) 1 0 := by
  rw [conjTranspose_mul, Matrix.mul_assoc]
  simp [Matrix.mul_apply, Fin.sum_univ_two,spinBits,spinBit]
  ring

theorem arc_diag_state {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (hU : Uᴴ * U = 1) : IsQuantumState (U * spinDiag p 1 * Uᴴ) := by
  have hd : (spinDiag p 1).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    have hp₀ : 0 ≤ 1-p := by linarith
    change (0:ℂ) ≤ (((1-p) ^ (1-i.val) * p ^ i.val : ℝ) : ℂ)
    exact_mod_cast (show 0 ≤ (1-p) ^ (1-i.val) * p ^ i.val by positivity)
  refine ⟨hd.mul_mul_conjTranspose_same U,?_⟩
  rw [trace_mul_comm,← Matrix.mul_assoc,hU,Matrix.one_mul]
  simp [spinDiag,Matrix.trace_diagonal,Fin.sum_univ_two]

end QuantumCommon

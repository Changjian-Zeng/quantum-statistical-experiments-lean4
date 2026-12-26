import QuantumCommon.WinSDP

/-! Closedness of the finite Choi feasibility set at fixed data. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1500000

theorem winSDP_closed {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
    (u : WinFace X) (v : WinFace Y) (c : ℝ) (T : Finset ℚ) :
    IsClosed {C | WinSDP u v c T C} := by
  have hc (Z : Sq u.W) : Continuous (fun C : Sq (u.W × v.W) => linearOfChoi C Z) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun C : Sq (u.W × v.W) => ∑ a, ∑ b, Z a b * C (a,i) (b,j))
    fun_prop
  have hd (M : Sq v.W) : Continuous (fun C : Sq (u.W × v.W) => winDual C M) := by
    apply continuous_matrix
    intro i j
    exact (Continuous.mul (continuous_const (y := M)) (hc (Matrix.single j i 1))).matrix_trace
  unfold WinSDP
  simp_rw [Set.ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · simp_rw [← Matrix.nonneg_iff_posSemidef]
    exact isClosed_le continuous_const continuous_id
  · simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (hc u.core) continuous_const
  · simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun q => isClosed_iInter fun _ => ?_
    simp_rw [← Matrix.nonneg_iff_posSemidef]
    let s := (q:ℝ)
    let A := u.columnᴴ * mpow (X 0) (-s) * u.column
    let B := v.columnᴴ * mpow (Y 0) (-s) * v.column
    exact isClosed_le continuous_const
      ((continuous_const (y := s⁻¹)).smul ((continuous_const (y := A)).sub
        ((continuous_const (y := c^(-s))).smul (hd B))))

end QuantumCommon

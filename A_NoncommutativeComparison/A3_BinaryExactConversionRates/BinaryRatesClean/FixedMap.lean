import MatrixInput
import SplitBlocks

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology
set_option maxHeartbeats 1600000

variable {I D F O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] [Fintype O] [DecidableEq O]

variable (Φ : CPTPMap (D ⊕ F) (O ⊕ F))

def Solves (T : CPMap D F) : Prop :=
  ∀ X, T.apply X = (splitR Φ).apply X + (splitV Φ).apply (T.apply X)

theorem map_of_matrix {H : Sq (D × F)} (hh : H.PosSemidef)
    (eq : H = (liftCP D (splitR Φ)).apply (twin D) + (liftCP D (splitV Φ)).apply H) :
    ∃ T : CPMap D F, Solves Φ T := by
  obtain ⟨T,ht⟩ := cp_of_matrix hh
  rw [← ht] at eq
  have e : T.toLinearMap = (splitR Φ).toLinearMap +
      (splitV Φ).toLinearMap.comp T.toLinearMap := by
    apply units_ext
    intro i j
    have k := congrArg (fun A : Sq (D × F) => A.submatrix (Prod.mk i) (Prod.mk j)) eq
    simp only [Matrix.submatrix_add,Pi.add_apply,liftCP_block,twin_block] at k
    exact k
  exact ⟨T,fun X => DFunLike.congr_fun e X⟩

theorem channel_of_map {T : CPMap D F} (sol : Solves Φ T) :
    ∃ Ψ : CPTPMap D O, ∀ X, Ψ.apply X =
      (splitL Φ).apply X + (splitU Φ).apply (T.apply X) := by
  let K := (splitL Φ).toLinearMap + (splitU Φ).toLinearMap.comp T.toLinearMap
  have ht (X : Sq D) : (K X).trace = X.trace := by
    have a := split_trace_left Φ X
    have b := split_trace_right Φ (T.apply X)
    have c := congrArg Matrix.trace (sol X)
    rw [Matrix.trace_add] at c
    change ((splitL Φ).apply X + (splitU Φ).apply (T.apply X)).trace = _
    rw [Matrix.trace_add]
    exact (congrArg (((splitL Φ).apply X).trace + ·) (add_right_cancel (b.trans c))).trans a
  have hp : (choiOnPairs K).PosSemidef := by
    have e : choiOnPairs K = (liftCP D (splitL Φ)).apply (twin D) +
        (liftCP D (splitU Φ)).apply ((liftCP D T).apply (twin D)) := by
      ext ⟨i,a⟩ ⟨j,b⟩ : 1
      rw [Matrix.add_apply,liftCP_apply,liftCP_apply,liftCP_block,twin_block]
      rfl
    rw [e]
    exact ((liftCP D (splitL Φ)).apply_posSemidef twin_pos).add
      ((liftCP D (splitU Φ)).apply_posSemidef ((liftCP D T).apply_posSemidef twin_pos))
  obtain ⟨Ψ,_,h⟩ := kraus_of_choi_psd K ht hp
  exact ⟨Ψ,h⟩

end JointLift
#print axioms JointLift.Solves
#print axioms JointLift.map_of_matrix
#print axioms JointLift.channel_of_map

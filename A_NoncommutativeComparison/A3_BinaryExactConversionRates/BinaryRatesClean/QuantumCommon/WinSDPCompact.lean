import QuantumCommon.WinSDP

/-! Compactness of normalized Choi matrices, including empty index types. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1300000

theorem winSDP_compact {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    IsCompact { C : Sq (I × J) | C.PosSemidef ∧
      ∀ a b : I, (∑ j : J, C (a,j) (b,j)) = if a=b then 1 else 0 } := by
  let B := (Fintype.card I : ℂ) • (1 : Sq (I × J))
  apply (isCompact_closedBall (0 : Sq (I × J)) ‖B‖).of_isClosed_subset
  · rw [Set.ofPred_and]
    apply IsClosed.inter
    · simp only [← Matrix.nonneg_iff_posSemidef]
      exact isClosed_Ici
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq ?_ continuous_const
      exact continuous_finsetSum _ fun j _ => by fun_prop
  · rintro C ⟨hp,ht⟩
    have htr : C.trace = Fintype.card I := by
      simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, ht]
    have hl : C ≤ B := by
      apply (loewnerLE_iff_le C B).mp
      have h := psd_le_trace_re_smul_one hp
      simpa only [B,htr,Complex.natCast_re,Complex.ofReal_natCast] using h
    rw [Metric.mem_closedBall, dist_zero_right]
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hl hp.nonneg

end QuantumCommon

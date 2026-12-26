import QuantumCommon.Policies
import QuantumCommon.SignedTest
import QuantumCommon.Operational
import QuantumCommon.BinaryPTP

/-! Transport binary nonorthogonality and block conversions to finite
coordinate labels without assuming a chosen ambient dimension. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J}

private theorem cycle_trace_pos (hx : ∀ i, IsQuantumState (X i)) (hn : X 0 * X 1 ≠ 0)
    (i j : Fin 2) : 0 < (X i * X j).trace.re := by
  have hpos (p q : Fin 2) (hne : X p * X q ≠ 0) : 0 < (X p * X q).trace.re := by
    have hu := positive_trace_product (hx p).1 (hx q).1
    obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp hu.1
    exact hr.lt_of_ne fun e => hne (hu.2.mp (Complex.ext e.symm hi.symm))
  have hdiag (p : Fin 2) : 0 < (X p * X p).trace.re := by
    apply hpos
    intro h
    have h₀ : (X p)ᴴ * X p = 0 := by rwa [(hx p).1.1.eq]
    have ht := (hx p).2
    rw [Matrix.conjTranspose_mul_self_eq_zero.mp h₀,trace_zero] at ht
    exact zero_ne_one ht
  fin_cases i <;> fin_cases j
  · exact hdiag 0
  · exact hpos 0 1 hn
  · rw [trace_mul_comm]; exact hpos 0 1 hn
  · exact hdiag 1

theorem cycle_reindex_pair (hx : ∀ i, IsQuantumState (X i)) (hn : X 0 * X 1 ≠ 0)
    (e : Fin (Fintype.card I) ≃ I) : PairwiseAux (fun i => (X i).submatrix e e) := by
  have ht (A : Sq I) : (A.submatrix e e).trace = A.trace := e.sum_comp (fun i => A i i)
  refine ⟨?_,fun i => ⟨(hx i).1.submatrix e,(ht _).trans (hx i).2⟩,fun i j => ?_⟩
  · apply Fintype.card_pos_iff.mpr
    by_contra! he
    exact hn (by ext i; exact isEmptyElim i)
  · rw [submatrix_mul_equiv,ht]
    exact cycle_trace_pos hx hn i j

theorem cycle_reindex_block {d e : ℕ} (a : Fin d ≃ I) (b : Fin e ≃ J) {k : ℕ}
    (h : plainBlocks X Y k k) :
    plainBlocks (fun i => (X i).submatrix a a) (fun i => (Y i).submatrix b b) k k := by
  let u := Equiv.arrowCongr (Equiv.refl (Fin k)) a
  let v := Equiv.arrowCongr (Equiv.refl (Fin k)) b
  exact (common_relabel_iff u v (fun i => tensorPowerMat (X i) k)
    (fun i => tensorPowerMat (Y i) k)).mp h

end QuantumCommon

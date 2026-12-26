import QuantumCommon.MeanBlockDomainWitness
import QuantumCommon.MaskPrepareBase

/-! If the auxiliary can encode the label in orthogonal states,
all output lengths become free. The two-label example shows the
support-transfer conclusion fails in this enlarged policy. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype τ] [DecidableEq τ] {X : τ → Sq I} {Y : τ → Sq J}

omit [Fintype τ] [DecidableEq τ] in
theorem mean_drop_left (X : τ → Sq I) (Y : τ → Sq J) (hx : ∀ i, (X i).trace = 1) :
    Exact (fun i => X i ⊗ₖ Y i) Y := by
  let e := Equiv.prodComm I J
  have he (i : τ) : (Y i ⊗ₖ X i).submatrix e e = X i ⊗ₖ Y i := by
    ext a b
    exact mul_comm _ _
  have h := (common_relabel_iff e (Equiv.refl J) (fun i => Y i ⊗ₖ X i) Y).mp
    (exact_drop Y X hx)
  simp only [he] at h
  exact h

theorem mean_orthogonal_free (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (n m : ℕ) : fixedBlocks X Y letterState n m := by
  apply exact_trans (mean_drop_left (fun i => tensorPowerMat (X i) n) letterState
    (fun i => (tensorPowerMat_isQuantumState (hx i) n).2))
  let D := fun i => tensorPowerMat (Y i) m ⊗ₖ letterState i
  apply (diagonal_exact_iff (fun i j : τ => if i = j then 1 else 0) D).mpr
  refine ⟨D,fun i => ?_,fun i => ?_⟩
  · have h := tensorPowerMat_isQuantumState (hy i) m
    exact ⟨h.1.kronecker (letter_state i).1,by
      rw [trace_kronecker,h.2,(letter_state i).2,one_mul]⟩
  · simp [ite_smul]

theorem mean_orthogonal_failure (n m : ℕ) (hm : 0 < m) :
    let X := fun _ : Fin 2 => letterState (0 : Fin 2)
    let Y := fun i : Fin 2 => letterState i
    fixedBlocks X Y Y n m ∧ Y 0 * Y 1 = 0 ∧ ¬ witnessBlocks 0 X Y n m := by
  intro X Y
  have hx (i : Fin 2) : IsQuantumState (X i) := letter_state _
  have hy (i : Fin 2) : IsQuantumState (Y i) := letter_state _
  have z : Y 0 * Y 1 = 0 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [Y,letterState,diagonal_mul_diagonal,diagonal_apply]
  refine ⟨mean_orthogonal_free hx hy _ _,z,fun h => ?_⟩
  have hs : ∀ i, supportedIn (X i) (X 0) :=
    fun _ => domain_of_le (by unfold X; rw [sub_self]; exact PosSemidef.zero)
  have u := mean_domain_witness 0 hx hy hs hm h 1
  have e : Y 0 * Y 0 = Y 0 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [Y,letterState,diagonal_mul_diagonal,diagonal_apply]
  have g := domain_fix (hy 1).1 (hy 0).1 u e
  have ht := (hy 1).2
  rw [z] at g
  rw [← g,trace_zero] at ht
  exact zero_ne_one ht

end QuantumCommon
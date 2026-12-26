import QuantumCommon.MeanDualLoss
import QuantumCommon.Sufficient

/-! Positive rates do not require single-copy recovery. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1300000

theorem mean_faithful_target_rate {I J τ : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype τ]
    {X : τ → Sq I} {Y : τ → Sq J}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (h : ∀ i j, X i = X j → Y i = Y j) :
    ∃ r : ℝ, 0 < r ∧ EventuallyFloor (plainBlocks X Y) r := by
  have he (i : τ) : LinearMap.range (Y i).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr (hy i).1.isUnit)
  apply (floor_positive_iff_tests hx (fun i => (hy i).isQuantumState)).mpr
  refine ⟨h,fun i j _ => by rw [he,he],?_⟩
  intro S T _
  have hm (S : Set τ) : InCommon Y S (1 : J → ℂ) := by
    intro i _
    rw [he]
    exact Submodule.mem_top
  exact ⟨1,1,hm S,hm T,fun e => one_ne_zero (dotProduct_star_self_eq_zero.mp e)⟩

theorem mean_reverse_positive {u v : ℝ} (hv : 0 < v) (hu : v < u) (e : u^2+v^2=1) :
    ∃ r : ℝ, 0 < r ∧ EventuallyFloor (plainBlocks
      (binaryRows (meanOutput u v (4/5)) (meanOutput u v (1/5)))
      (binaryRows criticalA criticalB)) r := by
  obtain ⟨ha,hb,hA,hB,_,hneq,_⟩ := mean_path_loss hv hu e
  have hn : meanOutput u v (4/5) ≠ meanOutput u v (1/5) := by
    intro he
    apply hneq
    rw [he]
  apply mean_faithful_target_rate
  · intro i
    fin_cases i
    · exact hA.isQuantumState
    · exact hB.isQuantumState
  · intro i
    fin_cases i
    · exact ha
    · exact hb
  · intro i j
    fin_cases i <;> fin_cases j
    · exact fun _ => rfl
    · exact fun h => (hn h).elim
    · exact fun h => (hn h.symm).elim
    · exact fun _ => rfl

end QuantumCommon

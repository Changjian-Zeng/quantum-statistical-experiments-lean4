import QuantumCommon.ArcRootWordAnalytic

/-! Cancellation of a common faithful returned experiment in exact
two-way conversion. The auxiliary may have different states on every row. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {I J K τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {X : τ → Sq I} {Y : τ → Sq J} {D : τ → Sq K}

theorem arcRootShifted_cancel (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (hd : ∀ i, State (D i))
    (h : Exact (fun i => X i ⊗ₖ D i) (fun i => Y i ⊗ₖ D i))
    (g : Exact (fun i => Y i ⊗ₖ D i) (fun i => X i ⊗ₖ D i)) :
    Exact X Y ∧ Exact Y X := by
  apply (arcRootShifted_iff u hx hy).mp
  intro l
  have hx' (i : τ) : State (X i ⊗ₖ D i) :=
    ⟨(hx i).1.kronecker (hd i).1,by rw [trace_kronecker,(hx i).2,(hd i).2,mul_one]⟩
  have hy' (i : τ) : State (Y i ⊗ₖ D i) :=
    ⟨(hy i).1.kronecker (hd i).1,by rw [trace_kronecker,(hy i).2,(hd i).2,mul_one]⟩
  have he (t : ℝ) : arcRootShiftedAt X u l t * arcRootShiftedAt D u l t =
      arcRootShiftedAt Y u l t * arcRootShiftedAt D u l t := by
    rw [← arcRootShiftedAt_tensor u hx hd,← arcRootShiftedAt_tensor u hy hd]
    exact arcRootShiftedAt_necessary u hx' hy' h g l t
  have hz : arcRootShiftedAt D u l 0 ≠ 0 := by rw [arcRootShiftedAt_zero hd]; exact one_ne_zero
  have e := (arcRootShiftedAt_analytic hx u l).eq_of_eventuallyEq
    (arcRootShiftedAt_analytic hy u l) (z₀ := (0 : ℝ))
    (((arcRootShiftedAt_analytic hd u l 0 (mem_univ _)).continuousAt.eventually_ne hz).mono
      fun t ht => mul_right_cancel₀ ht (he t))
  simpa only [arcRootShiftedAt_one hx,arcRootShiftedAt_one hy] using congrFun e 1

theorem arcRootShifted_fixed (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (hd : ∀ i, State (D i)) {n m : ℕ}
    (h : fixedBlocks X Y D n m) (g : fixedBlocks Y X D m n) :
    plainBlocks X Y n m ∧ plainBlocks Y X m n := by
  have hx' (i : τ) : State (tensorPowerMat (X i) n) :=
    ⟨tensorPowerMat_posDef (hx i).1 n,by rw [tensorPowerMat_trace,(hx i).2,one_pow]⟩
  have hy' (i : τ) : State (tensorPowerMat (Y i) m) :=
    ⟨tensorPowerMat_posDef (hy i).1 m,by rw [tensorPowerMat_trace,(hy i).2,one_pow]⟩
  exact arcRootShifted_cancel u hx' hy' hd h g

end QuantumCommon

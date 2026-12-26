import NestEqualSmoothJoint
import NestRateMix

noncomputable section
namespace NestTensor
open Matrix QuantumCommon QCert BlockDiagMemory ArcRates Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

open NestCompact

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J}

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem reset_limit (X : Fin 2 → Sq I) (Y : Fin 2 → Sq J) :
    Tendsto (fun e => firstMix (X 0) (X 1) e ⊗ₖ firstMix (Y 0) (Y 1) e)
      (𝓝[>] (0:ℝ)) (𝓝 (X 0 ⊗ₖ Y 0)) := by
  have c : Continuous (fun z : Sq I × Sq J => z.1 ⊗ₖ z.2) := by
    apply continuous_matrix
    intro i j
    exact (continuous_fst.matrix_elem i.1 j.1).mul (continuous_snd.matrix_elem i.2 j.2)
  have w := (firstMix_limit (X 0) (X 1)).prodMk_nhds (firstMix_limit (Y 0) (Y 1))
  have p := (c.tendsto (X 0,Y 0)).comp w
  exact p

theorem reset_separate (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (d : D) : ∃ e : D,
      Exact (fun i => mixedTarget (X 0) (X 1) e.val i ⊗ₖ mixedTarget (Y 0) (Y 1) e.val i)
        (mixedTarget (X 0 ⊗ₖ Y 0) (X 1 ⊗ₖ Y 1) d.val) := by
  have h := (reset_limit X Y).eventually
    (corrects_all (tensor_state hx hy 0) (tensor_state hx hy 1) _ d.property)
  obtain ⟨e,r,g⟩ := (h.and (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  obtain ⟨T,t⟩ := r (tensor_state (mixed_state (hx 0) (hx 1) g) (mixed_state (hy 0) (hy 1) g) 0)
  refine ⟨⟨e,g⟩,T,fun i => ?_⟩
  fin_cases i
  · exact t 0
  · exact t 1

theorem smooth_both (x y : M) (d : D) : ∃ e : D, R (smooth (x+y) e) (smooth x d + smooth y d) := by
  obtain ⟨a,rfl⟩ := place_surj x
  obtain ⟨b,rfl⟩ := place_surj y
  exact ⟨⟨d.val^2,pow_pos d.property.1 _,pow_lt_one₀ d.property.1.le d.property.2
    (by decide : (2:ℕ) ≠ 0)⟩,reset_joint a.state b.state d.val d.property⟩

theorem smooth_separate (x y : M) (d : D) : ∃ e : D, R (smooth x e + smooth y e) (smooth (x+y) d) := by
  obtain ⟨a,rfl⟩ := place_surj x
  obtain ⟨b,rfl⟩ := place_surj y
  obtain ⟨e,h⟩ := reset_separate a.state b.state d
  exact ⟨e,h⟩

end NestTensor
#print axioms NestTensor.reset_limit
#print axioms NestTensor.reset_separate
#print axioms NestTensor.smooth_both
#print axioms NestTensor.smooth_separate

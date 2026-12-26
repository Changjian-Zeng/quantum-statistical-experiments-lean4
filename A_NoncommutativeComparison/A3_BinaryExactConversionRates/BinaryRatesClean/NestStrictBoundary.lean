import NestStrictSupport
import CriticalMix

noncomputable section
namespace ArcRates
open Matrix QuantumCommon BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
variable {G : Type} [Fintype G] [DecidableEq G] {ρ σ : Sq G}

open scoped ENNReal
open CatalystCenterPetz (asymptoticRateOf)
variable {I : Type} [Fintype I] [DecidableEq I]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
include hx hy

theorem weak_zero_test (blocked : ¬ PairTests X (mixedTarget (Y 0) (Y 1) (1/2))) :
    weakValue X (Y 0) (Y 1) = 0 := by
  let d : Set.Ioo (0:ℝ) 1 := ⟨1/2,by constructor <;> norm_num⟩
  apply le_antisymm _ bot_le
  exact iInf_le_of_le d ((rate_zero_iff hx
    (mixed_state (hy 0) (hy 1) d.property)).mpr blocked).le

theorem weak_range_zero
    (xy : LinearMap.range (X 0).mulVecLin ≤ LinearMap.range (X 1).mulVecLin)
    (yx : ¬ LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin) :
    weakValue X (Y 0) (Y 1) = 0 := by
  apply weak_zero_test hx hy
  intro p
  let d : Set.Ioo (0:ℝ) 1 := ⟨1/2,by constructor <;> norm_num⟩
  exact yx ((mixed_reverse (hy 0) (hy 1) d).mp (p.2.1 0 1 xy))

theorem weak_equal_zero (ex : X 0 = X 1) (ny : Y 0 ≠ Y 1) :
    weakValue X (Y 0) (Y 1) = 0 := by
  apply weak_zero_test hx hy
  intro p
  exact firstMix_distinct ny (a:=1/2) (by constructor <;> norm_num) (p.1 ex)

theorem weak_same_top (ey : Y 0 = Y 1) : weakValue X (Y 0) (Y 1) = ⊤ := by
  unfold weakValue
  apply top_unique
  refine le_iInf fun d => ?_
  apply ((rate_top_iff hx (mixed_state (hy 0) (hy 1) d.property)).mpr ?_).ge
  apply Or.inr
  change firstMix (Y 0) (Y 1) d.val = Y 1
  rw [ey,firstMix,← add_smul,sub_add_cancel,one_smul]

end ArcRates
#print axioms ArcRates.weak_zero_test
#print axioms ArcRates.weak_range_zero
#print axioms ArcRates.weak_equal_zero
#print axioms ArcRates.weak_same_top
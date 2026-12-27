import NcFloor
import NcAction

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {D U Q R : Type} [Fintype D] [Fintype U] [Fintype Q] [Fintype R]
  [DecidableEq D] [DecidableEq U] [DecidableEq Q] [DecidableEq R] {m : ℕ} {γ : ℝ}

theorem floor_action_shuffle (T : Super m D R Unit) :
    FloorChoi T = (choiOnPairs (ActionMap T)).submatrix (floorPair m D R) (floorPair m D R) := by
  rw [← floor_shuffle,action_grid]

theorem floor_action_pos (T : Super m D R Unit) :
    (FloorChoi T).PosSemidef ↔ (choiOnPairs (ActionMap T)).PosSemidef := by
  rw [floor_action_shuffle]
  exact ⟨fun h => h.submatrix (floorPair m D R).symm,fun h => h.submatrix _⟩

theorem floor_power_psd (m : ℕ) (U Q R : Type) [Fintype U] [Fintype Q]
    [DecidableEq U] [DecidableEq Q] [DecidableEq R] (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    (FloorChoi (FloorSuper m U Q R γ)).PosSemidef := by
  rw [floor_power]
  exact (tensorPowerMat_posSemidef (floor_choi_psd U Q hg hg') _).kronecker PosSemidef.one

theorem floor_power_range (m : ℕ) (U Q R : Type) [Fintype U] [Fintype Q] [Fintype R]
    [DecidableEq U] [DecidableEq Q] [DecidableEq R] [Nonempty U]
    (hg : 0 < γ) (hg' : γ ≤ 1/2) :
    LinearMap.range (FloorChoi (FloorSuper m U Q R γ)).mulVecLin =
      LinearMap.range (FloorSupport m U Q R).mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    refine ⟨FloorChoi (FloorSuper m U Q R γ) *ᵥ v,?_⟩
    rw [mulVecLin_apply,mulVecLin_apply,Matrix.mulVec_mulVec,(floor_power_fixed m U Q R γ).1]
  have hp := pow_pos (floor_order U Q hg hg').1 m
  have he := floor_order_convert hp (floor_power_order m U Q R hg hg')
  apply range_le_of_scaled_bound (t := Real.log ((FloorMu (U ⊕ Q) γ)^m)⁻¹)
    ((tensorPowerMat_posSemidef (floor_k_psd U Q) m).kronecker PosSemidef.one)
    (floor_power_psd m U Q R hg.le (by linarith))
  rw [Real.exp_log (inv_pos.mpr hp),Complex.coe_smul]
  exact Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr he)

end NoncommutingTargetRates

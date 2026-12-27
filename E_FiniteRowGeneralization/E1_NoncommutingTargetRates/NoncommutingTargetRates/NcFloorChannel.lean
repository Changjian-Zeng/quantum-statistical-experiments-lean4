import NcFloorMix
import NcLiftTrace

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {D U Q R : Type} [Fintype D] [Fintype U] [Fintype Q] [Fintype R]
  [DecidableEq D] [DecidableEq U] [DecidableEq Q] [DecidableEq R] {m : ℕ} {γ : ℝ}

theorem floor_one_trace (x y : D) :
    (single x y (1:ℂ)).trace = (1:Sq D) x y := by
  by_cases h : x = y
  · subst y; rw [trace_single_eq_same,Matrix.one_apply_eq]
  rw [trace_single_eq_of_ne _ _ _ h,Matrix.one_apply_ne h]

theorem floor_tr_pair (x : OpIndex m D R) :
    TrPair x = PairDelta x.2 * ∏ j, PairDelta (x.1 j) := by
  dsimp only
  rw [floor_one_trace]
  have he : (1:Sq (Space m D R)) = tensorPowerMat (1:Sq D) m ⊗ₖ (1:Sq R) := by
    rw [tensorPowerMat_one,one_kronecker_one]
  rw [he,kroneckerMap_apply,tensorPowerMat_apply,mul_comm]
  rfl

theorem floor_super_trace (m : ℕ) (U Q R : Type) [Fintype U] [Fintype Q] [Fintype R]
    [DecidableEq U] [DecidableEq Q] [DecidableEq R] [Nonempty U] (γ : ℝ) :
    ∀ X, (ActionMap (FloorSuper m U Q R γ) X).trace = X.trace := by
  apply (trace_characterization _).mpr
  intro x
  rw [action_grid,tr_tensor,floor_tr_pair,Fintype.sum_unique]
  have hs (j : Fin m) : (∑ a, FloorSlot (FloorMap U Q γ) (a,a) (x.1 j)) = PairDelta (x.1 j) :=
    (floor_map_trace U Q γ (single (x.1 j).1 (x.1 j).2 1)).trans
      (floor_one_trace (x.1 j).1 (x.1 j).2)
  exact congrArg (PairDelta x.2 * ·) (prod_congr rfl fun j _ => hs j)

theorem floor_super_channel (m : ℕ) (U Q R : Type) [Fintype U] [Fintype Q] [Fintype R]
    [DecidableEq U] [DecidableEq Q] [DecidableEq R] [Nonempty U]
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    QCert.channel (ActionMap (FloorSuper m U Q R γ)) :=
  (channel_iff_choi _).mpr ⟨floor_super_trace m U Q R γ,
    (floor_action_pos _).mp (floor_power_psd m U Q R hg hg')⟩

end NoncommutingTargetRates

import StableSpace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
noncomputable section
namespace LieMemory
open Matrix Module BlockDiagMemory NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} {L : Space d}

def gibbs (L : Space d) : Space d := (exp L).trace⁻¹ • exp L

theorem exp_positive (hl : L.IsHermitian) : (exp L).PosDef := by
  apply Matrix.isStrictlyPositive_iff_posDef.mp
  exact ⟨(show IsSelfAdjoint L from hl).exp_nonneg, Matrix.isUnit_exp L⟩

theorem gibbs_faithful [NeZero d] (hl : L.IsHermitian) : IsFaithfulState (gibbs L) := by
  have h := exp_positive hl
  have t := h.trace_pos
  refine ⟨h.smul (inv_pos.mpr t),?_⟩
  rw [gibbs,trace_smul,smul_eq_mul,inv_mul_cancel₀ t.ne']

theorem gibbs_commute (hl : L.IsHermitian) (Y : Space d) :
    Commute Y L ↔ Commute Y (gibbs L) := by
  constructor
  · intro h
    exact h.exp_right.smul_right _
  intro h
  by_cases hd : d = 0
  · subst d
    exact Subsingleton.elim _ _
  let _ : NeZero d := ⟨hd⟩
  have nz : (exp L).trace ≠ 0 := (exp_positive hl).trace_pos.ne'
  have e := h.symm.smul_left (exp L).trace
  rw [gibbs,smul_inv_smul₀ nz] at e
  have a : Commute (CFC.log (exp L)) Y := e.cfc_real Real.log
  rw [CFC.log_exp _ (show IsSelfAdjoint L from hl)] at a
  exact a.symm

theorem gibbs_kernel (hl : L.IsHermitian) :
    LinearMap.ker (action (gibbs L)) = LinearMap.ker (action L) := by
  have e (A Y : Space d) : action A Y = 0 ↔ Commute Y A := by
    change Complex.I • (A*Y-Y*A) = 0 ↔ Y*A = A*Y
    rw [smul_eq_zero,or_iff_right Complex.I_ne_zero,sub_eq_zero,eq_comm]
  ext Y
  rw [LinearMap.mem_ker,LinearMap.mem_ker,e,e,gibbs_commute hl]

theorem gibbs_degree (W : Submodule ℝ (Space d)) (hl : L.IsHermitian) :
    degree W (gibbs L) = degree W L := by
  have a := ((action (gibbs L)).domRestrict W).finrank_range_add_finrank_ker
  have b := ((action L).domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict,gibbs_kernel hl,LinearMap.range_domRestrict] at a
  rw [LinearMap.ker_domRestrict,LinearMap.range_domRestrict] at b
  exact Nat.add_right_cancel (a.trans b.symm)

end LieMemory

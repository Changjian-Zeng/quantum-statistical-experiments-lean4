import QuantumCommon.PairFormula
import QuantumCommon.PowerExact
import QuantumCommon.PowerPairUpper
import QuantumCommon.PowerPairLower
import QuantumCommon.LoopJoint

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

/-- Optimization removes the oscillation. This is exact joint
return, with the same pairwise nonorthogonality rule at every length. -/
theorem loop_optional_iff (n k : ℕ) :
    optionalFamily k (fun i => tensorPowerMat (loopX i) n) ↔
      (if n = 0 then 1 else 2) ≤ k := by
  have hx i := tensorPowerMat_posSemidef (loopX_psd i) n
  rw [optionalFamily_iff hx]
  by_cases hz : n = 0
  · rw [ite_eq_left hz]
    constructor
    · intro h
      exact rankExact_one_le ((memory_rank_iff _ _ _).mp (h (fun _ => 0)))
    · intro hk f
      subst n
      apply memory_mono hk
      simpa only [Nat.choose_zero_right] using
        viaMemory_power_bound (fun i => loopX (f i))
          (fun i => (loopX_psd (f i)).isHermitian) 0
  rw [ite_eq_right hz]
  exact ⟨power_pair_lower (Nat.pos_of_ne_zero hz),fun hk f => memory_mono hk (power_pair_upper n f)⟩

theorem loop_fixed_iff (n k : ℕ) :
    ViaMemory k (fun i => tensorPowerMat (loopX i) n ⊗ₖ diagonal (pairFlag i))
      (fun i => tensorPowerMat (loopX i) n ⊗ₖ diagonal (pairFlag i)) ↔
      (if n = 0 then 1 else 2) ≤ k :=
  (optionalFamily_fixed (fun i => tensorPowerMat_posSemidef (loopX_psd i) n)).symm.trans
    (loop_optional_iff n k)

theorem loop_power_comparison (n k : ℕ) :
    (ViaMemory k (fun i => tensorPowerMat (loopX i) n)
      (fun i => tensorPowerMat (loopX i) n) ↔
        (if n = 0 then 1 else if Even n then 4 else 8) ≤ k) ∧
    (optionalFamily k (fun i => tensorPowerMat (loopX i) n) ↔
        (if n = 0 then 1 else 2) ≤ k) :=
  ⟨power_loop_iff n k,loop_optional_iff n k⟩

end QuantumCommon

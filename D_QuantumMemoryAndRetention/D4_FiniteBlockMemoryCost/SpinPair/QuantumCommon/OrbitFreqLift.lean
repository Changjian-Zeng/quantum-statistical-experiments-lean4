import QuantumCommon.OrbitFreqWedge
import QuantumCommon.OrbitSpanSym

/-! Transport a detecting operator through the alternating tensor after
permuting the input coordinates. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {n : ℕ} (K : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
  (σ : Equiv.Perm (Fin (n+2)))

def orbitWedgeLift : Matrix (Fin (n+2) → Fin 2) (Fin (n+2) → Fin 2) ℂ :=
  orbitWedge n * K * (orbitWedge n)ᴴ * orbitPerm σ

theorem orbitWedgeLift_commute (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (h : K * tensorPowerMat Q n = tensorPowerMat Q n * K) :
    orbitWedgeLift K σ * tensorPowerMat Q (n+2) =
      tensorPowerMat Q (n+2) * orbitWedgeLift K σ := by
  rw [orbitWedgeLift,Matrix.mul_assoc _ (orbitPerm σ),orbitPerm_commute,
    ← Matrix.mul_assoc,← Matrix.mul_assoc (tensorPowerMat Q (n+2)) _ (orbitPerm σ),
    Matrix.mul_assoc _ (orbitWedge n)ᴴ,orbit_wedge_adjoint_mul,Matrix.mul_smul,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ K,h,
    ← Matrix.mul_assoc (tensorPowerMat Q (n+2)),← Matrix.mul_assoc (tensorPowerMat Q (n+2)),
    orbit_wedge_mul]
  simp only [Matrix.smul_mul,Matrix.mul_assoc]

theorem orbitWedgeLift_rank : (orbitWedgeLift K σ).rank ≤ K.rank :=
  (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

theorem orbitWedgeLift_ne_zero {x : (Fin (n+2) → Fin 2) → ℂ}
    (h : K *ᵥ ((orbitWedge n)ᴴ *ᵥ (orbitPerm σ *ᵥ x)) ≠ 0) :
    orbitWedgeLift K σ *ᵥ x ≠ 0 := by
  intro hz
  apply h
  apply orbit_wedge_injective n
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  exact hz

end QuantumCommon

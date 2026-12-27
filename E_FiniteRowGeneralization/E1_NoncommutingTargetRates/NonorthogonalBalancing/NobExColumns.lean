import NobExTest
import NobExGap

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {T D : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T] [Nonempty T]

theorem exclusion_zero {L l : ℕ} {P : Sq D} {U : Sq (Fin L → D)}
    (h : exclusionDomain P L l ≤ LinearMap.ker U.mulVecLin)
    {X : Type} [Fintype X] (A : Matrix (Fin L → D) X ℂ)
    (ha : LinearMap.range A.mulVecLin ≤ exclusionDomain P L l) : U * A = 0 := by
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  exact LinearMap.mem_ker.mp (h (ha ⟨x,rfl⟩))

theorem exclusion_columns (P : T → Sq D)
    (hs : ∀ i, (P i)ᴴ = P i) (hp : ∀ i, P i * P i = P i)
    (hz : ∀ x, (∀ i, P i *ᵥ x = x) → x = 0) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ μ • (1:Sq D) ≤ ExclusionMean P ∧
    ∀ L l : ℕ, (Fintype.card T:ℝ) * l ≤ μ * L/2 →
    ∃ U : T → Sq (Fin L → D),
      (∀ i (A : Sq (Fin L → D)), LinearMap.range A.mulVecLin ≤ exclusionDomain (P i) L l →
        U i * A = 0) ∧
      (∑ i, (U i)ᴴ * U i) ≤ 1 ∧
      1 - ∑ i, (U i)ᴴ * U i ≤ Real.exp (-μ * L/8) • (1:Sq (Fin L → D)) := by
  obtain ⟨μ,hμ,hu,hb⟩ := exclusion_gap P hs hp hz
  refine ⟨μ,hμ,hu,hb,?_⟩
  intro L l hl
  obtain ⟨U,hz',hu',hb'⟩ := exclusion_test P hs hp hu hb L l hl
  refine ⟨U,fun i A => exclusion_zero (hz' i) A,hu',?_⟩
  rw [sub_le_comm]
  rwa [sub_smul,one_smul] at hb'

end NonorthogonalBalancing

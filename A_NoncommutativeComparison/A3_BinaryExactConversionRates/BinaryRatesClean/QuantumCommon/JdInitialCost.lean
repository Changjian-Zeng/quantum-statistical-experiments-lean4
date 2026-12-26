import QuantumCommon.JdInitialSlot
import QuantumCommon.OrderDomain

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] [DecidableEq I] {A P : Sq I}

/-- Exact one-copy obstruction in the singular case. -/
theorem jdInitial_cost_iff (ha : 0 ≤ A) :
    (∃ K : ℝ, 1 ≤ K ∧ JdWeight A P (K^2)) ↔
      LinearMap.range (P*A*Pᴴ).mulVecLin ≤ LinearMap.range A.mulVecLin := by
  have ht := ha.posSemidef.mul_mul_conjTranspose_same P
  constructor
  · rintro ⟨K,hK,h⟩
    have hk : 0 < K := zero_lt_one.trans_le hK
    apply domain_range ht ha.posSemidef
    refine ⟨log (K^2),?_⟩
    have hcast : (K^2) • A = (((K^2):ℝ):ℂ) • A := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    rw [tiltRow,exp_log (by positivity),← hcast]
    exact (sub_nonneg.mpr h).posSemidef
  · intro hg
    obtain ⟨c,hc,h⟩ := calib_dominated ht ha.posSemidef hg
    have hcast : c • A = (c:ℂ) • A := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    rw [← hcast] at h
    refine ⟨c+1,by linarith,jdWeight_mono ha (show JdWeight A P c from h) ?_⟩
    nlinarith [sq_nonneg c]

theorem jdInitial_cost (ha : A.PosDef) (P : Sq I) :
    ∃ K : ℝ, 1 ≤ K ∧ JdWeight A P (K^2) := by
  apply (jdInitial_cost_iff ha.posSemidef.nonneg).mpr
  have ht : LinearMap.range A.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr ha.isUnit)
  rw [ht]
  exact le_top

/-- Fix A and P before selecting a cost. This cost works for every positive
    length of this same word system. -/
theorem jdInitial_fixed (ha : A.PosDef) (hp : P.IsHermitian) (he : P*P=P) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ, 1 ≤ k →
      let U := (k:ℝ)⁻¹ • (1+∑ i : Fin k, jdInitialSlot P i)
      JdSector (tensorPowerMat P k) U (1+(k:ℝ)⁻¹) ∧
        JdWeight (tensorPowerMat A k) U ((K+1)^2) := by
  obtain ⟨K,hK,h⟩ := jdInitial_cost ha P
  exact ⟨K,hK,fun _ hk => jdInitial_tensor ha.posSemidef.nonneg hp he hK hk h⟩

end QuantumCommon

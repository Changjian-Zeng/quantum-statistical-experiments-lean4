import QuantumCommon.MeanDual
import QuantumCommon.MeanDualPencil
import QuantumCommon.TransposeTest
import QuantumCommon.KrausBridge
import QuantumCommon.PositiveOrder

/-! All the comparisons below concern the same ordered rows of the
same pair. The physical obstruction is a one-copy statement. -/
namespace QuantumCommon
open QCert Matrix QuantumUnified QuantumUnified.CircleTranspose
open scoped ComplexOrder

def meanSameReadings {h d : ℕ} (X Y : Experiment h d) : Prop :=
  ∀ i j : Fin h,
    commonTraces (Y i) (Y j) = commonTraces (X i) (X j) ∧
    (∀ n : ℕ, ∀ u v : ℂ, commonTraces (u • tpow (Y i) n) (v • tpow (Y j) n) =
      commonTraces (u • tpow (X i) n) (v • tpow (X j) n)) ∧
    (∀ n, maximalMass (Y i) (Y j) n = maximalMass (X i) (X j) n) ∧
    commonRoot (Y i) (Y j) = commonRoot (X i) (X j) ∧
    (∀ s, commonProfile (Y i) (Y j) s = commonProfile (X i) (X j) s) ∧
    shortScales (Y i) (Y j) = shortScales (X i) (X j) ∧
    shortBeta (Y i) (Y j) = shortBeta (X i) (X j)

theorem mean_dual_all {h d : ℕ} (X : Experiment h d) :
    meanSameReadings X (expTranspose X) := by
  intro i j
  exact ⟨mean_dual_traces (X i) (X j),mean_dual_scaled (X i) (X j),
    mean_dual_mass (X i) (X j),mean_dual_root (X i) (X j),mean_dual_profile (X i) (X j),
    mean_dual_scales (X i) (X j),mean_dual_beta (X i) (X j)⟩

theorem mean_dual_separation :
    (∀ {h d : ℕ} (X : Experiment h d), meanSameReadings X (expTranspose X) ∧
      meanSamePencils X (expTranspose X)) ∧
    let X := q13GaussianExp
    let Y := expTranspose X
    (∀ i, BlockDiagMemory.IsFaithfulState (X i)) ∧
    (∀ i, BlockDiagMemory.IsFaithfulState (Y i)) ∧
    meanSameReadings X Y ∧ meanSamePencils X Y ∧ PositiveExact X Y ∧ PositiveExact Y X ∧
    ¬ Exact X Y ∧ ¬ Exact Y X := by
  obtain ⟨hx,hy,hxy,hyx,hf,hr⟩ := q13_separation
  refine ⟨fun X => ⟨mean_dual_all X,mean_dual_pencils X⟩,?_⟩
  intro X Y
  exact ⟨(unified_faithful_iff X).mp hx,(unified_faithful_iff Y).mp hy,mean_dual_all X,
    mean_dual_pencils X,(unified_ptp_iff X Y).mp hxy,(unified_ptp_iff Y X).mp hyx,
    fun h => hf ((unified_exact_iff X Y).mpr h),fun h => hr ((unified_exact_iff Y X).mpr h)⟩

end QuantumCommon

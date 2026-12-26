import QuantumCommon.MaskWalkBase
import QuantumCommon.MaskCompare
import QuantumCommon.MaskScale
import QuantumCommon.SingularPair

/-! Simultaneous comparison on the entire integer walk using a fixed
pair of nonnegative lists indexed by the auxiliary space. -/
namespace QuantumCommon
open QCert Matrix Real
open scoped ComplexOrder
set_option maxHeartbeats 1100000

theorem short_walk {J : Type} [Fintype J] [DecidableEq J] {K L : Sq J}
    (hk : K.PosSemidef) (hl : L.PosSemidef) :
    ∃ u v : J → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧ ∀ j : ℤ,
      (∑ i, min (u i * 2^j) (v i * 2^(-j))) ≤ walkMass K L j ∧
      walkMass K L j ≤ 2 * (∑ i, min (u i * 2^j) (v i * 2^(-j))) := by
  obtain ⟨V,a,b,hv,ha,hb,ea,eb⟩ := exists_psd_pair hk hl
  refine ⟨fun i => colMass V i * a i,fun i => colMass V i * b i,
    fun i => mul_nonneg (colMass_pos hv i).le (ha i),
    fun i => mul_nonneg (colMass_pos hv i).le (hb i),?_⟩
  intro j
  have hp (k : ℤ) : 0 < (2:ℝ)^k := by positivity
  have hA := scaled_diag ea (log ((2:ℝ)^j))
  have hB := scaled_diag eb (log ((2:ℝ)^(-j)))
  rw [exp_log (hp j)] at hA
  rw [exp_log (hp (-j))] at hB
  have h := mask_compare hv (fun i => mul_nonneg (hp j).le (ha i))
    (fun i => mul_nonneg (hp (-j)).le (hb i)) hA hB
  have e : (∑ i, min (colMass V i * a i * 2^j) (colMass V i * b i * 2^(-j))) =
      ∑ i, colMass V i * min (2^j * a i) (2^(-j) * b i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_min_of_nonneg _ _ (colMass_pos hv i).le,mul_assoc,mul_assoc,
      mul_comm (a i),mul_comm (b i)]
  rw [e]
  dsimp only at h
  simpa only [walkMass,Complex.ofReal_zpow] using h

end QuantumCommon

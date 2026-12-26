import QuantumCommon.JdInitialSlot
import QuantumCommon.JdPositiveFilter
import QuantumCommon.JdPeakBound
import QuantumCommon.JdWeightIter
import QuantumCommon.JdGramGeometry
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000
variable {I : Type} [Fintype I] [DecidableEq I] {A V W : Sq I} {c d : ℝ}

def JdFilter (B A T : Sq I) (ξ C : ℝ) : Prop :=
  T * B = B ∧ 0 ≤ T ∧ T ≤ 1 ∧
  0 ≤ T - B ∧ T - B ≤ ξ • (1-B) ∧ (1-Tᴴ*T).PosSemidef ∧
  (∀ x, jdGramSize ((T * (1-B)) *ᵥ x) ≤ ξ * jdGramSize x) ∧ JdWeight A T C

theorem jdFilter_from {B : Sq I} {K : ℝ} {k l : ℕ}
    (hb : B.IsHermitian) (he : B*B=B) (ha : 0 ≤ A) (hk : 0 < k) (hl : k ≤ 4^l)
    (hK : 1 ≤ K) (hs : JdSector B V (1+(k:ℝ)⁻¹)) (hv : JdWeight A V ((K+1)^2))
    (d : ℕ) :
    ∃ T, JdFilter B A T (((2:ℝ)⁻¹)^d) ((9*(K+1))^(2*d*2^l)) := by
  have hp := jdPeak_two hk hl
  obtain ⟨a,b,c,e,f,g,h⟩ := jdPositive_filter hb he hs hp d
  exact ⟨_,a,b,c,e,f,g,h,jdWeight_final ha hv (by linarith) (le_trans (by norm_num) hp) l d⟩

theorem jdFilter_slots {K : ℝ} {k l : ℕ}
    (ha : 0 ≤ A) (hk : 0 < k) (hl : k ≤ 4^l) (hK : 1 ≤ K)
    (P : Fin k → Sq I) (hp : ∀ i, (P i).IsHermitian) (he : ∀ i, P i * P i = P i)
    (hc : ∀ i j, P i * P j = P j * P i) (hw : ∀ i, JdWeight A (P i) (K^2))
    (d : ℕ) :
    ∃ T, JdFilter (List.ofFn P).prod A T (((2:ℝ)⁻¹)^d) ((9*(K+1))^(2*d*2^l)) := by
  obtain ⟨hb,hf,_⟩ := jdInitial_product P hp he hc
  exact jdFilter_from hb hf ha hk hl hK (jdInitial_meet P hk hp he hc)
    (jdInitial ha hK hk P hw) d

theorem jdFilter_angle {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ < 1) :
    ∃ d : ℕ, (((2:ℝ)⁻¹)^d)^2 ≤ (1-ρ)/(3+ρ) := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt ((3+ρ)/(1-ρ)) (show (1:ℝ) < 2 by norm_num)
  have h := (div_lt_iff₀ (by linarith : 0 < 1-ρ)).mp hd
  refine ⟨d,?_⟩
  have hp : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  rw [inv_pow,inv_pow, inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h,mul_le_mul_of_nonneg_right (le_self_pow₀ hp (by decide : (2:ℕ) ≠ 0))
    (by linarith : 0 ≤ 1-ρ)]


/-- The background may be singular. Its one-slot bound, rather than
invertibility, is the hypothesis used by the iteration. -/
theorem jdFilter_tensor {K : ℝ} {k l : ℕ}
    (ha : 0 ≤ A) (hk : 0 < k) (hl : k ≤ 4^l) (hK : 1 ≤ K)
    (hp : V.IsHermitian) (he : V*V=V) (hw : JdWeight A V (K^2)) (d : ℕ) :
    ∃ T, JdFilter (tensorPowerMat V k) (tensorPowerMat A k) T
      (((2:ℝ)⁻¹)^d) ((9*(K+1))^(2*d*2^l)) := by
  rw [← jdInitial_slot_prod]
  exact jdFilter_slots (tensorPowerMat_posSemidef ha.posSemidef k).nonneg hk hl hK
    (jdInitialSlot V) (jdInitial_slot_herm hp) (jdInitial_slot_idem he)
    (jdInitial_slot_comm V) (jdInitial_slot_weight ha hw) d

end QuantumCommon

import NcFloorBound
import QuantumCommon.MaskShort

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

theorem floor_scalar {γ d u : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1/2) (hu : 1 ≤ u) (hd : u ≤ d) :
    let μ := γ / (2*d*(d+1))
    0 < μ ∧ μ*2 ≤ 1-γ ∧ μ*(1+2*u) ≤ γ / u := by
  have hu' : 0 < u := by linarith
  have hd' : 0 < d := hu'.trans_le hd
  have hk : 2 ≤ 2*d*(d+1) := by nlinarith
  have hf : (1+2*u)*u ≤ 2*d*(d+1) := by nlinarith
  refine ⟨by positivity,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ 1-γ)]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hu',mul_assoc]
  exact mul_le_mul_of_nonneg_left hf hg.le

variable (U Q : Type) [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
  [Nonempty U] {γ : ℝ}

theorem floor_order (hg : 0 < γ) (hg' : γ ≤ 1/2) :
    0 < FloorMu (U ⊕ Q) γ ∧
    FloorMu (U ⊕ Q) γ • FloorK U Q ≤ choiOnPairs (FloorMap U Q γ) := by
  have hu : (1:ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.card_pos (α := U)
  have hd : (Fintype.card U:ℝ) ≤ Fintype.card (U ⊕ Q) := by
    rw [Fintype.card_sum,Nat.cast_add]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨hp,h₁,h₂⟩ := floor_scalar hg hg' hu hd
  refine ⟨hp,(smul_le_smul_of_nonneg_left (floor_k_cap U Q) hp.le).trans ?_⟩
  rw [smul_add,smul_smul,smul_smul,floor_choi]
  exact add_le_add (smul_le_smul_of_nonneg_right h₁ (vecProj_posSemidef _).nonneg)
    (smul_le_smul_of_nonneg_right h₂ (floor_h_psd U Q).nonneg)

theorem floor_range_eq (hg : 0 < γ) (hg' : γ ≤ 1/2) :
    LinearMap.range (choiOnPairs (FloorMap U Q γ)).mulVecLin =
      LinearMap.range (FloorK U Q).mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    refine ⟨choiOnPairs (FloorMap U Q γ) *ᵥ v,?_⟩
    rw [mulVecLin_apply,mulVecLin_apply,Matrix.mulVec_mulVec,floor_k_choi]
  obtain ⟨hp,hle⟩ := floor_order U Q hg hg'
  have h := smul_le_smul_of_nonneg_left hle (inv_pos.mpr hp).le
  rw [inv_smul_smul₀ hp.ne'] at h
  apply range_le_of_scaled_bound (t := Real.log (FloorMu (U ⊕ Q) γ)⁻¹) (floor_k_psd U Q)
    (floor_choi_psd U Q hg.le (by linarith))
  rw [Real.exp_log (inv_pos.mpr hp),Complex.coe_smul]
  exact Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)

end NoncommutingTargetRates

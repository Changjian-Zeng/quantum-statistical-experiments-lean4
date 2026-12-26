import QuantumCommon.JdPositivePower
import QuantumCommon.JdGramNorm

noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] [DecidableEq I] {H U P : Sq I} {b c : ℝ}

theorem jdPositive_contract (hl : 0 ≤ H) (hu : H ≤ 1) :
    (1-Hᴴ*H).PosSemidef := by
  rw [(Matrix.nonneg_iff_posSemidef.mp hl).isHermitian.eq]
  exact Matrix.le_iff.mp ((jdPositive_effect hl hu).trans hu)

theorem jdPositive_size (hl : 0 ≤ H) (hu : H ≤ 1) (hc : 0 ≤ c) (x : I → ℂ) :
    jdGramSize (((c:ℂ) • H) *ᵥ x) ≤ c * jdGramSize x := by
  have hv := (Complex.nonneg_iff.mp
    ((jdPositive_contract hl hu).dotProduct_mulVec_nonneg x)).1
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re, jdGram_pull,
    jdGram_size_sq, jdGram_size_sq] at hv
  have h : jdGramSize (H *ᵥ x) ≤ jdGramSize x :=
    le_of_sq_le_sq (sub_nonneg.mp hv) (jdGram_size_nonneg _)
  rw [Matrix.smul_mulVec]
  change ‖(c:ℂ) • (WithLp.toLp 2 (H *ᵥ x) : EuclideanSpace ℂ I)‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h hc

theorem jdPositive_scale (hp : P.IsHermitian) (he : P*P = P)
    (hs : JdSector P U b) (hb : 1 ≤ b) :
    let T := ((b⁻¹:ℝ):ℂ) • U
    T * P = P ∧ 0 ≤ T ∧ T ≤ 1 ∧
      0 ≤ T - P ∧ T - P ≤ ((b⁻¹:ℝ):ℂ) • (1-P) ∧
      (1-Tᴴ*T).PosSemidef ∧
      ∀ x : I → ℂ, jdGramSize ((T * (1-P)) *ᵥ x) ≤ b⁻¹ * jdGramSize x := by
  intro T
  have hb' : 0 < b := by linarith
  have h0 : 0 ≤ (b⁻¹:ℝ) := by positivity
  have h1 : 0 ≤ (1-b⁻¹:ℝ) := sub_nonneg.mpr (inv_le_one_of_one_le₀ hb)
  have h := jdPositive_proj hp he
  have ht : T * P = P := by
    unfold T
    rw [Matrix.smul_mul, hs.1, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hb'.ne',
      Complex.ofReal_one, one_smul]
  have hd : T - P = ((b⁻¹:ℝ):ℂ) • (U-(b:ℂ) • P) := by
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hb'.ne',
      Complex.ofReal_one, one_smul]
  have hl : 0 ≤ T - P := by
    rw [hd]
    exact ((Matrix.nonneg_iff_posSemidef.mp hs.2.1).smul
      (show 0 ≤ ((b⁻¹:ℝ):ℂ) by exact_mod_cast h0)).nonneg
  have hu : T-P ≤ ((b⁻¹:ℝ):ℂ) • (1-P) := by
    rw [hd]
    apply Matrix.le_iff.mpr
    rw [← smul_sub]
    exact (Matrix.le_iff.mp hs.2.2).smul (by exact_mod_cast h0)
  have hi : ((b⁻¹:ℝ):ℂ) • (1-P) ≤ 1-P := by
    have hh := ((Matrix.le_iff.mp h.2).smul (show 0 ≤ ((1-b⁻¹:ℝ):ℂ) by exact_mod_cast h1)).nonneg
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul] at hh
    exact sub_nonneg.mp hh
  have hl' := h.1.trans (sub_nonneg.mp hl)
  have hu' : T ≤ 1 := (sub_le_sub_iff_right P).mp (hu.trans hi)
  refine ⟨ht, hl', hu', hl, hu, jdPositive_contract hl' hu', fun x => ?_⟩
  rw [Matrix.mul_sub, Matrix.mul_one, ht, hd]
  exact jdPositive_size hs.2.1 (hs.2.2.trans (sub_le_self _ h.1)) h0 x

end QuantumCommon

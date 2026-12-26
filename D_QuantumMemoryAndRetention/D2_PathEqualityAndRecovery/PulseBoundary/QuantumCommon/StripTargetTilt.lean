import QuantumCommon.StripTargetDiscount

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
private theorem strip_gram {M : Matrix (Fin 2) (Fin 2) ℂ} {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ v, waveNorm (M *ᵥ v)^2 ≤ D * waveNorm v ^ 2) :
    Mᴴ * M ≤ (D:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hh : ((D:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨hd,rfl⟩)
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hh.isHermitian.sub (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian)
  intro v
  rw [Matrix.sub_mulVec,dotProduct_sub,sub_nonneg]
  apply Complex.le_def.mpr
  refine ⟨?_,?_⟩
  · rw [Matrix.smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have ht := h v
    rw [waveNorm_inner,waveNorm_inner,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec] at ht
    exact ht
  · exact (Complex.nonneg_iff.mp ((Matrix.posSemidef_conjTranspose_mul_self M).dotProduct_mulVec_nonneg v)).2.symm.trans
      (Complex.nonneg_iff.mp (hh.dotProduct_mulVec_nonneg v)).2

private theorem strip_sq_pair (v : Fin 2 → ℂ) :
    waveNorm v ^ 2 = (v 0).re^2 + (v 1).re^2 + ((v 0).im^2 + (v 1).im^2) := by
  simp only [waveNorm_sq,Fin.sum_univ_two,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

set_option maxHeartbeats 800000 in
theorem strip_band_gate {x y ℓ μ ε : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (hℓ : 0 < ℓ) (hμ : 0 < μ) (hε : 2*μ*ℓ^2 ≤ ε) :
    bandGate x y ℓ (targetRoot y ℓ-ε) μ := by
  apply strip_gram (exp_pos _).le
  intro v
  have h := add_le_add
    (strip_gate_real hx hy hu hℓ hμ hε (v 0).re (v 1).re)
    (strip_gate_real hx hy hu hℓ hμ hε (v 0).im (v 1).im)
  rw [strip_sq_pair,strip_sq_pair]
  simp [targetFilter,targetD,Matrix.diagonal_mul,Matrix.mul_diagonal,spinBits,spinBit,
    Matrix.mulVec,dotProduct,Fin.sum_univ_two, -Complex.ofReal_exp]
  convert h using 1 <;> ring_nf

theorem strip_band_gate_exists {x y ℓ ε : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : x^2+y^2=1) (hℓ : 0 < ℓ) (hε : 0 < ε) :
    ∃ μ : ℝ, 0 < μ ∧ bandGate x y ℓ (targetRoot y ℓ-ε) μ :=
  ⟨ε/(2*ℓ^2),by positivity,strip_band_gate hx hy hu hℓ (by positivity) (by field_simp; exact le_rfl)⟩

end QuantumCommon



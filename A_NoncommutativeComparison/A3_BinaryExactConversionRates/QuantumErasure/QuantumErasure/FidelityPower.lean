import BlockDiagMemory.Basic

/-! Tensor power laws for root fidelity and weighted overlaps. -/
namespace QuantumErasure
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Uniqueness of the positive square root commutes with word tensor powers. -/
theorem sqrt_power (a : Matrix ι ι ℂ) (ha : a.PosSemidef) (n : ℕ) :
    CFC.sqrt (tensorPowerMat a n) = tensorPowerMat (CFC.sqrt a) n := by
  have hs : (CFC.sqrt a).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  apply (CFC.sqrt_eq_iff _ _ (tensorPowerMat_posSemidef ha n).nonneg
    (tensorPowerMat_posSemidef hs n).nonneg).mpr
  rw [tensorPowerMat_mul, CFC.sqrt_mul_sqrt_self a ha.nonneg]

private theorem sandwich_psd (a c : Matrix ι ι ℂ) (hc : c.PosSemidef) :
    (CFC.sqrt a * c * CFC.sqrt a).PosSemidef := by
  have hs : (CFC.sqrt a).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  simpa only [hs.isHermitian.eq] using hc.mul_mul_conjTranspose_same (CFC.sqrt a)

private theorem real_power (z : ℂ) (hz : z.im = 0) (n : ℕ) : (z ^ n).re = z.re ^ n := by
  have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hz]
  calc
    (z ^ n).re = ((z.re : ℂ) ^ n).re := by rw [he]
    _ = z.re ^ n := by rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Multiplicativity holds without full rank, normalization, or commutativity. -/
theorem fidelity_power (X Y : Matrix ι ι ℂ) (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (n : ℕ) :
    rootFidelity (tensorPowerMat X n) (tensorPowerMat Y n) = (rootFidelity X Y)^n := by
  unfold rootFidelity
  rw [sqrt_power X hx, tensorPowerMat_mul, tensorPowerMat_mul,
    sqrt_power _ (sandwich_psd X Y hy), tensorPowerMat_trace]
  apply real_power
  exact posSemidef_trace_im_zero (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))

/-- For positive factors, the trace of their product is real, even when the
product itself need not be Hermitian. -/
theorem weighted_power (a c : Matrix ι ι ℂ) (ha : a.PosSemidef) (hc : c.PosSemidef)
    (n : ℕ) :
    (tensorPowerMat a n * tensorPowerMat c n).trace.re = (a*c).trace.re ^ n := by
  rw [tensorPowerMat_mul, tensorPowerMat_trace]
  apply real_power
  have h : (a * c).trace = (CFC.sqrt a * c * CFC.sqrt a).trace := by
    rw [Matrix.trace_mul_cycle (CFC.sqrt a) c (CFC.sqrt a),
      CFC.sqrt_mul_sqrt_self a ha.nonneg]
  rw [h]
  exact posSemidef_trace_im_zero (sandwich_psd a c hc)

end QuantumErasure

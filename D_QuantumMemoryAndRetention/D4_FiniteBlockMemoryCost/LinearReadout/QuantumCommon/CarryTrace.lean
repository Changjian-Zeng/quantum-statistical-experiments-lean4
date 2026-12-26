import QuantumCommon.Core

/-! Scalar consequences of an ordered channel output with a shared factor. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι ο α : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [Fintype α] [DecidableEq α] {A : Matrix ι ι ℂ} {B : Matrix ο ο ℂ}
  {D : Matrix α α ℂ} {n m : ℕ}

omit [DecidableEq α] in
theorem carry_trace_positive [Nonempty α] (hd : D.PosDef) : 0 < D.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_pos (fun i _ => (Complex.lt_def.mp (hd.diag_pos (i := i))).1)
    Finset.univ_nonempty

/-- The common tensor factor is only required to have positive real trace. -/
theorem carry_trace_cancel
    (Φ : CPTPMap ((Fin n → ι) × α) ((Fin m → ο) × α))
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hd : 0 < D.trace.re)
    (h : Φ.apply (tensorPowerMat A n ⊗ₖ D) ≤ tensorPowerMat B m ⊗ₖ D) :
    A.trace.re ^ n ≤ B.trace.re ^ m := by
  have ht := loewnerLE_trace_re ((loewnerLE_iff_le _ _).mpr h)
  have ea : A.trace = (A.trace.re : ℂ) := Complex.ext rfl (posSemidef_trace_im_zero ha)
  have eb : B.trace = (B.trace.re : ℂ) := Complex.ext rfl (posSemidef_trace_im_zero hb)
  rw [Φ.apply_trace, trace_kronecker, trace_kronecker,
    tensorPowerMat_trace, tensorPowerMat_trace, ea, eb] at ht
  simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at ht
  exact le_of_mul_le_mul_right ht hd

/-- No normalization of the positive definite auxiliary matrix is needed. -/
theorem carry_trace [Nonempty α]
    (Φ : CPTPMap ((Fin n → ι) × α) ((Fin m → ο) × α))
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hd : D.PosDef)
    (h : Φ.apply (tensorPowerMat A n ⊗ₖ D) ≤ tensorPowerMat B m ⊗ₖ D) :
    A.trace.re ^ n ≤ B.trace.re ^ m :=
  carry_trace_cancel Φ ha hb (carry_trace_positive hd) h

/-- A strictly subnormalized row cannot produce extra copies of itself. -/
theorem carry_trace_self [Nonempty α]
    (Φ : CPTPMap ((Fin n → ι) × α) ((Fin m → ι) × α))
    (ha : A.PosSemidef) (hd : D.PosDef) (hp : 0 < A.trace.re) (hl : A.trace.re < 1)
    (h : Φ.apply (tensorPowerMat A n ⊗ₖ D) ≤ tensorPowerMat A m ⊗ₖ D) :
    m ≤ n := by
  by_contra! hnm
  have hs : StrictAnti (fun t : ℕ => A.trace.re ^ t) := by
    apply strictAnti_nat_of_succ_lt
    intro t
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hp t) hl
  exact (not_lt_of_ge (carry_trace Φ ha ha hd h)) (hs hnm)

end QuantumCommon

import QuantumCommon.WaveTestError

/-! Half the absolute spectral sum controls tests on matrices of equal trace. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] [DecidableEq F]
  {Z Y : Matrix F F ℂ} {ε : ℝ}

theorem wave_error_half (hd : (Z - Y).IsHermitian) (ht : Z.trace.re = Y.trace.re)
    (he : (∑ i, |hd.eigenvalues i|) / 2 ≤ ε) : waveError Z Y ε := by
  let U := hd.eigenvectorUnitary.val
  let p := hd.eigenvalues
  let q := fun i => (|p i| + p i) / 2
  let D := fun a : F → ℝ => diagonal (fun i => (a i : ℂ))
  have hu : Uᴴ * U = 1 := hd.eigenvectorUnitary.property.1
  have hs : Z - Y = U * D p * Uᴴ := hd.spectral_theorem
  have tr (a : F → ℝ) : (U * D a * Uᴴ).trace.re = ∑ i, a i := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]
    simp only [D, trace_diagonal, Complex.re_sum, Complex.ofReal_re]
  have hp : ∑ i, p i = 0 := by
    rw [← tr, ← hs, trace_sub, Complex.sub_re, ht, sub_self]
  have hq : (D q).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    exact Complex.nonneg_iff.mpr ⟨div_nonneg (neg_le_iff_add_nonneg.mp (neg_le_abs (p i)))
      (by norm_num), rfl⟩
  have hdiff : (D q - D p).PosSemidef := by
    unfold D
    rw [diagonal_sub, posSemidef_diagonal_iff]
    intro i
    rw [← Complex.ofReal_sub]
    refine Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr ?_, rfl⟩
    unfold q
    linarith [le_abs_self (p i)]
  refine wave_error_of_remainder ⟨U * D q * Uᴴ, hq.mul_mul_conjTranspose_same U, ?_, ?_⟩
  · rw [add_comm Y, ← sub_le_iff_le_add, hs, ← sub_nonneg, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (hdiff.mul_mul_conjTranspose_same U).nonneg
  · rw [tr]
    simp only [q, ← Finset.sum_div, Finset.sum_add_distrib, hp, add_zero]
    exact he

end QuantumCommon

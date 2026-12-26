import QuantumCommon.WaveHalf

/-! Positive remainders for a trace-preserving map. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem spin_error_part (Z W : Matrix X X ℂ) {ε : ℝ}
    (hd : (Z-W).IsHermitian) (ht : Z.trace.re = W.trace.re)
    (he : (∑ i, |hd.eigenvalues i|)/2 ≤ ε) :
    ∃ E : Matrix X X ℂ, E.PosSemidef ∧ E.trace.re ≤ ε ∧ Z ≤ W + E := by
  let U := hd.eigenvectorUnitary.val
  let p := hd.eigenvalues
  let q := fun i => (|p i| + p i) / 2
  let D := fun a : X → ℝ => diagonal (fun i => (a i : ℂ))
  have hu : Uᴴ * U = 1 := hd.eigenvectorUnitary.property.1
  have hs : Z - W = U * D p * Uᴴ := hd.spectral_theorem
  have tr (a : X → ℝ) : (U * D a * Uᴴ).trace.re = ∑ i, a i := by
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
  refine ⟨U * D q * Uᴴ, hq.mul_mul_conjTranspose_same U, ?_, ?_⟩
  swap
  · rw [add_comm W, ← sub_le_iff_le_add, hs, ← sub_nonneg, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (hdiff.mul_mul_conjTranspose_same U).nonneg
  · rw [tr]
    simp only [q, ← Finset.sum_div, Finset.sum_add_distrib, hp, add_zero]
    exact he


theorem spin_error_push (Φ : CPTPMap X Y) (Z W : Matrix X X ℂ) {ε : ℝ}
    (hd : (Z-W).IsHermitian) (ht : Z.trace.re = W.trace.re)
    (he : (∑ i, |hd.eigenvalues i|)/2 ≤ ε) :
    ∃ F : Matrix Y Y ℂ, F.PosSemidef ∧ F.trace.re ≤ ε ∧ Φ.apply Z ≤ Φ.apply W + F := by
  obtain ⟨E, hp, htr, hu⟩ := spin_error_part Z W hd ht he
  refine ⟨Φ.apply E, Φ.apply_posSemidef hp, by rwa [Φ.apply_trace], ?_⟩
  rw [← Φ.apply_add, ← sub_nonneg, ← Φ.apply_sub]
  exact (Φ.apply_posSemidef (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hu))).nonneg

end QuantumCommon

import QuantumCommon.SpinErrorPush

/-! Trace distance from a positive remainder and contraction under channels. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem spin_half_of_part (Z W : Matrix X X ℂ) {ε : ℝ}
    (hd : (Z-W).IsHermitian) (ht : Z.trace.re = W.trace.re)
    (h : ∃ E : Matrix X X ℂ, E.PosSemidef ∧ E.trace.re ≤ ε ∧ Z ≤ W + E) :
    (∑ i, |hd.eigenvalues i|)/2 ≤ ε := by
  obtain ⟨E,hE,htr,hw⟩ := h
  let U := hd.eigenvectorUnitary.val
  let p := hd.eigenvalues
  let D := diagonal (fun i => (p i : ℂ))
  let q := fun i => ((Uᴴ * E * U) i i).re
  have hu : Uᴴ * U = 1 := hd.eigenvectorUnitary.property.1
  have hv : U * Uᴴ = 1 := hd.eigenvectorUnitary.property.2
  have hs : Z - W = U * D * Uᴴ := hd.spectral_theorem
  have hp : ∑ i, p i = 0 := by
    have hz : (Z-W).trace.re = 0 := by rw [trace_sub, Complex.sub_re, ht, sub_self]
    rw [hs, trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul] at hz
    simpa only [D, trace_diagonal, Complex.re_sum, Complex.ofReal_re] using hz
  have hq : ∑ i, q i = E.trace.re := by
    have he : (Uᴴ * E * U).trace = E.trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hv, Matrix.one_mul]
    simp only [q, ← Complex.re_sum]
    exact congrArg Complex.re he
  rw [add_comm W, ← sub_le_iff_le_add] at hw
  have h₀ := hE.conjTranspose_mul_mul_same U
  have h₁ := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hw)).conjTranspose_mul_mul_same U
  have heq : Uᴴ * (Z-W) * U = D := by
    rw [hs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul,
      Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, heq] at h₁
  have hsum : ∑ i, (|p i| + p i)/2 ≤ ∑ i, q i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ q i := (Complex.nonneg_iff.mp (h₀.diag_nonneg (i := i))).1
    have h1 : 0 ≤ q i - p i := by
      simpa only [D, Matrix.sub_apply, diagonal_apply_eq, Complex.sub_re, Complex.ofReal_re, q]
        using (Complex.nonneg_iff.mp (h₁.diag_nonneg (i := i))).1
    rcases le_total 0 (p i) with hi | hi
    · rw [abs_of_nonneg hi]
      linarith
    · rw [abs_of_nonpos hi]
      linarith
  rw [← Finset.sum_div, Finset.sum_add_distrib, hp, add_zero, hq] at hsum
  exact hsum.trans htr

theorem spin_error_contract (Φ : CPTPMap X Y) (Z W : Matrix X X ℂ) {ε : ℝ}
    (hd : (Z-W).IsHermitian) (ht : Z.trace.re = W.trace.re)
    (he : (∑ i, |hd.eigenvalues i|)/2 ≤ ε) :
    ∃ hd' : (Φ.apply Z - Φ.apply W).IsHermitian, (∑ i, |hd'.eigenvalues i|)/2 ≤ ε := by
  have hd' : (Φ.apply Z - Φ.apply W).IsHermitian := by
    rw [← Φ.apply_sub]
    exact Φ.apply_isHermitian hd
  exact ⟨hd', spin_half_of_part _ _ hd' (by rwa [Φ.apply_trace, Φ.apply_trace])
    (spin_error_push Φ Z W hd ht he)⟩

theorem spin_half_contract (Φ : CPTPMap X Y) (Z W : Matrix X X ℂ)
    (hd : (Z-W).IsHermitian) (ht : Z.trace.re = W.trace.re)
    (hd' : (Φ.apply Z - Φ.apply W).IsHermitian) :
    (∑ i, |hd'.eigenvalues i|)/2 ≤ (∑ i, |hd.eigenvalues i|)/2 := by
  obtain ⟨_,h⟩ := spin_error_contract Φ Z W hd ht le_rfl
  exact h

end QuantumCommon

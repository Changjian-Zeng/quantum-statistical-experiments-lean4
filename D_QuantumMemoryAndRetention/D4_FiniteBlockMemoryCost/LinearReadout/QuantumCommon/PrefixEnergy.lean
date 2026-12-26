import QuantumCommon.SignedTest

/-! Energies of a vector orthogonal to an initial part of a frame. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] {d : ℕ}

def prefixEnergy (x : Fin d → F → ℂ) (p : Fin d → ℝ) (w : F → ℂ) : ℝ :=
  ∑ i, p i * ‖star w ⬝ᵥ x i‖ ^ 2

private theorem energy_pair (w v : F → ℂ) :
    (vecProj w * vecProj v).trace.re = ‖star w ⬝ᵥ v‖ ^ 2 := by
  have h : vecProj w *ᵥ v = (star w ⬝ᵥ v) • w := by
    rw [vecProj, Matrix.vecMulVec_mulVec]
    ext j
    exact mul_comm _ _
  have ht : (vecProj w * vecProj v).trace = star v ⬝ᵥ (vecProj w *ᵥ v) := by
    rw [vecProj, vecProj, Matrix.mul_vecMulVec]
    simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, dotProduct, mul_comm]
  rw [ht, h, dotProduct_smul, smul_eq_mul, Matrix.star_dotProduct v w, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem prefix_energy_trace (x : Fin d → F → ℂ) (p : Fin d → ℝ) (w : F → ℂ) :
    (vecProj w * (∑ i, (p i : ℂ) • vecProj (x i))).trace.re = prefixEnergy x p w := by
  simp only [prefixEnergy, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
    smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, energy_pair]

variable [DecidableEq F]

theorem prefix_energy (x : Fin d → F → ℂ) (p : Fin d → ℝ) (w : F → ℂ)
    (hx : ∑ i, vecProj (x i) = 1) (hp : ∀ i, 0 ≤ p i) (hd : Antitone p)
    (hw : ∑ t, ‖w t‖ ^ 2 ≤ 1) (i : Fin d) (hz : ∀ l, l < i → star w ⬝ᵥ x l = 0) :
    prefixEnergy x p w ≤ p i := by
  have hs : (∑ l, ‖star w ⬝ᵥ x l‖ ^ 2) ≤ 1 := by
    simp_rw [← energy_pair]
    rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, hx, Matrix.mul_one,
      vecProj_trace, ← Complex.ofReal_sum, Complex.ofReal_re]
    exact hw
  calc
    _ ≤ ∑ l, p i * ‖star w ⬝ᵥ x l‖ ^ 2 := by
      refine Finset.sum_le_sum fun l _ => ?_
      rcases lt_or_ge l i with h | h
      · simp [hz l h]
      · exact mul_le_mul_of_nonneg_right (hd h) (sq_nonneg _)
    _ ≤ p i := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (hp i) hs

theorem prefix_vec_bound {I : Type} [Fintype I] (w : I → F → ℂ)
    (h : ∑ i, vecProj (w i) ≤ 1) (i : I) : ∑ t, ‖w i t‖ ^ 2 ≤ 1 := by
  have hi : vecProj (w i) ≤ 1 := le_trans
    (Finset.single_le_sum (f := fun j => vecProj (w j))
      (fun j _ => (vecProj_posSemidef _).nonneg) (Finset.mem_univ i)) h
  have hs := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hi)
  have ht := (Complex.le_def.mp (positive_trace_product (vecProj_posSemidef (w i)) hs).1).1
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, Complex.zero_re,
    energy_pair, vecProj_trace, ← Complex.ofReal_sum, Complex.ofReal_re,
    star_dotProduct_self_eq_sum_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs] at ht
  nlinarith only [ht]

end QuantumCommon

import QuantumCommon.PairData
import QuantumCommon.PrefixProject

/-! An aggregate overlap estimate from a single binary grouping of the readout. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F I : Type} [Fintype F] [DecidableEq F] [Fintype I] {d : ℕ}
    {E : Matrix F F ℂ}

private theorem adaptive_square (he : E.PosSemidef) (hd : (1 - E).PosSemidef) :
    (E - E * E).PosSemidef := by
  have h := (hd.conjTranspose_mul_mul_same E).add (he.conjTranspose_mul_mul_same (1-E))
  rw [he.isHermitian.eq, hd.isHermitian.eq] at h
  convert h using 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

private theorem adaptive_row (y : Fin d → F → ℂ) (hy : ∑ j, vecProj (y j) = 1)
    (he : E.PosSemidef) (hd : (1 - E).PosSemidef) (x : F → ℂ) :
    ∑ j, ‖star (E *ᵥ x) ⬝ᵥ y j‖ ^ 2 ≤ (E * vecProj x).trace.re := by
  have h : 0 ≤ (star x ⬝ᵥ ((E - E * E) *ᵥ x)).re :=
    (adaptive_square he hd).re_dotProduct_nonneg x
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, dotProduct_sub, Complex.sub_re,
    prefix_move he.isHermitian x (E *ᵥ x)] at h
  have he' : ((∑ j, ‖star (E *ᵥ x) ⬝ᵥ y j‖ ^ 2 : ℝ) : ℂ) =
      star (E *ᵥ x) ⬝ᵥ (E *ᵥ x) := by
    rw [Complex.ofReal_sum]
    simp_rw [← dotProduct_vecProj_mulVec]
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, hy, Matrix.one_mulVec]
  rw [← he', Complex.ofReal_re] at h
  rw [prefix_eval]
  exact sub_nonneg.mp h

private theorem adaptive_rows (x y : Fin d → F → ℂ) (p : Fin d → ℝ)
    (hy : ∑ j, vecProj (y j) = 1) (hp : ∀ i, 0 ≤ p i)
    (he : E.PosSemidef) (hd : (1 - E).PosSemidef) :
    ∑ i, ∑ j, p i * ‖star (E *ᵥ x i) ⬝ᵥ y j‖ ^ 2 ≤
      (E * spectralState x p).trace.re := by
  simp only [spectralState, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
    smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (adaptive_row y hy he hd _) (hp i)

private theorem adaptive_pair (x y : F → ℂ) (he : E.PosSemidef)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    min p q * ‖star x ⬝ᵥ y‖ ^ 2 ≤
      2 * (p * ‖star (E *ᵥ x) ⬝ᵥ y‖ ^ 2 + q * ‖star ((1-E) *ᵥ y) ⬝ᵥ x‖ ^ 2) := by
  have hn : ‖star x ⬝ᵥ y‖ ≤
      ‖star (E *ᵥ x) ⬝ᵥ y‖ + ‖star ((1-E) *ᵥ y) ⬝ᵥ x‖ := by
    rw [← prefix_move he.isHermitian, Matrix.star_dotProduct ((1-E) *ᵥ y) x, norm_star]
    apply le_trans _ (norm_add_le _ _)
    rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  have h : ‖star x ⬝ᵥ y‖ ^ 2 ≤
      2 * (‖star (E *ᵥ x) ⬝ᵥ y‖ ^ 2 + ‖star ((1-E) *ᵥ y) ⬝ᵥ x‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    nlinarith only [sq_nonneg (‖star (E *ᵥ x) ⬝ᵥ y‖ - ‖star ((1-E) *ᵥ y) ⬝ᵥ x‖)]
  refine (mul_le_mul_of_nonneg_left h (le_min hp hq)).trans ?_
  rw [mul_left_comm, mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) (by norm_num)

theorem adaptive_test (x y : Fin d → F → ℂ) (p q : Fin d → ℝ)
    (hx : ∑ i, vecProj (x i) = 1) (hy : ∑ j, vecProj (y j) = 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (M : I → Matrix F F ℂ) (hm : ∀ i, (M i).PosSemidef) (hs : ∑ i, M i = 1)
    (u : ℝ) (hu : 0 ≤ u) :
    ∑ i, ∑ j, min (p i) (u * q j) * ‖star (x i) ⬝ᵥ y j‖ ^ 2 ≤
      2 * readoutRisk (testRow M (spectralState x p)) (testRow M (spectralState y q)) u := by
  obtain ⟨E,he,hle,hr⟩ := test_binary M hm hs (spectralState x p) (spectralState y q) u
  have hd := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)
  have h₁ := adaptive_rows x y p hy hp he hd
  have h₂ := adaptive_rows y x q hx hq hd (by rw [sub_sub_cancel]; exact he)
  rw [hr]
  refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ =>
    adaptive_pair (x i) (y j) he (hp i) (mul_nonneg hu (hq j)))) ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  simp only [← Finset.mul_sum] at h₁
  rw [Finset.sum_comm] at h₂
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hu)) (by norm_num)

end QuantumCommon

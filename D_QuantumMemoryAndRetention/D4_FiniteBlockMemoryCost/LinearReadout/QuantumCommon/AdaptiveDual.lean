import QuantumCommon.PairData
import QuantumCommon.PrefixProject

/-! One-sided and simultaneous overlap estimates for two bounded frames. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F I : Type} [Fintype F] [DecidableEq F] [Fintype I] {d : ℕ}
    {P Q E : Matrix F F ℂ}

private theorem bounded_square (he : E.PosSemidef) (hle : E ≤ 1) :
    (E - E * E).PosSemidef := by
  have hd := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)
  have h := (hd.conjTranspose_mul_mul_same E).add (he.conjTranspose_mul_mul_same (1-E))
  rw [he.isHermitian.eq, hd.isHermitian.eq] at h
  convert h using 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

theorem adaptive_dual_trace (x : Fin d → F → ℂ) (p : Fin d → ℝ)
    (hP : spectralState x p ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • P) (he : E.PosSemidef) :
    ∑ i, p i * (E * vecProj (x i)).trace.re ≤ (32/31 : ℝ)^2 * (E * P).trace.re := by
  have h := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hP)
  have ht : 0 ≤ (E * ((((32/31 : ℝ)^2 : ℝ) : ℂ) • P - spectralState x p)).trace.re :=
    (Complex.le_def.mp (positive_trace_product he h).1).1
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at ht
  simpa only [spectralState, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
    smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using sub_nonneg.mp ht

private theorem bounded_row (y : Fin d → F → ℂ) (x : F → ℂ)
    (hy : ∑ j, vecProj (y j) ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • (1 : Matrix F F ℂ))
    (he : E.PosSemidef) (hle : E ≤ 1) :
    ∑ j, ‖star x ⬝ᵥ (E *ᵥ y j)‖ ^ 2 ≤ (32/31 : ℝ)^2 * (E * vecProj x).trace.re := by
  let v := E *ᵥ x
  let A := ∑ j, vecProj (y j)
  let c := (32/31 : ℝ)^2
  have h : 0 ≤ (star v ⬝ᵥ (((c : ℂ) • (1 : Matrix F F ℂ) - A) *ᵥ v)).re :=
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hy)).re_dotProduct_nonneg _
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h
  have ht : 0 ≤ (star x ⬝ᵥ ((E - E * E) *ᵥ x)).re :=
    (bounded_square he hle).re_dotProduct_nonneg x
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, dotProduct_sub, Complex.sub_re,
    prefix_move he.isHermitian x (E *ᵥ x)] at ht
  have ha : (star v ⬝ᵥ (A *ᵥ v)).re = ∑ j, ‖star x ⬝ᵥ (E *ᵥ y j)‖ ^ 2 := by
    unfold A v
    simp only [Matrix.sum_mulVec, dotProduct_sum, dotProduct_vecProj_mulVec,
      Complex.re_sum, Complex.ofReal_re, prefix_move he.isHermitian]
  rw [← ha, prefix_eval]
  exact (sub_nonneg.mp h).trans (mul_le_mul_of_nonneg_left (sub_nonneg.mp ht) (sq_nonneg _))

theorem adaptive_dual_left (x y : Fin d → F → ℂ) (p : Fin d → ℝ)
    (hy : ∑ j, vecProj (y j) ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • (1 : Matrix F F ℂ))
    (hP : spectralState x p ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • P)
    (hp : ∀ i, 0 ≤ p i) (he : E.PosSemidef) (hle : E ≤ 1) :
    ∑ i, ∑ j, p i * ‖star (x i) ⬝ᵥ (E *ᵥ y j)‖ ^ 2 ≤ 2 * (E * P).trace.re := by
  have ht := adaptive_dual_trace x p hP he
  have h0 : 0 ≤ (E * P).trace.re := by
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < (32/31 : ℝ)^2)
    exact (Finset.sum_nonneg (fun i _ => mul_nonneg (hp i)
      (Complex.le_def.mp (positive_trace_product he (vecProj_posSemidef (x i))).1).1)).trans ht
  calc
    _ ≤ ∑ i, (32/31 : ℝ)^2 * (p i * (E * vecProj (x i)).trace.re) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bounded_row y (x i) hy he hle) (hp i)
    _ ≤ 2 * (E * P).trace.re := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) h0

theorem adaptive_dual_right (x y : Fin d → F → ℂ) (q : Fin d → ℝ)
    (hx : ∑ i, vecProj (x i) ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • (1 : Matrix F F ℂ))
    (hQ : spectralState y q ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • Q)
    (hq : ∀ j, 0 ≤ q j) (he : E.PosSemidef) (hle : E ≤ 1) :
    ∑ i, ∑ j, q j * ‖star (x i) ⬝ᵥ (E *ᵥ y j)‖ ^ 2 ≤ 2 * (E * Q).trace.re := by
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq ?_) (adaptive_dual_left y x q hx hQ hq he hle)
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [herm_dotProduct_mulVec_symm he.isHermitian (x i) (y j), norm_star]

private theorem bounded_pair (x y : F → ℂ) (E : Matrix F F ℂ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    min p q * ‖star x ⬝ᵥ y‖ ^ 2 ≤
      2 * (p * ‖star x ⬝ᵥ (E *ᵥ y)‖ ^ 2 + q * ‖star x ⬝ᵥ ((1-E) *ᵥ y)‖ ^ 2) := by
  have hn : ‖star x ⬝ᵥ y‖ ≤
      ‖star x ⬝ᵥ (E *ᵥ y)‖ + ‖star x ⬝ᵥ ((1-E) *ᵥ y)‖ := by
    apply le_trans _ (norm_add_le _ _)
    rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  have h : ‖star x ⬝ᵥ y‖ ^ 2 ≤
      2 * (‖star x ⬝ᵥ (E *ᵥ y)‖ ^ 2 + ‖star x ⬝ᵥ ((1-E) *ᵥ y)‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    nlinarith only [sq_nonneg (‖star x ⬝ᵥ (E *ᵥ y)‖ - ‖star x ⬝ᵥ ((1-E) *ᵥ y)‖)]
  refine (mul_le_mul_of_nonneg_left h (le_min hp hq)).trans ?_
  rw [mul_left_comm, mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) (by norm_num)

theorem adaptive_dual (x y : Fin d → F → ℂ) (p q : Fin d → ℝ)
    (hx : ∑ i, vecProj (x i) ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • (1 : Matrix F F ℂ))
    (hy : ∑ j, vecProj (y j) ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • (1 : Matrix F F ℂ))
    (hP : spectralState x p ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • P)
    (hQ : spectralState y q ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • Q)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (M : I → Matrix F F ℂ) (hm : ∀ i, (M i).PosSemidef) (hs : ∑ i, M i = 1)
    (u : ℝ) (hu : 0 ≤ u) :
    ∑ i, ∑ j, min (p i) (u * q j) * ‖star (x i) ⬝ᵥ y j‖ ^ 2 ≤
      4 * readoutRisk (testRow M P) (testRow M Q) u := by
  obtain ⟨Z,hz,hle,hr⟩ := test_binary M hm hs P Q u
  have hd := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)
  have h₁ := adaptive_dual_left x y p hy hP hp hz hle
  have h₂ := adaptive_dual_right x y q hx hQ hq hd (sub_le_self _ hz.nonneg)
  rw [hr]
  refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ =>
    bounded_pair (x i) (y j) Z (hp i) (mul_nonneg hu (hq j)))) ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  simp only [← Finset.mul_sum] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hu]

end QuantumCommon

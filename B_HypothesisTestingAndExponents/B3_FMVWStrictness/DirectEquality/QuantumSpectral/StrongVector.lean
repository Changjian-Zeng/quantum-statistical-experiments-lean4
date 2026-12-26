import QuantumSpectral.PhaseExampleGrid

/-! Bounding a positive quadratic form on a linear combination of vectors. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {d k : ℕ}

private def asColumn (v : Fin d → ℂ) : Matrix (Fin d) (Fin 1) ℂ :=
  Matrix.of fun i _ => v i

private theorem column_gram (v : Fin d → ℂ) :
    asColumn v * (asColumn v)ᴴ = vecMulVec v (star v) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_one, conjTranspose_apply, asColumn,
    of_apply, vecMulVec_apply, Pi.star_apply]

private theorem gram_scale (v : Fin d → ℂ) (c : ℂ) (t : ℝ) (A : Space d) :
    expectation ((t • c • asColumn v) * (t • c • asColumn v)ᴴ) A =
      (t * ‖c‖)^2 * expectation (vecMulVec v (star v)) A := by
  rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, column_gram,
    RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [expectation, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul,
    Complex.smul_re, smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, expectation, mul_pow, pow_two t, mul_assoc (t*t)]

theorem vector_expectation_bound {v : Fin d → ℂ} {u : Fin k → Fin d → ℂ}
    {c : Fin k → ℂ} {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C)
    (he : v = ∑ i, c i • u i) {A : Space d} (ha : A.PosSemidef)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, expectation (vecMulVec (u i) (star (u i))) A ≤ b) :
    expectation (vecMulVec v (star v)) A ≤ ((k:ℝ)*C)^2*b := by
  by_cases hk : k = 0
  · subst k
    rw [he]
    simp [expectation]
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  let w (_ : Fin k) := (k:ℝ)⁻¹
  have hw : Prior w := by
    refine ⟨fun _ => (inv_pos.mpr kp).le, ?_⟩
    unfold w
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ kp.ne']
  let U (i : Fin k) := (k:ℝ) • c i • asColumn (u i)
  have avg : ∑ i, w i • U i = asColumn v := by
    simp only [w, U, inv_smul_smul₀ kp.ne']
    rw [he]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, asColumn, of_apply,
      Finset.sum_apply, Pi.smul_apply]
  have dom := jensen_matrix w hw U (asColumn v) avg
  rw [column_gram] at dom
  have le := trace_pair (Matrix.le_iff.mp dom) ha
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, sub_nonneg] at le
  refine le.trans ?_
  change expectation (∑ i, w i • (U i * (U i)ᴴ)) A ≤ _
  rw [expectation_weighted]
  calc
    _ ≤ ∑ i, w i * (((k:ℝ)*C)^2*b) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw.1 i)
      unfold U
      rw [gram_scale]
      refine (mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by
          rw [abs_of_nonneg (mul_nonneg kp.le (norm_nonneg _)),
            abs_of_nonneg (mul_nonneg kp.le hC)]
          exact mul_le_mul_of_nonneg_left (hc i) kp.le)) hb
    _ = _ := by rw [← Finset.sum_mul, hw.2, one_mul]

end QuantumSpectral

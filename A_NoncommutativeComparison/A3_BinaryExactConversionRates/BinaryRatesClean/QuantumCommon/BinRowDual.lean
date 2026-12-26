import QuantumCommon.BinRow

/-! Assembly in the common congruence frame of two positive multipliers. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Finset
open scoped ComplexOrder
set_option maxHeartbeats 900000

variable {H G W : Type} [Fintype H] [Fintype G] [Fintype W]
  [DecidableEq H] [DecidableEq G] [DecidableEq W]
  {A : Matrix H H ℂ} {B : Matrix G G ℂ}
  {J : Matrix H W ℂ} {V : Matrix G W ℂ}

omit [DecidableEq H] [DecidableEq W] [Fintype W] in
/-- Each output row can be prescribed independently after an invertible
    change of frame. The common interpolation constraint is preserved. -/
theorem binRow_paste {R : Matrix G G ℂ} (hr : IsUnit R)
    (L : G → Matrix G H ℂ) (hl : ∀ i, L i * J = V) :
    ∃ K : Matrix G H ℂ, K * J = V ∧ ∀ i j, (R * K) i j = (R * L i) i j := by
  let M : Matrix G H ℂ := Matrix.of fun i j => (R * L i) i j
  have hm : M * J = R * V := by
    ext i j
    change (R * L i * J) i j = _
    rw [Matrix.mul_assoc, hl]
  have hdet := R.isUnit_iff_isUnit_det.mp hr
  refine ⟨R⁻¹ * M, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mul]
  · rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    exact fun _ _ => rfl

omit [DecidableEq H] [DecidableEq G] in
lemma binRow_match {K L : Matrix G H ℂ} {R : Matrix G G ℂ} {i : G}
    (he : ∀ j, (R * K) i j = (R * L) i j) (T : Matrix H H ℂ) :
    (R * (K * T * Kᴴ) * Rᴴ) i i = (R * (L * T * Lᴴ) * Rᴴ) i i := by
  have hf (M : Matrix G H ℂ) : R * (M * T * Mᴴ) * Rᴴ = R * M * T * (R * M)ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [hf, hf]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  rw [conjTranspose_apply, conjTranspose_apply, he]
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact sum_congr rfl fun j _ => by rw [he]

lemma binRow_trace (R X : Matrix G G ℂ) (a : G → ℝ) :
    (Rᴴ * realDiag a * R * X).trace.re =
      ∑ i, ((R * X * Rᴴ) i i).re * a i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, realDiag, mul_diagonal, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

lemma binRow_diagonal {K : Matrix G H ℂ} {a b : ℝ}
    (he : (a • (1 : Matrix G G ℂ) + b • B -
        K * (a • (1 : Matrix H H ℂ) + b • A) * Kᴴ).PosSemidef)
    (R : Matrix G G ℂ) (i : G) :
    ((R * (K * Kᴴ) * Rᴴ) i i).re * a + ((R * (K * A * Kᴴ) * Rᴴ) i i).re * b ≤
      ((R * (1 : Matrix G G ℂ) * Rᴴ) i i).re * a + ((R * B * Rᴴ) i i).re * b := by
  have hv := (Complex.nonneg_iff.mp
    ((he.mul_mul_conjTranspose_same R).diag_nonneg (i := i))).1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul,
    sub_nonneg] at hv
  rw [Matrix.mul_one]
  linarith only [hv]

/-- In a fixed invertible frame only the displayed finite set of
    resolvent comparisons is required. -/
theorem binRow_frame (hA : A.PosSemidef) (hB : B.PosSemidef) (hJ : Jᴴ * J = 1)
    {R : Matrix G G ℂ} (hr : IsUnit R) {a b : G → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (h : ∀ i, (Jᴴ * (A + (a i / b i) • (1 : Matrix H H ℂ))⁻¹ * J -
      Vᴴ * (B + (a i / b i) • (1 : Matrix G G ℂ))⁻¹ * V).PosSemidef) :
    ∃ K : Matrix G H ℂ, K * J = V ∧
      (Rᴴ * realDiag a * R * (K * Kᴴ)).trace.re +
      (Rᴴ * realDiag b * R * (K * A * Kᴴ)).trace.re ≤
      (Rᴴ * realDiag a * R).trace.re + (Rᴴ * realDiag b * R * B).trace.re := by
  choose L hl he using fun i => binRow_weighted hA hB hJ (ha i) (hb i) (h i)
  obtain ⟨K, hk, hm⟩ := binRow_paste hr L hl
  refine ⟨K, hk, ?_⟩
  have ht := binRow_trace R 1 a
  rw [Matrix.mul_one] at ht
  rw [binRow_trace, binRow_trace, ht, binRow_trace, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h₁ := binRow_match (hm i) (1 : Matrix H H ℂ)
  simp only [Matrix.mul_one] at h₁
  rw [h₁, binRow_match (hm i) A]
  exact binRow_diagonal (he i) R i

/-- One interpolant per pair of strictly positive output multipliers. -/
theorem binRow_dual (hA : A.PosSemidef) (hB : B.PosSemidef) (hJ : Jᴴ * J = 1)
    (h : ∀ t : ℝ, 0 < t → (Jᴴ * (A + t • (1 : Matrix H H ℂ))⁻¹ * J -
      Vᴴ * (B + t • (1 : Matrix G G ℂ))⁻¹ * V).PosSemidef)
    {P Q : Matrix G G ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    ∃ K : Matrix G H ℂ, K * J = V ∧
      (P * (K * Kᴴ)).trace.re + (Q * (K * A * Kᴴ)).trace.re ≤
      P.trace.re + (Q * B).trace.re := by
  obtain ⟨U, d, hu, hd, hp, hq⟩ := exists_congruence_pair hP hQ
  have hr : IsUnit Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hu.star
  have he := binRow_frame hA hB hJ hr (a := fun _ => 1) (fun _ => zero_lt_one) hd
    (fun i => h _ (div_pos zero_lt_one (hd i)))
  have e : realDiag (fun _ : G => 1) = 1 := by simp [realDiag]
  rw [conjTranspose_conjTranspose, e, Matrix.mul_one, ← hp] at he
  rw [hq]
  exact he

end QuantumCommon

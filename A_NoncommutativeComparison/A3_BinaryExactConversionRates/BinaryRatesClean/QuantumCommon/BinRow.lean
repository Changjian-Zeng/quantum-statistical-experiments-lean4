import CircleRigidity

/-! Interpolation for one positive pencil and its exact weighted minimum. -/
noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 900000

variable {H G W : Type} [Fintype H] [Fintype G] [Fintype W]
  [DecidableEq H] [DecidableEq G] [DecidableEq W]
  {A : Matrix H H ℂ} {B : Matrix G G ℂ}
  {J : Matrix H W ℂ} {V : Matrix G W ℂ}

omit [DecidableEq H] in
lemma binRow_compress (hA : A.PosDef) (hJ : Jᴴ * J = 1) :
    (Jᴴ * A * J).PosDef := by
  have hinj : Function.Injective J.mulVec := by
    intro x y he
    simpa only [mulVec_mulVec, hJ, one_mulVec] using congrArg Jᴴ.mulVec he
  exact hA.conjTranspose_mul_mul_same hinj

omit [DecidableEq W] in
/-- Completing the square in the output space. -/
lemma binRow_schur {M : Matrix W W ℂ} (hB : B.PosDef)
    (h : (M - Vᴴ * B⁻¹ * V).PosSemidef)
    (R : Matrix G W ℂ) (hr : R * M = V) :
    (B - R * Vᴴ).PosSemidef := by
  have hb := B.isUnit_iff_isUnit_det.mp hB.isUnit
  have he : (B - R * Vᴴ) * B⁻¹ * (B - R * Vᴴ)ᴴ +
      R * (M - Vᴴ * B⁻¹ * V) * Rᴴ = B - R * Vᴴ := by
    rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ hb, conjTranspose_sub,
      hB.1.eq, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub R, hr, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc _ B⁻¹ B, Matrix.nonsing_inv_mul _ hb, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    abel
  rw [← he]
  exact (hB.inv.posSemidef.mul_mul_conjTranspose_same _).add
    (h.mul_mul_conjTranspose_same _)

omit [Fintype G] [DecidableEq G] in
/-- Normal equations for the interpolant. -/
theorem binRow_normal (hA : A.PosDef) (hJ : Jᴴ * J = 1) (V : Matrix G W ℂ) :
    ∃ (R : Matrix G W ℂ) (K : Matrix G H ℂ),
      R * (Jᴴ * A⁻¹ * J) = V ∧ K * J = V ∧ K * A = R * Jᴴ := by
  let M := Jᴴ * A⁻¹ * J
  let R := V * M⁻¹
  have hm : M.PosDef := binRow_compress hA.inv hJ
  have hr : R * M = V := by
    unfold R
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (M.isUnit_iff_isUnit_det.mp hm.isUnit),
      Matrix.mul_one]
  refine ⟨R, R * Jᴴ * A⁻¹, hr, ?_, ?_⟩
  · simpa only [M, Matrix.mul_assoc] using hr
  · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp hA.isUnit),
      Matrix.mul_one]

omit [DecidableEq H] [DecidableEq G] [Fintype G] [DecidableEq W] in
/-- Every other interpolant has a positive semidefinite excess cost. -/
lemma binRow_excess (hA : A.PosSemidef) {R : Matrix G W ℂ}
    {K L : Matrix G H ℂ} (hk : K * J = V) (hl : L * J = V) (he : K * A = R * Jᴴ) :
    (L * A * Lᴴ - K * A * Kᴴ).PosSemidef := by
  have he' : A * Kᴴ = J * Rᴴ := by
    simpa only [conjTranspose_mul, hA.1.eq, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose he
  have h₁ : (L - K) * A * Kᴴ = 0 := by
    rw [Matrix.mul_assoc, he', ← Matrix.mul_assoc, Matrix.sub_mul, hl, hk, sub_self,
      Matrix.zero_mul]
  have h₂ : K * A * (L - K)ᴴ = 0 := by
    rw [he, Matrix.mul_assoc, ← conjTranspose_mul, Matrix.sub_mul, hl, hk, sub_self,
      conjTranspose_zero, Matrix.mul_zero]
  rw [conjTranspose_sub, Matrix.mul_sub] at h₂
  have h₃ := hA.mul_mul_conjTranspose_same (L - K)
  rw [conjTranspose_sub, Matrix.mul_sub, h₁, sub_zero, Matrix.sub_mul,
    Matrix.sub_mul, sub_eq_zero.mp h₂] at h₃
  exact h₃

theorem binRow_minimum (hA : A.PosDef) (hB : B.PosDef) (hJ : Jᴴ * J = 1)
    (h : (Jᴴ * A⁻¹ * J - Vᴴ * B⁻¹ * V).PosSemidef) :
    ∃ K : Matrix G H ℂ, K * J = V ∧ (B - K * A * Kᴴ).PosSemidef ∧
      ∀ L : Matrix G H ℂ, L * J = V → (L * A * Lᴴ - K * A * Kᴴ).PosSemidef := by
  obtain ⟨R, K, hr, hk, he⟩ := binRow_normal hA hJ V
  refine ⟨K, hk, ?_, fun _ hl => binRow_excess hA.posSemidef hk hl he⟩
  rw [he, Matrix.mul_assoc, ← conjTranspose_mul, hk]
  exact binRow_schur hB h R hr

theorem binRow_core (hA : A.PosDef) (hB : B.PosDef) (hJ : Jᴴ * J = 1)
    (h : (Jᴴ * A⁻¹ * J - Vᴴ * B⁻¹ * V).PosSemidef) :
    ∃ K : Matrix G H ℂ, K * J = V ∧ (B - K * A * Kᴴ).PosSemidef := by
  obtain ⟨K, hk, he, _⟩ := binRow_minimum hA hB hJ h
  exact ⟨K, hk, he⟩

omit [Fintype H] in
lemma binRow_shift (hA : A.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (A + t • (1 : Matrix H H ℂ)).PosDef := by
  rw [add_comm]
  exact (PosDef.one.smul ht).add_posSemidef hA

/-- Only the single resolvent at the ratio of the two costs is used. -/
theorem binRow_weighted (hA : A.PosSemidef) (hB : B.PosSemidef) (hJ : Jᴴ * J = 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (Jᴴ * (A + (a/b) • (1 : Matrix H H ℂ))⁻¹ * J -
      Vᴴ * (B + (a/b) • (1 : Matrix G G ℂ))⁻¹ * V).PosSemidef) :
    ∃ K : Matrix G H ℂ, K * J = V ∧
      (a • (1 : Matrix G G ℂ) + b • B -
        K * (a • (1 : Matrix H H ℂ) + b • A) * Kᴴ).PosSemidef := by
  obtain ⟨K, hk, he⟩ := binRow_core (binRow_shift hA (div_pos ha hb))
    (binRow_shift hB (div_pos ha hb)) hJ h
  refine ⟨K, hk, ?_⟩
  have hm := he.smul hb.le
  rw [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hb.ne', ← Matrix.smul_mul,
    ← Matrix.mul_smul, smul_add, smul_smul, mul_div_cancel₀ _ hb.ne', add_comm,
    add_comm (b • A)] at hm
  exact hm


/-- Reverse the pencil inequality by completing a square on the input. -/
theorem binRow_reverse (hA : A.PosDef) (hB : B.PosDef) {K : Matrix G H ℂ}
    (hk : (B - K * A * Kᴴ).PosSemidef) :
    (A⁻¹ - Kᴴ * B⁻¹ * K).PosSemidef := by
  let T := B⁻¹ * K
  have ht : B * T = K := by
    unfold T
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (B.isUnit_iff_isUnit_det.mp hB.isUnit),
      Matrix.one_mul]
  let D := A⁻¹ - Kᴴ * T
  have hd : Dᴴ * A = 1 - Tᴴ * K * A := by
    unfold D
    rw [conjTranspose_sub, hA.inv.1.eq, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.sub_mul, Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp hA.isUnit)]
  have he : Dᴴ * A * D + Tᴴ * (B - K * A * Kᴴ) * T = A⁻¹ - Kᴴ * B⁻¹ * K := by
    rw [hd, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc Tᴴ _ T, Matrix.sub_mul,
      ht]
    unfold D
    rw [Matrix.mul_sub, Matrix.mul_assoc _ A A⁻¹, Matrix.mul_nonsing_inv _
      (A.isUnit_iff_isUnit_det.mp hA.isUnit), Matrix.mul_one, Matrix.mul_sub,
      Matrix.mul_assoc Kᴴ B⁻¹ K]
    change _ = A⁻¹ - Kᴴ * T
    simp only [Matrix.mul_assoc]
    abel
  rw [← he]
  exact (hA.posSemidef.conjTranspose_mul_mul_same D).add (hk.conjTranspose_mul_mul_same T)

theorem binRow_iff (hA : A.PosDef) (hB : B.PosDef) (hJ : Jᴴ * J = 1) :
    (Jᴴ * A⁻¹ * J - Vᴴ * B⁻¹ * V).PosSemidef ↔
      ∃ K : Matrix G H ℂ, K * J = V ∧ (B - K * A * Kᴴ).PosSemidef := by
  refine ⟨binRow_core hA hB hJ, ?_⟩
  rintro ⟨K, rfl, hk⟩
  simpa only [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul, Matrix.mul_assoc] using
    (binRow_reverse hA hB hk).conjTranspose_mul_mul_same J

end QuantumCommon

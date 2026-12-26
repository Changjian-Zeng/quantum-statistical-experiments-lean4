import QuantumDivergenceIdentification.Spectral

/-! The largest singular value under products and orthogonal sums. -/
noncomputable section
namespace QuantumDivergenceIdentification

open Matrix QuantumCommon QCert
open scoped Kronecker MatrixOrder ComplexOrder

set_option maxHeartbeats 1200000
variable {I J : Type} [Fintype I] [Fintype J] {A : Sq I} {B : Sq J}

theorem topRoot_pos (h : A ≠ 0) : 0 < atTopRoot A := by
  obtain ⟨_, _, _, _, i, spec, eq, _⟩ := atAngle_root_spec h
  rw [eq]
  exact Real.sqrt_pos.mpr (spec.pos i)

theorem topRoot_nonneg (A : Sq I) : 0 ≤ atTopRoot A := by
  by_cases h : A = 0
  · rw [h, atAngle_root_zero]
  exact (topRoot_pos h).le

private theorem root_lower {N : Matrix I J ℂ} {t : ℝ} (hn : N ≠ 0) (ht : 0 < t)
    (eig : A * Aᴴ * N = (t : ℂ) • N) : Real.sqrt t ≤ atTopRoot A := by
  have nt : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have ha : A ≠ 0 := by
    rintro rfl
    exact smul_ne_zero nt hn (eig.symm.trans (by simp))
  obtain ⟨U, _, u, P, i, spec, eq, mx⟩ := atAngle_root_spec ha
  obtain ⟨j, hj⟩ : ∃ j, P j * N ≠ 0 := by
    by_contra! hh
    apply smul_ne_zero nt hn
    rw [← eig, ← spec.expand, Matrix.sum_mul]
    simp only [Matrix.smul_mul, hh, smul_zero, Finset.sum_const_zero]
  have e := congrArg (fun Z : Matrix I J ℂ => P j * Z) eig
  rw [← Matrix.mul_assoc, spec.eigR, Matrix.smul_mul, Matrix.mul_smul] at e
  have d := Complex.ofReal_injective (smul_left_injective ℂ hj e)
  rw [eq, ← d]
  exact Real.sqrt_le_sqrt (mx j)

omit [Fintype I] [Fintype J] in
private theorem product_nonzero (ha : A ≠ 0) (hb : B ≠ 0) : A ⊗ₖ B ≠ 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact ha (Matrix.ext h)
  obtain ⟨k, l, hkl⟩ : ∃ k l, B k l ≠ 0 := by
    by_contra! h
    exact hb (Matrix.ext h)
  intro h
  exact mul_ne_zero hij hkl (congrArg (fun M : Sq (I × J) => M (i, k) (j, l)) h)

theorem topRoot_product (A : Sq I) (B : Sq J) :
    atTopRoot (A ⊗ₖ B) = atTopRoot A * atTopRoot B := by
  classical
  by_cases ha : A = 0
  · simp [ha, atAngle_root_zero]
  by_cases hb : B = 0
  · simp [hb, atAngle_root_zero]
  obtain ⟨U, _, u, P, i, hP, ea, ma⟩ := atAngle_root_spec ha
  obtain ⟨V, _, v, Q, j, hQ, eb, mb⟩ := atAngle_root_spec hb
  have eig (k : U) (l : V) :
      (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ * (P k ⊗ₖ Q l) = ((u k * v l : ℝ) : ℂ) • (P k ⊗ₖ Q l) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hP.eig, hQ.eig,
      smul_kronecker, kronecker_smul, smul_smul, Complex.ofReal_mul]
  rw [ea, eb, ← Real.sqrt_mul (hP.pos i).le]
  refine le_antisymm ?_ (root_lower (product_nonzero (hP.ne i) (hQ.ne j))
    (mul_pos (hP.pos i) (hQ.pos j)) (eig i j))
  obtain ⟨W, _, w, R, s, hR, ec, _⟩ := atAngle_root_spec (product_nonzero ha hb)
  obtain ⟨k, l, nz⟩ : ∃ k l, R s * (P k ⊗ₖ Q l) ≠ 0 := by
    by_contra! hh
    have z : R s * ((∑ k, P k) ⊗ₖ (∑ l, Q l)) = 0 := by
      rw [kron_sums]
      simp only [Matrix.mul_sum, hh, Finset.sum_const_zero]
    have hs : ((∑ k, P k) ⊗ₖ (∑ l, Q l)) * ((A ⊗ₖ B) * (A ⊗ₖ B)ᴴ) =
        (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hP.support, hQ.support]
    have e := congrArg (R s * ·) hs
    rw [← Matrix.mul_assoc, z, Matrix.zero_mul, hR.eigR] at e
    exact smul_ne_zero (show (w s : ℂ) ≠ 0 by exact_mod_cast (hR.pos s).ne') (hR.ne s) e.symm
  have e := congrArg (R s * ·) (eig k l)
  rw [← Matrix.mul_assoc, hR.eigR, Matrix.smul_mul, Matrix.mul_smul] at e
  have d := Complex.ofReal_injective (smul_left_injective ℂ nz e)
  rw [ec, d]
  exact Real.sqrt_le_sqrt (mul_le_mul (ma k) (mb l) (hQ.pos l).le (hP.pos i).le)

theorem topRoot_blocks (A : Sq I) (B : Sq J) :
    atTopRoot (fromBlocks A 0 0 B) = max (atTopRoot A) (atTopRoot B) := by
  classical
  change atTopRoot (blk A B) = _
  refine le_antisymm ?_ (max_le ?_ ?_)
  · by_cases hz : blk A B = 0
    · rw [hz, atAngle_root_zero]
      exact le_max_of_le_left (topRoot_nonneg A)
    obtain ⟨W, _, w, R, s, hR, ec, _⟩ := atAngle_root_spec hz
    rw [ec]
    let U : Matrix I (I ⊕ J) ℂ := fromCols 1 0
    let V : Matrix J (I ⊕ J) ℂ := fromCols 0 1
    have e : fromRows U V = (1 : Sq (I ⊕ J)) := by
      ext (i|i) (j|j) <;> simp [U, V, Matrix.one_apply]
    have parts : U * R s ≠ 0 ∨ V * R s ≠ 0 := by
      by_contra! z
      apply hR.ne s
      rw [← Matrix.one_mul (R s), ← e, fromRows_mul, z.1, z.2]
      ext (i|i) j <;> simp
    rcases parts with left | right
    · have hu : A * Aᴴ * U = U * (blk A B * (blk A B)ᴴ) := by
        rw [blk_star, blk_mul]
        simp [U, blk, fromCols_mul_fromBlocks, Matrix.mul_fromCols]
      refine le_max_of_le_left (root_lower left (hR.pos s) ?_)
      rw [← Matrix.mul_assoc, hu, Matrix.mul_assoc, hR.eig, Matrix.mul_smul]
    · have hv : B * Bᴴ * V = V * (blk A B * (blk A B)ᴴ) := by
        rw [blk_star, blk_mul]
        simp [V, blk, fromCols_mul_fromBlocks, Matrix.mul_fromCols]
      refine le_max_of_le_right (root_lower right (hR.pos s) ?_)
      rw [← Matrix.mul_assoc, hv, Matrix.mul_assoc, hR.eig, Matrix.mul_smul]
  · by_cases ha : A = 0
    · rw [ha, atAngle_root_zero]
      exact topRoot_nonneg _
    obtain ⟨U, _, u, P, i, hP, ea, _⟩ := atAngle_root_spec ha
    have nz : blk (P i) (0 : Sq J) ≠ 0 := by
      intro h
      apply hP.ne i
      exact Matrix.ext fun k l => congrArg
        (fun Z : Sq (I ⊕ J) => Z (Sum.inl k) (Sum.inl l)) h
    rw [ea]
    apply root_lower nz (hP.pos i)
    rw [blk_star, blk_mul, blk_mul, hP.eig, Matrix.mul_zero]
    ext (k|k) (l|l) <;> simp [blk]
  · by_cases hb : B = 0
    · rw [hb, atAngle_root_zero]
      exact topRoot_nonneg _
    obtain ⟨V, _, v, Q, j, hQ, eb, _⟩ := atAngle_root_spec hb
    have nz : blk (0 : Sq I) (Q j) ≠ 0 := by
      intro h
      apply hQ.ne j
      exact Matrix.ext fun k l => congrArg
        (fun Z : Sq (I ⊕ J) => Z (Sum.inr k) (Sum.inr l)) h
    rw [eb]
    apply root_lower nz (hQ.pos j)
    rw [blk_star, blk_mul, blk_mul, hQ.eig, Matrix.mul_zero]
    ext (k|k) (l|l) <;> simp [blk]

end QuantumDivergenceIdentification

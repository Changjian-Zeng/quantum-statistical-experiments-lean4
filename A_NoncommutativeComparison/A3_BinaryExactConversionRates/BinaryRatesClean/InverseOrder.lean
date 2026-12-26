import VectorTest

noncomputable section
namespace CircleLimits
open Matrix QCert QuantumCommon ExteriorPowers RegularBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {D : Type} [Fintype D] [DecidableEq D] {A : Sq D}

omit [DecidableEq D] in
theorem outer_form (x y : D → ℂ) :
    (star y ⬝ᵥ (vecMulVec x (star x) *ᵥ y)).re = ‖star y ⬝ᵥ x‖ ^ 2 := by
  rw [vecMulVec_mulVec, dotProduct_smul]
  change ((star y ⬝ᵥ x) * (star x ⬝ᵥ y)).re = _
  rw [star_dotProduct x y]
  change ((star y ⬝ᵥ x) * (starRingEnd ℂ) (star y ⬝ᵥ x)).re = _
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem inverse_eval (h : A.PosDef) (x : D → ℂ) :
    (star (A⁻¹ *ᵥ x) ⬝ᵥ x).re = inverseForm A x := by
  rw [star_mulVec, h.inv.1.eq, ← dotProduct_mulVec]
  rfl

theorem inverse_pos (h : A.PosDef) {x : D → ℂ} (u : star x ⬝ᵥ x = 1) :
    0 < inverseForm A x := by
  have ne : x ≠ 0 := by
    intro z
    simp [z] at u
  exact (Complex.pos_iff.mp (h.inv.dotProduct_mulVec_pos ne)).1

theorem inverse_cauchy (h : A.PosDef) (x y : D → ℂ) :
    ‖star y ⬝ᵥ x‖ ^ 2 ≤ (star y ⬝ᵥ (A *ᵥ y)).re * inverseForm A x := by
  let R := CFC.sqrt A
  have root : Rᴴ * R = A := by
    have hp : R.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
    rw [hp.1.eq]
    exact CFC.sqrt_mul_sqrt_self A h.posSemidef.nonneg
  have ax : A *ᵥ (A⁻¹ *ᵥ x) = x := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp h.isUnit),
      one_mulVec]
  have e := pow_le_pow_left₀ (norm_nonneg _)
    (jdGram_cauchy (R *ᵥ y) (R *ᵥ (A⁻¹ *ᵥ x))) 2
  rw [mul_pow, ← jdGram_size_sq, ← jdGram_size_sq, ← jdGram_pull, ← jdGram_pull,
    ← jdGram_pull, root, ax, inverse_eval h] at e
  exact e

theorem inverse_order (h : A.PosDef) (x : D → ℂ) {r : ℝ} (p : 0 ≤ r) :
    vecMulVec x (star x) ≤ r • A ↔ inverseForm A x ≤ r := by
  constructor
  · intro b
    let y := A⁻¹ *ᵥ x
    have ax : A *ᵥ y = x := by
      unfold y
      rw [mulVec_mulVec, mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp h.isUnit),
        one_mulVec]
    have e := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp b).dotProduct_mulVec_nonneg y)).1
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, outer_form, smul_mulVec, ax,
      dotProduct_smul, ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul] at e
    have a : (star y ⬝ᵥ x).re = inverseForm A x := inverse_eval h x
    rw [a] at e
    have s := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (star y ⬝ᵥ x)) 2
    rw [sq_abs, a] at s
    by_contra! l
    nlinarith [mul_pos (p.trans_lt l) (sub_pos.mpr l)]
  · intro b
    apply read_le
    · rw [Matrix.IsHermitian, conjTranspose_vecMulVec, star_star]
    · rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, h.1.eq]
    intro y
    rw [outer_form, smul_mulVec, dotProduct_smul, ← Complex.coe_smul, smul_eq_mul,
      Complex.re_ofReal_mul, mul_comm r]
    exact (inverse_cauchy h x y).trans (mul_le_mul_of_nonneg_left b
      (Complex.nonneg_iff.mp (h.posSemidef.dotProduct_mulVec_nonneg y)).1)

end CircleLimits

#print axioms CircleLimits.outer_form
#print axioms CircleLimits.inverse_eval
#print axioms CircleLimits.inverse_pos
#print axioms CircleLimits.inverse_cauchy
#print axioms CircleLimits.inverse_order

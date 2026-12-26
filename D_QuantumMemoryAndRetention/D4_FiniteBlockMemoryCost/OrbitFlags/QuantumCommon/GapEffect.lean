import QuantumCommon.Core

/-! A measurement on the system alone for a random auxiliary input. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {F G E B : Type} [Fintype F] [Fintype G] [Fintype E] [Fintype B]
    [DecidableEq F] [DecidableEq G] [DecidableEq E]

private def gap_embed (F : Type) [DecidableEq F] (v : G → ℂ) :
    Matrix (F × G) F ℂ :=
  Matrix.of fun q i => if q.1 = i then v q.2 else 0

omit [DecidableEq G] [Fintype G] in
private theorem gap_embed_apply (v : G → ℂ) (u : F → ℂ) :
    gap_embed F v *ᵥ u = fun q => u q.1 * v q.2 := by
  funext q
  simp [gap_embed, Matrix.mulVec, dotProduct, mul_comm]

omit [DecidableEq G] in
private theorem gap_embed_gram (v : G → ℂ) (hv : ∑ t, ‖v t‖ ^ 2 = 1) :
    (gap_embed F v)ᴴ * gap_embed F v = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  by_cases h : i = j
  · subst j
    simp only [gap_embed, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star,
      star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Matrix.one_apply_eq]
    simp [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      -Complex.ofReal_pow, ← Complex.ofReal_sum, hv]
  · simp [gap_embed, Matrix.conjTranspose_apply, apply_ite star, ite_mul, mul_ite,
      h, Ne.symm h]

omit [DecidableEq F] [DecidableEq E] in
private theorem gap_weighted_square (A : Matrix E F ℂ) (u : F → ℂ) (c : ℝ) :
    (star u ⬝ᵥ (((c : ℂ) • (Aᴴ * A)) *ᵥ u)).re = c * ∑ t, ‖(A *ᵥ u) t‖ ^ 2 := by
  rw [Matrix.smul_mulVec, dotProduct_smul, ← mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have he (x : E → ℂ) : star x ⬝ᵥ x = ((∑ t, ‖x t‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [Pi.star_apply, mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [he, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The outcome records both the branch and the auxiliary label. Neither
orthogonality of the auxiliary vectors nor strict positivity of the weights
is needed. The identity holds for every system input vector. -/
theorem gap_effect (Φ : CPTPMap (F × G) E) (v : B → G → ℂ) (a : B → ℝ)
    (hv : ∀ b, ∑ t, ‖v b t‖ ^ 2 = 1) (ha : ∀ b, 0 ≤ a b) (hs : ∑ b, a b = 1) :
    ∃ D : Fin Φ.krausLen × B → Matrix F F ℂ,
      (∀ j, (D j).PosSemidef) ∧ (∑ j, D j) = 1 ∧
      ∀ (u : F → ℂ) j b, (star u ⬝ᵥ (D (j,b) *ᵥ u)).re =
        a b * ∑ t, ‖(Φ.kraus j *ᵥ fun q => u q.1 * v b q.2) t‖ ^ 2 := by
  let A := fun j b => Φ.kraus j * gap_embed F (v b)
  let D := fun z : Fin Φ.krausLen × B => (a z.2 : ℂ) • ((A z.1 z.2)ᴴ * A z.1 z.2)
  refine ⟨D, fun z => (Matrix.posSemidef_conjTranspose_mul_self _).smul
    (Complex.nonneg_iff.mpr ⟨ha z.2, rfl⟩), ?_, ?_⟩
  · have h (b : B) : ∑ j, D (j,b) = (a b : ℂ) • (1 : Matrix F F ℂ) := by
      dsimp only [D, A]
      rw [← Finset.smul_sum, kraus_gram, gap_embed_gram _ (hv b)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [h, ← Finset.sum_smul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_smul]
  · intro u j b
    dsimp only [D]
    rw [gap_weighted_square, show A j b = Φ.kraus j * gap_embed F (v b) from rfl,
      ← mulVec_mulVec, gap_embed_apply]

end QuantumCommon

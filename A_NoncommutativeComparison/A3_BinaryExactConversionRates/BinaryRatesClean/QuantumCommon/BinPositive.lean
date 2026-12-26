import CircleRigidity

/-! Finite trace representation for positive real functionals. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000

variable {G : Type} [Fintype G] [DecidableEq G]

theorem binPositive_coordinates (f : Matrix G G ℂ →L[ℝ] ℝ) :
    ∃ A : Matrix G G ℂ, ∀ X, f X = (A * X).trace.re := by
  let A : Matrix G G ℂ := Matrix.of fun i j =>
    ⟨f (Matrix.single j i 1), -f (Matrix.single j i Complex.I)⟩
  have he (i j : G) (z : ℂ) : f (Matrix.single j i z) = (A i j * z).re := by
    have hd : Matrix.single j i z =
        z.re • Matrix.single j i (1:ℂ) + z.im • Matrix.single j i Complex.I := by
      ext a b : 1
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply]
      split
      · rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
      · simp
    rw [hd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.mul_re]
    dsimp only [A, Matrix.of_apply]
    ring
  refine ⟨A, fun X => ?_⟩
  have hx : (∑ i, ∑ j, Matrix.single j i (X j i)) = X := by
    ext a b : 1
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  calc
    f X = f (∑ i, ∑ j, Matrix.single j i (X j i)) := congrArg f hx.symm
    _ = _ := by simp only [map_sum, he, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Complex.re_sum]

omit [DecidableEq G] in
theorem binPositive_test {P : Matrix G G ℂ} (hp : P.IsHermitian)
    (ht : ∀ X : Matrix G G ℂ, X.PosSemidef → 0 ≤ (P * X).trace.re) : P.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hp, fun v => ?_⟩
  have he : (P * vecProj v).trace = star v ⬝ᵥ (P *ᵥ v) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecProj_apply,
      dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← he, Complex.nonneg_iff]
  refine ⟨ht _ (vecProj_posSemidef v), ?_⟩
  have hs : star (P * vecProj v).trace = (P * vecProj v).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hp.eq, (vecProj_posSemidef v).1.eq,
      trace_mul_comm]
  have hi := congrArg Complex.im hs
  rw [Complex.star_def, Complex.conj_im] at hi
  linarith only [hi]

theorem binPositive_trace (f : Matrix G G ℂ →L[ℝ] ℝ) (hf : ∀ X, X.PosSemidef → 0 ≤ f X) :
    ∃ P : Matrix G G ℂ, P.PosSemidef ∧ ∀ X : Matrix G G ℂ,
      X.IsHermitian → f X = (P * X).trace.re := by
  obtain ⟨A, ha⟩ := binPositive_coordinates f
  let P := ((1/2:ℝ):ℂ) • (A + Aᴴ)
  have hp : P.IsHermitian := by
    unfold P
    rw [IsHermitian, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have he (X : Matrix G G ℂ) (hx : X.IsHermitian) : f X = (P * X).trace.re := by
    have h : (Aᴴ * X).trace = star (A * X).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hx.eq, trace_mul_comm]
    unfold P
    rw [ha, Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, smul_eq_mul, h,
      Complex.re_ofReal_mul, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  exact ⟨P, binPositive_test hp (fun X hx => (he X hx.1) ▸ hf X hx), he⟩

end QuantumCommon

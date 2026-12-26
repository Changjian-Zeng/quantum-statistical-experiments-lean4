import AnchorCost

noncomputable section
namespace ArcOrder
open Matrix QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000

variable {O : Type} [Fintype O] [DecidableEq O]

theorem trace_representation (f : Sq O →ₗ[ℝ] ℝ) :
    ∃ A : Sq O, ∀ X : Sq O, f X = (A * X).trace.re := by
  let A : Sq O := Matrix.of fun i j =>
    ⟨f (Matrix.single j i 1), -f (Matrix.single j i Complex.I)⟩
  have entry (i j : O) (z : ℂ) : f (Matrix.single i j z) = (z * A j i).re := by
    have split : Matrix.single i j z =
        z.re • Matrix.single i j (1 : ℂ) + z.im • Matrix.single i j Complex.I := by
      rw [Matrix.smul_single, Matrix.smul_single, ← Matrix.single_add,
        Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    rw [split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.mul_re]
    change _ = z.re * f (Matrix.single i j 1) - z.im * (-f (Matrix.single i j Complex.I))
    rw [mul_neg, sub_neg_eq_add]
  refine ⟨A, fun X => ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  rw [Matrix.trace_mul_comm]
  simp only [map_sum, entry, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]

omit [DecidableEq O] in
theorem trace_hermitian_part (A : Sq O) :
    ∃ T : Sq O, T.IsHermitian ∧ ∀ X : Sq O, X.IsHermitian → (A * X).trace.re = (T * X).trace.re := by
  refine ⟨(1 / 2 : ℝ) • (A + Aᴴ), ?_, ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_add,
      conjTranspose_conjTranspose, add_comm]
  intro X h
  have e : (Aᴴ * X).trace.re = (A * X).trace.re := by
    rw [Matrix.trace_mul_comm Aᴴ X, ← h.eq, ← conjTranspose_mul,
      Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re, h.eq]
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
    Complex.smul_re, smul_eq_mul, Complex.add_re, e]
  ring

theorem positive_trace (f : Sq O →ₗ[ℝ] ℝ) (p : ∀ X, 0 ≤ X → 0 ≤ f X) :
    ∃ T : Sq O, T.PosSemidef ∧ ∀ X : Sq O, X.IsHermitian → f X = (T * X).trace.re := by
  obtain ⟨A, rep⟩ := trace_representation f
  obtain ⟨T, th, eq⟩ := trace_hermitian_part A
  have e (X : Sq O) (h : X.IsHermitian) := (rep X).trans (eq X h)
  refine ⟨T, Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨th, fun x => ?_⟩, e⟩
  have ps := Matrix.posSemidef_vecMulVec_self_star x
  have nn := p _ ps.nonneg
  rw [e _ ps.isHermitian, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at nn
  exact Complex.nonneg_iff.mpr ⟨nn, (th.im_star_dotProduct_mulVec_self x).symm⟩

theorem trace_functional (f : (Fin 2 → Sq O) →L[ℝ] ℝ) (p : ∀ X, 0 ≤ X → 0 ≤ f X) :
    ∃ T : Fin 2 → Sq O, (∀ i, (T i).PosSemidef) ∧ ∀ X : Fin 2 → Sq O,
      (∀ i, (X i).IsHermitian) → f X = ∑ i, (T i * X i).trace.re := by
  let g (i : Fin 2) := f.toLinearMap.comp (LinearMap.single ℝ (fun _ : Fin 2 => Sq O) i)
  have gp (i : Fin 2) (X : Sq O) (h : 0 ≤ X) : 0 ≤ g i X :=
    p (Pi.single i X) (Pi.single_nonneg.mpr h)
  choose T pt e using fun i => positive_trace (g i) (gp i)
  refine ⟨T, pt, fun X h => ?_⟩
  calc
    f X = f (∑ i, Pi.single i (X i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i, (T i * X i).trace.re := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => e i _ (h i)

end ArcOrder
#print axioms ArcOrder.trace_representation
#print axioms ArcOrder.trace_hermitian_part
#print axioms ArcOrder.positive_trace
#print axioms ArcOrder.trace_functional

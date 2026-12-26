import QuantumSynergy.TaskData

/-! Tensor powers of diagonal data and the classical transition
probabilities induced by a common physical channel. -/
noncomputable section
namespace QuantumSynergy
open Matrix CatalystCenterPetz

variable {d e : ℕ}

def lawPower (p : Fin d → ℝ) : (n : ℕ) → Fin (d ^ n) → ℝ
  | 0, _ => 1
  | n + 1, z => lawPower p n (finProdFinEquiv.symm z).1 * p (finProdFinEquiv.symm z).2

theorem lawPower_nonneg (p : Fin d → ℝ) (hp : ∀ i, 0 < p i) :
    ∀ n z, 0 ≤ lawPower p n z
  | 0, _ => le_of_lt zero_lt_one
  | n + 1, _ => mul_nonneg (lawPower_nonneg p hp n _) (hp _).le

private theorem tensor_diag (p : Fin d → ℝ) (q : Fin e → ℝ) :
    (diagonal fun x => (p x : ℂ)) ⊗ₘ (diagonal fun y => (q y : ℂ)) =
      diagonal fun z : Fin (d * e) =>
        ((p (finProdFinEquiv.symm z).1 * q (finProdFinEquiv.symm z).2 : ℝ) : ℂ) := by
  ext u v
  rw [matTensor_apply]
  by_cases eq : u = v
  · subst v
    simp
  · rw [diagonal_apply_ne _ eq]
    have diff : finProdFinEquiv.symm u ≠ finProdFinEquiv.symm v :=
      fun h => eq (finProdFinEquiv.symm.injective h)
    by_cases a : (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1
    · have b : (finProdFinEquiv.symm u).2 ≠ (finProdFinEquiv.symm v).2 :=
        fun b => diff (Prod.ext a b)
      rw [diagonal_apply_ne _ b, mul_zero]
    · rw [diagonal_apply_ne _ a, zero_mul]

theorem lawPower_eq (p : Fin d → ℝ) (n : ℕ) :
    matTensorPow (diagonal fun i => (p i : ℂ)) n =
      diagonal fun z => (lawPower p n z : ℂ) := by
  induction n with
  | zero =>
    change (1 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ))
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  | succ n ih =>
    exact (congrArg (· ⊗ₘ diagonal fun i => (p i : ℂ)) ih).trans (tensor_diag _ _)

/-- The output basis distribution from a single basis input. -/
def basisProb (Φ : CPTPMap d e) (x : Fin d) (z : Fin e) : ℝ :=
  ∑ k, Complex.normSq (Φ.K k z x)

theorem basisProb_nonneg (Φ : CPTPMap d e) (x : Fin d) (z : Fin e) :
    0 ≤ basisProb Φ x z :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem basisProb_sum (Φ : CPTPMap d e) (x : Fin d) : ∑ z, basisProb Φ x z = 1 := by
  have gram := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (M x x).re) Φ.trace_preserving
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Matrix.one_apply_eq, Complex.one_re] at gram
  unfold basisProb
  rw [Finset.sum_comm, ← gram]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => ?_
  rw [mul_comm (star _), RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]

theorem basisProb_action (Φ : CPTPMap d e) (p : Fin d → ℝ) (z : Fin e) :
    (Φ.apply (diagonal fun i => (p i : ℂ)) z z).re = ∑ i, p i * basisProb Φ i z := by
  simp only [basisProb, Finset.mul_sum, CPTPMap.apply, Matrix.sum_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.diagonal_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

end QuantumSynergy

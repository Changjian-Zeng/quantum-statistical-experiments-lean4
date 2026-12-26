import QuantumFlags.PairData
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring

/-! Positive qubit states and their common two-copy measurement. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

def symQubit (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), (b : ℂ); (b : ℂ), (d : ℂ)]

def rho := symQubit (2/3) w (1/3)
def sigma := symQubit (1/3) c (2/3)

/-- Complete the square without dividing by the leading coefficient. -/
private theorem quadratic_pos (a b d x y : ℝ)
    (ha : 0 < a) (hd : 0 < a*d - b^2) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < x * (a*x + b*y) + y * (b*x + d*y) := by
  apply pos_of_mul_pos_right _ ha.le
  rw [show a * (x * (a*x + b*y) + y * (b*x + d*y)) =
    (a*x + b*y)^2 + (a*d - b^2)*y^2 by ring]
  by_cases hy : y = 0
  · have hx := hne.resolve_right (not_not.mpr hy)
    simpa [hy] using
      sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))

theorem symQubit_posDef (a b d : ℝ) (ha : 0 < a) (hd : 0 < a*d - b^2) :
    (symQubit a b d).PosDef := by
  have herm : (symQubit a b d).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symQubit, RCLike.star_def]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos herm
  intro v hv
  let q (x y : ℝ) := x * (a*x + b*y) + y * (b*x + d*y)
  have nn (x y : ℝ) : 0 ≤ q x y := by
    by_cases h : x ≠ 0 ∨ y ≠ 0
    · exact (quadratic_pos a b d x y ha hd h).le
    push Not at h
    simp [q, h.1, h.2]
  have pos : 0 < q (v 0).re (v 1).re + q (v 0).im (v 1).im := by
    by_cases h : (v 0).re ≠ 0 ∨ (v 1).re ≠ 0
    · exact add_pos_of_pos_of_nonneg (quadratic_pos a b d _ _ ha hd h) (nn _ _)
    have hi : (v 0).im ≠ 0 ∨ (v 1).im ≠ 0 := by
      push Not at h
      by_contra! u
      apply hv
      funext i
      fin_cases i
      · exact Complex.ext h.1 u.1
      · exact Complex.ext h.2 u.2
    exact add_pos_of_nonneg_of_pos (nn _ _) (quadratic_pos a b d _ _ ha hd hi)
  rw [Complex.pos_iff]
  constructor
  · convert pos using 1
    simp [q, symQubit, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      RCLike.star_def, Complex.mul_re, Complex.mul_im]
    ring
  · simp [symQubit, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      RCLike.star_def, Complex.mul_re, Complex.mul_im]
    ring

theorem rho_positive : rho.PosDef :=
  symQubit_posDef _ _ _ rho_minors.1 rho_minors.2

theorem sigma_positive : sigma.PosDef :=
  symQubit_posDef _ _ _ (by norm_num) (by norm_num [c])

theorem sigma_shift_positive : (sigma - (1/40 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef := by
  have e : sigma - (1/40 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      symQubit (1/3-1/40) c (2/3-1/40) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sigma, symQubit, Matrix.one_apply]
  rw [e]
  exact symQubit_posDef _ _ _ sigma_shift_minors.1 sigma_shift_minors.2

theorem pair_traces : rho.trace = 1 ∧ sigma.trace = 1 := by
  norm_num [rho, sigma, symQubit, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem pair_noncommuting : rho * sigma ≠ sigma * rho := by
  intro e
  have h := congrArg (fun A => A 0 1) e
  norm_num [rho, sigma, symQubit, Matrix.mul_apply, Fin.sum_univ_two, w, c] at h

abbrev Word := Fin 2 × Fin 2

private def wordVector (a b x y : ℂ) (ij : Word) : ℂ :=
  !![a, b; x, y] ij.1 ij.2

private def outer (v : Word → ℂ) : Matrix Word Word ℂ := Matrix.vecMulVec v (star v)

/-- The factors one half account for the squared norm of each two-word vector. -/
def jointEffect : Fin 4 → Matrix Word Word ℂ :=
  ![outer (wordVector 1 0 0 0), outer (wordVector 0 0 0 1),
    (1/2 : ℂ) • outer (wordVector 0 1 1 0), (1/2 : ℂ) • outer (wordVector 0 1 (-1) 0)]

theorem effect_positive (i : Fin 4) : (jointEffect i).PosSemidef := by
  have psd (v : Word → ℂ) : (outer v).PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hp : (0 : ℂ) ≤ 1/2 := by rw [Complex.nonneg_iff]; norm_num
  fin_cases i
  · exact psd _
  · exact psd _
  · exact (psd _).smul hp
  · exact (psd _).smul hp

set_option maxHeartbeats 800000 in
theorem effects_complete : ∑ i, jointEffect i = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.sum_apply, Matrix.one_apply, Fin.sum_univ_succ,
      jointEffect, outer, wordVector, Matrix.vecMulVec_apply, RCLike.star_def]

set_option maxHeartbeats 1200000 in
theorem pair_measurement (i : Fin 4) :
    trace ((rho ⊗ₖ rho) * jointEffect i) = (P i : ℂ) ∧
    trace ((sigma ⊗ₖ sigma) * jointEffect i) = (Q i : ℂ) := by
  fin_cases i <;> constructor <;>
    norm_num [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.kronecker_apply, jointEffect, outer, wordVector,
      Matrix.vecMulVec_apply, RCLike.star_def, rho, sigma, symQubit, P, Q, pp, pm, qp, qm]
    <;> ring

end QuantumFlags

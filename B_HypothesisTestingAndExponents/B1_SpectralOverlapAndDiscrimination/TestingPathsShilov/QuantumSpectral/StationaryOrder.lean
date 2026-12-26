import QuantumSpectral.Stationary
import QuantumSpectral.Lower
import Mathlib.Tactic.FinCases

/-! Replacing the second term by the quadratic form in the opposite order
can yield zero even when every binary test has strictly positive risk. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

private theorem proj_psd {P : Mat (Fin 2)} (hp : Proj P) : P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [hp.1, hp.2] at h

private theorem pair_lower {H G : Mat (Fin 2)} (hh : Proj H) (hg : Proj G)
    (T : Mat (Fin 2)) (ht : Eff T) : (H * G).trace.re ≤ 2 * risk H G T := by
  have h := lower (fun _ : Unit => 1) (fun _ : Unit => 1) (fun _ => H) (fun _ => G)
    (fun _ => zero_le_one) (fun _ => zero_le_one) (fun _ => hh) (fun _ => hg)
    (fun i j ne => (ne (Subsingleton.elim i j)).elim)
    (fun i j ne => (ne (Subsingleton.elim i j)).elim) T ht
  simpa [cost, err, proj_trace hh, proj_trace hg, risk] using h

/-- Two nonorthogonal pure states rule out any universal factor for
the proposed estimate with both adjoints on the left. -/
theorem same_order_failure :
    ∃ H G X Y : Mat (Fin 2), H.PosSemidef ∧ G.PosSemidef ∧ H.trace = 1 ∧ G.trace = 1 ∧
      X + Y = 1 ∧ X * Xᴴ ≠ Xᴴ * X ∧ Y * Yᴴ ≠ Yᴴ * Y ∧
      Xᴴ * H * X = 0 ∧ Yᴴ * G * Y = 0 ∧
      ∀ T, Eff T → (1/4 : ℝ) ≤ risk H G T := by
  let H : Mat (Fin 2) := !![0,0;0,1]
  let G : Mat (Fin 2) := !![1/2,1/2;1/2,1/2]
  let X : Mat (Fin 2) := !![1,1;0,0]
  let Y : Mat (Fin 2) := !![0,-1;0,1]
  have hh : Proj H := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hg : Proj G := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [G, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hx : H * X = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X, H, Matrix.mul_apply, Fin.sum_univ_two]
  have gy : G * Y = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Y, G, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨H, G, X, Y, proj_psd hh, proj_psd hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [H, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · norm_num [G, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X, Y, Matrix.one_apply]
  · intro e
    have h := congrArg (fun A : Mat (Fin 2) => A 0 0) e
    norm_num [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at h
  · intro e
    have h := congrArg (fun A : Mat (Fin 2) => A 0 0) e
    norm_num [Y, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at h
  · rw [Matrix.mul_assoc, hx, Matrix.mul_zero]
  · rw [Matrix.mul_assoc, gy, Matrix.mul_zero]
  · intro T ht
    have overlap : (H * G).trace.re = 1/2 := by
      norm_num [H, G, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    linarith only [pair_lower hh hg T ht, overlap]

theorem opposite_order_necessary (c : ℝ) :
    ∃ H G X Y : Mat (Fin 2), H.PosSemidef ∧ G.PosSemidef ∧ H.trace = 1 ∧ G.trace = 1 ∧
      X + Y = 1 ∧ ∀ T, Eff T →
        c * ((Xᴴ * H * X).trace.re + (Yᴴ * G * Y).trace.re) < risk H G T := by
  obtain ⟨H, G, X, Y, hh, hg, ph, pg, e, _, _, hx, gy, bound⟩ := same_order_failure
  refine ⟨H, G, X, Y, hh, hg, ph, pg, e, fun T ht => ?_⟩
  rw [hx, gy, trace_zero, Complex.zero_re, add_zero, mul_zero]
  exact lt_of_lt_of_le (by norm_num) (bound T ht)

end QuantumSpectral

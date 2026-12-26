import QuantumCommon.Core

/-! Orthogonal projection bounds for a finite family of matrix distances. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {E F I : Type} [Fintype E] [DecidableEq E] [Fintype F]
    [Fintype I] [DecidableEq I]

theorem orbit_distance {P : Matrix E E ℂ} {Y Z : Matrix E F ℂ}
    (he : P.IsHermitian) (hi : P * P = P) (hz : P * Z = Z) :
    ((1-P)*(Y*Yᴴ)*(1-P)).trace.re ≤ ((Y-Z)*(Y-Z)ᴴ).trace.re := by
  let T := Y-Z
  have hq : (1-P)*T = (1-P)*Y := by
    unfold T
    rw [Matrix.mul_sub, Matrix.sub_mul _ P Z, Matrix.one_mul, hz, sub_self, sub_zero]
  have hq' : Tᴴ*(1-P) = Yᴴ*(1-P) := by
    simpa only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, he.eq] using
      congrArg Matrix.conjTranspose hq
  have hi' : (1-P)*(1-P) = 1-P := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hi, sub_self, sub_zero]
  have hp := (Matrix.posSemidef_self_mul_conjTranspose T).mul_mul_conjTranspose_same P
  rw [he.eq] at hp
  have hn : 0 ≤ (P * (T*Tᴴ) * P).trace.re := (Complex.le_def.mp hp.trace_nonneg).1
  rw [trace_mul_comm, ← Matrix.mul_assoc, hi] at hn
  calc
    _ = ((1-P)*(T*Tᴴ)*(1-P)).trace.re := by
      rw [Matrix.mul_assoc (1-P) (T*Tᴴ), Matrix.mul_assoc T, hq',
        ← Matrix.mul_assoc (1-P) T, hq]
      simp only [Matrix.mul_assoc]
    _ = ((1-P)*(T*Tᴴ)).trace.re := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hi']
    _ ≤ (T*Tᴴ).trace.re := by
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re]
      exact sub_le_self _ hn

omit [DecidableEq E] in
theorem orbit_distance_left {U : Matrix E I ℂ} (hu : Uᴴ * U = 1) (Y Z : Matrix I F ℂ) :
    ((U*Y-U*Z)*(U*Y-U*Z)ᴴ).trace.re = ((Y-Z)*(Y-Z)ᴴ).trace.re := by
  rw [← Matrix.mul_sub, conjTranspose_mul, ← Matrix.mul_assoc, trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul]

theorem orbit_distance_sum {J : Type} [Fintype J]
    {U : Matrix E I ℂ} {P : J → Matrix E E ℂ} {Y Z : J → Matrix I F ℂ}
    (hu : Uᴴ * U = 1) (he : ∀ j, (P j).IsHermitian) (hi : ∀ j, P j * P j = P j)
    (hz : ∀ j, P j * (U * Z j) = U * Z j) :
    (∑ j, ((1-P j)*(U*(Y j*(Y j)ᴴ)*Uᴴ)*(1-P j)).trace.re) ≤
    ∑ j, ((Y j-Z j)*(Y j-Z j)ᴴ).trace.re := by
  refine Finset.sum_le_sum fun j _ => ?_
  have h := (orbit_distance (Y := U*Y j) (he j) (hi j) (hz j)).trans_eq
    (orbit_distance_left hu (Y j) (Z j))
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using h

end QuantumCommon

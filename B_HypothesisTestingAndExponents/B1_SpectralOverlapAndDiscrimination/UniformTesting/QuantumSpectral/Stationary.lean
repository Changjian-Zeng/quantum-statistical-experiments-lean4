import QuantumSpectral.Pieces

/-! Stationarity for an affine decomposition with different multiplication
orders in the two quadratic terms. No commutation is assumed. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {m : ℕ}

def energy (H G X Y : Mat (Fin m)) : ℝ :=
  (Xᴴ * H * X).trace.re + (Y * G * Yᴴ).trace.re

variable {H G X Y : Mat (Fin m)}

private theorem stationary_trace (s : H * X = Y * G) (U V : Mat (Fin m)) (f : U + V = 1) :
    (Uᴴ * H * X).trace.re + (Y * G * Vᴴ).trace.re = (H * X).trace.re := by
  rw [Matrix.mul_assoc Uᴴ, ← s, Matrix.trace_mul_comm (H * X) Vᴴ,
    ← Complex.add_re, ← trace_add, ← Matrix.add_mul, ← conjTranspose_add, f,
    conjTranspose_one, Matrix.one_mul]

theorem stationary_remainder (hh : H.PosSemidef) (hg : G.PosSemidef)
    (e : X + Y = 1) (s : H * X = Y * G) (U V : Mat (Fin m)) (f : U + V = 1) :
    energy H G U V = energy H G X Y + energy H G (U-X) (V-Y) := by
  have adj := congrArg Matrix.conjTranspose s
  rw [conjTranspose_mul, conjTranspose_mul, hh.isHermitian.eq, hg.isHermitian.eq] at adj
  have cross (A B : Mat (Fin m)) (h : A + B = 1) :
      (Xᴴ * H * A).trace.re + (B * G * Yᴴ).trace.re = (Xᴴ * H).trace.re := by
    rw [Matrix.mul_assoc B, ← adj, Matrix.trace_mul_comm B (Xᴴ * H),
      ← Complex.add_re, ← trace_add, ← Matrix.mul_add, h, Matrix.mul_one]
  simp only [energy, conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, trace_sub, Complex.sub_re]
  linarith only [stationary_trace s U V f, stationary_trace s X Y e, cross U V f, cross X Y e]

theorem stationary (hh : H.PosSemidef) (hg : G.PosSemidef)
    (e : X + Y = 1) (s : H * X = Y * G) :
    energy H G X Y = (H * X).trace.re ∧
    ∀ U V, U + V = 1 → energy H G X Y ≤ energy H G U V := by
  refine ⟨stationary_trace s X Y e, fun U V f => ?_⟩
  rw [stationary_remainder hh hg e s U V f]
  exact le_add_of_nonneg_right (add_nonneg
    (Complex.nonneg_iff.mp (hh.conjTranspose_mul_mul_same (U-X)).trace_nonneg).1
    (Complex.nonneg_iff.mp (hg.mul_mul_conjTranspose_same (V-Y)).trace_nonneg).1)

end QuantumSpectral

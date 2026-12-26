import TripleChart
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
variable {H : Type} [Fintype H] [DecidableEq H]

def spectralPow {A : Mat H} (h : A.IsHermitian) (s : ℝ) : Mat H :=
  let V := h.eigenvectorUnitary.val
  V * diagonal (fun i => ((h.eigenvalues i ^ s : ℝ) : ℂ)) * Vᴴ

theorem transport_power {A U : Mat H} (h : A.IsHermitian) {p : H → ℝ}
    (he : A * U = U * diagonal (fun i => (p i : ℂ))) (s : ℝ) :
    spectralPow h s * U = U * diagonal (fun i => ((p i ^ s : ℝ) : ℂ)) := by
  let V := h.eigenvectorUnitary.val
  have vl : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  have vr : V * Vᴴ = 1 := h.eigenvectorUnitary.property.2
  have sp : A = V * diagonal (fun i => (h.eigenvalues i : ℂ)) * Vᴴ := h.spectral_theorem
  have g := congrArg (Vᴴ * ·) he
  have sub : Vᴴ * A = diagonal (fun i => (h.eigenvalues i : ℂ)) * Vᴴ := by
    exact (congrArg (Vᴴ * ·) sp).trans (by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,vl,Matrix.one_mul])
  rw [← Matrix.mul_assoc,sub,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ U] at g
  have z : diagonal (fun i => ((h.eigenvalues i ^ s : ℝ) : ℂ)) * (Vᴴ * U) =
      Vᴴ * U * diagonal (fun i => ((p i ^ s : ℝ) : ℂ)) := by
    ext i j
    rw [diagonal_mul,mul_diagonal,mul_comm]
    have w := congrArg (fun M => M i j) g
    simp only [diagonal_mul,mul_diagonal] at w
    by_cases u : (Vᴴ * U) i j = 0
    · rw [u,zero_mul,zero_mul]
    rw [mul_comm _ (p j : ℂ)] at w
    rw [Complex.ofReal_injective (mul_right_cancel₀ u w)]
  change V * _ * Vᴴ * U = _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,z,← Matrix.mul_assoc,← Matrix.mul_assoc,
    vr,Matrix.one_mul]

def quantumMoment {A B : Mat H} (ha : A.IsHermitian) (hb : B.IsHermitian) (s : ℝ) :=
  (spectralPow ha s * spectralPow hb (1-s)).trace.re

theorem moment_chart {X : Fin 3 → Mat H} {p : Fin 3 → H → ℝ} {U : Mat H}
    (c : Chart X p U) {i j : Fin 3} (hi : (X i).IsHermitian)
    (hj : (X j).IsHermitian) (s : ℝ) :
    quantumMoment hi hj s = ∑ x, tilt (p i) (p j) s x := by
  let A := spectralPow hi s
  let B := spectralPow hj (1-s)
  have h : Uᴴ * (A * B) * U = diagonal (fun x => (tilt (p i) (p j) s x : ℂ)) := by
    unfold A B
    rw [Matrix.mul_assoc,Matrix.mul_assoc,transport_power hj (c.diag j),
      ← Matrix.mul_assoc (spectralPow hi s),transport_power hi (c.diag i),
      ← Matrix.mul_assoc,← Matrix.mul_assoc,c.left,Matrix.one_mul, diagonal_mul_diagonal]
    simp [tilt]
  have t := congrArg Matrix.trace h
  rw [trace_mul_cycle,c.right,Matrix.one_mul,trace_diagonal] at t
  change (A * B).trace.re = _
  rw [t,Complex.re_sum]
  simp

end MultipleDecisions

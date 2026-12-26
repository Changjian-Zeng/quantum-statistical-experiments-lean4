import CyclePower

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid SingleSign QCert Matrix
open scoped MatrixOrder ComplexOrder

theorem compression_power {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {T : Matrix D E ℂ} {P H : Sq D} (i : Tᴴ * T = 1) (p : T * Tᴴ = P) (h : H.PosDef) :
    ∃ z : E → ℝ, (∀ j, 0 < z j) ∧
      (∃ U : Sq E, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        Tᴴ * H * T = U * diagonal (fun j => (z j : ℂ)) * Uᴴ) ∧
      ∀ n : ℕ, ((P * H) ^ (n + 1)).trace = ∑ j, (z j : ℂ) ^ (n + 1) := by
  let R := Tᴴ * H
  have hd : (R * T).PosDef := by
    apply h.conjTranspose_mul_mul_same
    intro a b e
    have f := congrArg (fun x => Tᴴ *ᵥ x) e
    simpa only [mulVec_mulVec, i, one_mulVec] using f
  let U : Sq E := hd.1.eigenvectorUnitary
  let z := hd.1.eigenvalues
  let A := diagonal (fun j => (z j : ℂ))
  have u : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have v : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have d : R * T = U * A * Uᴴ := hd.1.spectral_theorem
  refine ⟨z, hd.eigenvalues_pos, ⟨U, u, v, d⟩, ?_⟩
  have w : P * H = T * R := by rw [← p, Matrix.mul_assoc]
  have q (k : ℕ) : (T * R) ^ k * T = T * (R * T) ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← Matrix.mul_assoc _ T R, ih]
      simp only [Matrix.mul_assoc]
  have ep (k : ℕ) : (R * T) ^ k = U * A ^ k * Uᴴ := by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, v]
    | succ k ih =>
      rw [pow_succ, ih, d, pow_succ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ Uᴴ U, u, Matrix.mul_one, Matrix.mul_assoc U]
  intro n
  rw [w, pow_succ, ← Matrix.mul_assoc, q, Matrix.trace_mul_cycle,
    ← pow_succ', ep, Matrix.trace_mul_cycle, u, Matrix.one_mul]
  exact diagonal_trace z (n + 1)

end ExteriorPowers

#print axioms ExteriorPowers.compression_power

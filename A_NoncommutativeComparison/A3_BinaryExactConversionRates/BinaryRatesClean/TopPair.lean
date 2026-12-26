import MatrixValues

noncomputable section
namespace ExteriorPowers
open PeakForms TraceStates JointGrid SingleSign Matrix QCert
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

theorem trace_eigen_power {I : Type} [Fintype I] [DecidableEq I] {H : Sq I}
    (h : H.IsHermitian) (n : ℕ) :
    (H ^ n).trace = ((diagonal (fun i => (h.eigenvalues i : ℂ))) ^ n).trace := by
  let U : Sq I := h.eigenvectorUnitary
  let A := diagonal (fun i => (h.eigenvalues i : ℂ))
  have u : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have v : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have e : H = U * A * Uᴴ := h.spectral_theorem
  have step (k : ℕ) : H ^ k = U * A ^ k * Uᴴ := by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, v]
    | succ k ih =>
      rw [pow_succ, ih, e, pow_succ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ Uᴴ U, u, Matrix.mul_one, Matrix.mul_assoc U]
  rw [step n, Matrix.trace_mul_cycle, u, Matrix.one_mul]

variable {L : Type} {M : ∀ X : Packet L, Sq X.D}

theorem top_from_powers (X : Packet L) [Nonempty X.D] (h : (M X).PosDef)
    (z : X.D → ℝ) (pz : ∀ i, 0 < z i)
    (e : ∀ n : ℕ, (M X ^ (n+1)).trace =
      ((diagonal (fun i => (z i : ℂ))) ^ (n+1)).trace) :
    topValue M 1 X = peak z := by
  rw [top_eigen X h, Real.rpow_one]
  obtain ⟨a, ha⟩ := powers_unique h.eigenvalues_pos pz (fun n => by
    simpa only [trace_eigen_power h.1, diagonal_trace] using e n)
  exact peak_transport a ha

theorem top_sum (m : Compatible M) (X Y : Packet L) [Nonempty X.D] [Nonempty Y.D] :
    topValue M 1 (X.sum Y) = max (topValue M 1 X) (topValue M 1 Y) := by
  have : Nonempty (X.sum Y).D := inferInstanceAs (Nonempty (X.D ⊕ Y.D))
  rw [top_eigen X (m.pos X), top_eigen Y (m.pos Y), Real.rpow_one, Real.rpow_one, ← peak_sum]
  refine top_from_powers (X.sum Y) (m.pos _) (Sum.elim (m.pos X).1.eigenvalues
    (m.pos Y).1.eigenvalues) ?_ ?_
  · rintro (i|j)
    · exact (m.pos X).eigenvalues_pos i
    · exact (m.pos Y).eigenvalues_pos j
  · intro n
    rw [m.add X Y]
    exact (blocks_trace (M X) (M Y) (n+1)).trans ((congrArg₂ (· + ·)
      (trace_eigen_power (m.pos X).1 (n+1)) (trace_eigen_power (m.pos Y).1 (n+1))).trans
      (sum_trace _ _ _).symm)

theorem top_product (m : Compatible M) (X Y : Packet L) [Nonempty X.D] [Nonempty Y.D]
    (h : M (X.prod Y) = M X ⊗ₖ M Y) :
    topValue M 1 (X.prod Y) = topValue M 1 X * topValue M 1 Y := by
  have : Nonempty (X.prod Y).D := inferInstanceAs (Nonempty (X.D × Y.D))
  rw [top_eigen X (m.pos X), top_eigen Y (m.pos Y), Real.rpow_one, Real.rpow_one,
    ← peak_prod (m.pos X).eigenvalues_pos (m.pos Y).eigenvalues_pos]
  refine top_from_powers (X.prod Y) (m.pos _) (fun i : X.D × Y.D =>
    (m.pos X).1.eigenvalues i.1 * (m.pos Y).1.eigenvalues i.2) ?_ ?_
  · exact fun i => mul_pos ((m.pos X).eigenvalues_pos i.1) ((m.pos Y).eigenvalues_pos i.2)
  · intro n
    rw [h]
    exact (kron_trace (M X) (M Y) (n+1)).trans ((congrArg₂ (· * ·)
      (trace_eigen_power (m.pos X).1 (n+1)) (trace_eigen_power (m.pos Y).1 (n+1))).trans
      (product_trace _ _ _).symm)

end ExteriorPowers

#print axioms ExteriorPowers.trace_eigen_power
#print axioms ExteriorPowers.top_from_powers
#print axioms ExteriorPowers.top_sum
#print axioms ExteriorPowers.top_product

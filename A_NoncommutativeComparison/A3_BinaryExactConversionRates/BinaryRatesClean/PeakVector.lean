import RayTransfer

noncomputable section
namespace CircleLimits
open Matrix QCert JointGrid SingleSign PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder

variable {L : Type} {M : ∀ W : Packet L, Sq W.D}

theorem peak_vector (X : Packet L) [Nonempty X.D] (h : (M X).PosDef) :
    ∃ x : X.D → ℂ, star x ⬝ᵥ x = 1 ∧ (topValue M 1 X • (M X)⁻¹) *ᵥ x = x := by
  obtain ⟨i, hi⟩ := peak_attained h.1.eigenvalues
  have e := h.1.eigenvectorBasis.inner_eq_ite i i
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, ite_eq_left rfl] at e
  refine ⟨h.1.eigenvectorBasis i, e, ?_⟩
  rw [top_eigen X h, Real.rpow_one, hi, smul_mulVec, ← mulVec_smul,
    ← h.1.mulVec_eigenvectorBasis, mulVec_mulVec,
    nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit), one_mulVec]

theorem trace_top (m : Compatible M) (X : Packet L) [Nonempty X.D] :
    (M X).trace.re ≤ (Fintype.card X.D : ℝ) * topValue M 1 X := by
  have h := m.pos X
  have t := trace_eigen_power h.1 1
  rw [pow_one, pow_one, trace_diagonal] at t
  rw [t, Complex.re_sum, top_eigen X h, Real.rpow_one]
  exact (peak_bounds h.eigenvalues_pos).2

end CircleLimits

#print axioms CircleLimits.peak_vector
#print axioms CircleLimits.trace_top

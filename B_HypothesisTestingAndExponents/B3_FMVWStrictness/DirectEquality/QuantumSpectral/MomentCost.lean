import QuantumSpectral.OrbitFlat
import QuantumSpectral.OrbitTrace

/-! The rank of a second moment is a lower bound for any uniform
squared evaluation constant on the generating set. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

theorem moment_cost {d : ℕ} {G : Set (Space d)} {P : Mat (Fin d × Fin d)} {C : ℝ}
    (hC : 0 ≤ C) (hp : P.PosSemidef)
    (hc : P ∈ convexHull ℝ ((fun g => vecMulVec (flat g) (star (flat g))) '' G))
    (h : ∀ (v : Fin d × Fin d → ℂ) (g : Space d), g ∈ G →
      ‖star v ⬝ᵥ flat g‖^2 ≤ C * (star v ⬝ᵥ P *ᵥ v).re) :
    (P.rank : ℝ) ≤ C := by
  obtain ⟨Q, eq, et⟩ := projection_trace P
  let R := 1 - P * Q
  have rz : R * P = 0 := by unfold R; rw [Matrix.sub_mul, eq, one_mul, sub_self]
  have e : (Rᴴ * R * P).trace.re = 0 := by rw [Matrix.mul_assoc, rz, mul_zero]; simp
  suffices -C ≤ ((-Q) * P).trace.re by
    rwa [Matrix.neg_mul, trace_neg, et, Complex.neg_re, Complex.natCast_re, neg_le_neg_iff] at this
  refine trace_face hc (Rᴴ * R) (-Q) (-C) ?_ e
  rintro _ ⟨g, hg, rfl⟩
  let z := flat g
  have rt : ((Rᴴ * R) * vecMulVec z (star z)).trace = star (R *ᵥ z) ⬝ᵥ R *ᵥ z := by
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, ← mulVec_mulVec,
      dotProduct_mulVec, star_mulVec]
  rw [rt]
  have nn := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (R *ᵥ z))
  refine ⟨nn.1, fun hz => ?_⟩
  have zero := dotProduct_star_self_eq_zero.mp (show star (R *ᵥ z) ⬝ᵥ R *ᵥ z = 0 from
    Complex.ext hz nn.2.symm)
  have pr : P *ᵥ (Q *ᵥ z) = z := by
    unfold R at zero
    rwa [sub_mulVec, one_mulVec, sub_eq_zero, ← mulVec_mulVec, eq_comm] at zero
  have t : (star (Q *ᵥ z) ⬝ᵥ z).re = (Q *ᵥ z ⬝ᵥ star z).re := by
    rw [star_dotProduct, Complex.star_def, Complex.conj_re, dotProduct_comm]
  rw [Matrix.neg_mul, trace_neg, Complex.neg_re, neg_le_neg_iff, mul_vecMulVec,
    trace_vecMulVec, ← t]
  have pos := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg (Q *ᵥ z))).1
  have bound := h (Q *ᵥ z) g hg
  rw [pr] at pos bound
  rcases pos.eq_or_lt with hz | hp'
  · exact hz.ge.trans hC
  apply (mul_le_mul_iff_left₀ hp').mp
  rw [← pow_two]
  exact (pow_le_pow_left₀ hp'.le (Complex.re_le_norm _) 2).trans bound

end QuantumSpectral

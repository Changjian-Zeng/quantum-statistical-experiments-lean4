import LeastQuantum
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
variable {H : Type} [Fintype H] [DecidableEq H] {A B : Mat H}

theorem sep_cancel {U X Y : Mat H} (hu : U * Uᴴ = 1) (e : X * U = Y * U) : X = Y := by
  have g := congrArg (· * Uᴴ) e
  rwa [Matrix.mul_assoc,Matrix.mul_assoc,hu,Matrix.mul_one,Matrix.mul_one] at g

theorem sep_basis (h : A.IsHermitian) :
    A * h.eigenvectorUnitary.val =
      h.eigenvectorUnitary.val * diagonal (fun i => (h.eigenvalues i : ℂ)) := by
  have diag : A = h.eigenvectorUnitary.val *
      diagonal (fun i => (h.eigenvalues i : ℂ)) * h.eigenvectorUnitary.valᴴ := h.spectral_theorem
  have e := congrArg (· * h.eigenvectorUnitary.val) diag
  rwa [Matrix.mul_assoc _ _ h.eigenvectorUnitary.val,
    show h.eigenvectorUnitary.valᴴ * h.eigenvectorUnitary.val = 1 from h.eigenvectorUnitary.property.1,
    Matrix.mul_one] at e

theorem sep_recover_power (h : A.PosDef) (s : ℝ) (hs : s ≠ 0) :
    spectralPow (pow_positive_matrix h s).isHermitian s⁻¹ = A := by
  let U := h.isHermitian.eigenvectorUnitary.val
  let w := fun i => h.isHermitian.eigenvalues i ^ s
  have a : spectralPow h.isHermitian s * U = U * diagonal (fun i => (w i : ℂ)) :=
    transport_power h.isHermitian (sep_basis h.isHermitian) s
  have e := transport_power (pow_positive_matrix h s).isHermitian (p := w) a s⁻¹
  have f (i : H) : w i ^ s⁻¹ = h.isHermitian.eigenvalues i := by
    rw [show w i = h.isHermitian.eigenvalues i ^ s from rfl,
      ← Real.rpow_mul (h.eigenvalues_pos i).le, mul_inv_cancel₀ hs, Real.rpow_one]
  simp only [f] at e
  exact sep_cancel h.isHermitian.eigenvectorUnitary.property.2
    (e.trans (sep_basis h.isHermitian).symm)

theorem sep_commute_power (h : A.IsHermitian) (c : Commute A B) (s : ℝ) :
    Commute (spectralPow h s) B := by
  let U := h.eigenvectorUnitary.val
  have m : A * (B * U) = B * U * diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    rw [← Matrix.mul_assoc,c.eq,Matrix.mul_assoc,show A * U = _ from sep_basis h,
      Matrix.mul_assoc]
  apply sep_cancel (U := U) h.eigenvectorUnitary.property.2
  rw [Matrix.mul_assoc, transport_power h m s, Matrix.mul_assoc B (spectralPow h s),
    show spectralPow h s * U = _ from transport_power h (sep_basis h) s,
    Matrix.mul_assoc]

theorem sep_commute_iff (ha : A.PosDef) (hb : B.PosDef) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    Commute (spectralPow ha.isHermitian s) (spectralPow hb.isHermitian t) ↔ Commute A B := by
  constructor
  · intro h
    have l := sep_commute_power (pow_positive_matrix ha s).isHermitian h s⁻¹
    have r := (sep_commute_power (pow_positive_matrix hb t).isHermitian l.symm t⁻¹).symm
    rwa [sep_recover_power ha s hs,sep_recover_power hb t ht] at r
  · intro h
    exact (sep_commute_power hb.isHermitian (sep_commute_power ha.isHermitian h s).symm t).symm

end MultipleDecisions
import Base
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix Unitary
open scoped Kronecker ComplexOrder
namespace QCert

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A U V : Sq I} {E : Sq J}

/-- Real powers defined by the continuous functional calculus. -/
def mpow (A : Sq I) (p : ℝ) : Sq I := cfc (fun x : ℝ => x ^ p) A

def realDiag (d : I → ℝ) : Sq I := diagonal fun i => (d i : ℂ)

theorem spec_eq (h : A.IsHermitian) :
    A = (h.eigenvectorUnitary : Sq I) * realDiag h.eigenvalues *
      (h.eigenvectorUnitary : Sq I)ᴴ := by
  exact h.spectral_theorem

theorem mpow_eq (h : A.IsHermitian) (p : ℝ) :
    mpow A p = (h.eigenvectorUnitary : Sq I) *
      realDiag (fun i => h.eigenvalues i ^ p) * (h.eigenvectorUnitary : Sq I)ᴴ := by
  exact h.cfc_eq (fun x => x ^ p)

/-- An entry joining two distinct eigenvalues vanishes. This works also
    with degenerate eigenspaces, without choosing an ordering of them. -/
theorem diag_intertwine (P : Sq I) (d e : I → ℝ) (f : ℝ → ℝ)
    (h : realDiag d * P = P * realDiag e) :
    realDiag (fun i => f (d i)) * P = P * realDiag (fun j => f (e j)) := by
  ext i j
  have he := congrArg (fun Q : Sq I => Q i j) h
  simp only [realDiag, diagonal_mul, mul_diagonal] at he ⊢
  by_cases hz : P i j = 0
  · rw [hz,mul_zero,zero_mul]
  · rw [mul_comm (P i j)] at he
    have hd : d i = e j := Complex.ofReal_injective (mul_right_cancel₀ hz he)
    rw [hd,mul_comm]

/-- Two unitary diagonalizations give exactly the same function of A. -/
theorem diag_unique (d e : I → ℝ) (f : ℝ → ℝ)
    (hu : Uᴴ * U = 1) (hu' : U * Uᴴ = 1) (hv : Vᴴ * V = 1) (hv' : V * Vᴴ = 1)
    (hd : A = U * realDiag d * Uᴴ) (he : A = V * realDiag e * Vᴴ) :
    U * realDiag (fun i => f (d i)) * Uᴴ =
      V * realDiag (fun j => f (e j)) * Vᴴ := by
  have h1 : Uᴴ * A = realDiag d * Uᴴ := by
    rw [hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have h2 : A * V = V * realDiag e := by
    rw [he, Matrix.mul_assoc _ Vᴴ V, hv, Matrix.mul_one]
  have h3 : realDiag d * (Uᴴ * V) = Uᴴ * V * realDiag e := by
    rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, h2, Matrix.mul_assoc]
  have h4 := diag_intertwine (Uᴴ * V) d e f h3
  calc
    _ = U * (realDiag (fun i => f (d i)) * (Uᴴ * V)) * Vᴴ := by
      simp only [Matrix.mul_assoc, hv', Matrix.mul_one]
    _ = _ := by
      rw [h4, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hu', Matrix.one_mul]

theorem mpow_of_diag (h : A.IsHermitian) (p : ℝ) (d : I → ℝ)
    (hu : Uᴴ * U = 1) (hu' : U * Uᴴ = 1) (hd : A = U * realDiag d * Uᴴ) :
    mpow A p = U * realDiag (fun i => d i ^ p) * Uᴴ := by
  rw [mpow_eq h]
  exact diag_unique h.eigenvalues d (fun x => x ^ p)
    (coe_star_mul_self h.eigenvectorUnitary) (coe_mul_star_self h.eigenvectorUnitary)
    hu hu' (spec_eq h) hd

theorem mpow_posDef (h : A.PosDef) (p : ℝ) : (mpow A p).PosDef := by
  rw [mpow_eq h.1]
  apply (Matrix.IsUnit.posDef_star_right_conjugate_iff
    (Unitary.isUnit_coe (U := h.1.eigenvectorUnitary))).mpr
  apply posDef_diagonal_iff.mpr
  intro i
  exact Complex.pos_iff.mpr ⟨Real.rpow_pos_of_pos (h.eigenvalues_pos i) p,rfl⟩

theorem diag_transpose (U : Sq I) (d : I → ℝ) :
    (U * realDiag d * Uᴴ)ᵀ = Uᴴᵀ * realDiag d * Uᴴᵀᴴ := by
  rw [transpose_mul, transpose_mul, conjTranspose_transpose_eq_transpose_conjTranspose,
    conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [realDiag, diagonal_transpose]

theorem mpow_transpose (h : A.PosDef) (p : ℝ) :
    mpow Aᵀ p = (mpow A p)ᵀ := by
  let W : Sq I := h.1.eigenvectorUnitary
  have hw : Wᴴ * W = 1 := coe_star_mul_self h.1.eigenvectorUnitary
  have hw' : W * Wᴴ = 1 := coe_mul_star_self h.1.eigenvectorUnitary
  rw [mpow_eq h.1 p, diag_transpose]
  refine mpow_of_diag h.transpose.1 p h.1.eigenvalues ?_ ?_ ?_
  · change Wᴴᵀᴴ * Wᴴᵀ = 1
    rw [conjTranspose_transpose_eq_transpose_conjTranspose,
      conjTranspose_conjTranspose, ← transpose_mul, hw, transpose_one]
  · change Wᴴᵀ * Wᴴᵀᴴ = 1
    rw [conjTranspose_transpose_eq_transpose_conjTranspose,
      conjTranspose_conjTranspose, ← transpose_mul, hw', transpose_one]
  · exact (congrArg Matrix.transpose (spec_eq h.1)).trans (diag_transpose _ _)

theorem diag_tensor (U : Sq I) (V : Sq J) (d : I → ℝ) (e : J → ℝ) :
    (U * realDiag d * Uᴴ) ⊗ₖ (V * realDiag e * Vᴴ) =
      (U ⊗ₖ V) * realDiag (fun k => d k.1 * e k.2) * (U ⊗ₖ V)ᴴ := by
  rw [mul_kronecker_mul, mul_kronecker_mul, conjTranspose_kronecker]
  simp only [realDiag, diagonal_kronecker_diagonal, Complex.ofReal_mul]

theorem mpow_tensor (h : A.PosDef) (k : E.PosDef) (p : ℝ) :
    mpow (A ⊗ₖ E) p = mpow A p ⊗ₖ mpow E p := by
  let W : Sq I := h.1.eigenvectorUnitary
  let Z : Sq J := k.1.eigenvectorUnitary
  have hw : Wᴴ * W = 1 := coe_star_mul_self h.1.eigenvectorUnitary
  have hw' : W * Wᴴ = 1 := coe_mul_star_self h.1.eigenvectorUnitary
  have hz : Zᴴ * Z = 1 := coe_star_mul_self k.1.eigenvectorUnitary
  have hz' : Z * Zᴴ = 1 := coe_mul_star_self k.1.eigenvectorUnitary
  have h₁ : (W ⊗ₖ Z)ᴴ * (W ⊗ₖ Z) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hw, hz, one_kronecker_one]
  have h₂ : (W ⊗ₖ Z) * (W ⊗ₖ Z)ᴴ = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hw', hz', one_kronecker_one]
  have hd : A ⊗ₖ E = (W ⊗ₖ Z) *
      realDiag (fun r => h.1.eigenvalues r.1 * k.1.eigenvalues r.2) * (W ⊗ₖ Z)ᴴ :=
    (congrArg₂ (fun M : Sq I => fun N : Sq J => M ⊗ₖ N)
      (spec_eq h.1) (spec_eq k.1)).trans (diag_tensor _ _ _ _)
  rw [mpow_of_diag (h.kronecker k).1 p _ h₁ h₂ hd, mpow_eq h.1, mpow_eq k.1, diag_tensor]
  have he (r : I × J) : (h.1.eigenvalues r.1 * k.1.eigenvalues r.2)^p =
      (h.1.eigenvalues r.1)^p * (k.1.eigenvalues r.2)^p :=
    Real.mul_rpow (h.eigenvalues_pos _).le (k.eigenvalues_pos _).le
  rw [funext he]

end QCert
#print axioms QCert.mpow
#print axioms QCert.realDiag
#print axioms QCert.spec_eq
#print axioms QCert.mpow_eq
#print axioms QCert.diag_intertwine
#print axioms QCert.diag_unique
#print axioms QCert.mpow_of_diag
#print axioms QCert.mpow_posDef
#print axioms QCert.diag_transpose
#print axioms QCert.mpow_transpose
#print axioms QCert.diag_tensor
#print axioms QCert.mpow_tensor

import BridgeAudit

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {M : Sq (Fin n → I)}

/-- The inverse remains in the permutation algebra, including the singular convention. -/
theorem orbit_inv (hm : M ∈ arcOrbit I n) : M⁻¹ ∈ arcOrbit I n := by
  intro σ x y
  let e := Equiv.arrowCongr σ.symm (Equiv.refl I)
  have h : M.submatrix e e = M := Matrix.ext (hm σ)
  change (M⁻¹.submatrix e e) x y = M⁻¹ x y
  rw [← Matrix.inv_submatrix_equiv, h]

/-- The positive square root is equivariant under permutation of tensor factors. -/
theorem orbit_sqrt (hm : M ∈ arcOrbit I n) (hp : M.PosSemidef) :
    CFC.sqrt M ∈ arcOrbit I n := by
  intro σ x y
  let e := Equiv.arrowCongr σ.symm (Equiv.refl I)
  have h : M.submatrix e e = M := Matrix.ext (hm σ)
  have hs : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have k := CFC.sqrt_sq _ (hs.submatrix e).nonneg
  rw [sq, Matrix.submatrix_mul_equiv, CFC.sqrt_mul_sqrt_self M hp.nonneg, h] at k
  exact congrArg (fun A : Sq (Fin n → I) => A x y) k.symm

theorem orbit_inv_sqrt (hm : M ∈ arcOrbit I n) (hp : M.PosSemidef) :
    (CFC.sqrt M)⁻¹ ∈ arcOrbit I n :=
  orbit_inv (orbit_sqrt hm hp)

end WordFixed
#print axioms WordFixed.orbit_inv
#print axioms WordFixed.orbit_sqrt
#print axioms WordFixed.orbit_inv_sqrt

import SpcUnit

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {B G D T : Type} [Fintype B] [DecidableEq B] [Fintype G] [Fintype D]

theorem row_split (U V : G → Sq B) (h : ∑ a, (U a)ᴴ * V a = 1) :
    ∑ r : G × B, vecMulVec (star ((U r.1).row r.2)) ((V r.1).row r.2) = 1 := by
  ext i j
  simpa only [Fintype.sum_prod_type,Matrix.sum_apply,Matrix.mul_apply,Matrix.vecMulVec_apply,
    Pi.star_apply,Matrix.row,conjTranspose_apply] using
    congrArg (fun A : Sq B => A i j) h

omit [DecidableEq B] in
theorem row_kill (U Z : Sq B) (j : B) (h : U * Z = 0) : U.row j ᵥ* Z = 0 := by
  funext k
  exact congrArg (fun A : Sq B => A j k) h

omit [DecidableEq B] in
theorem row_unit (U Z : Sq B) (j : B) (t : ℂ) (h : U * Z = 0) :
    star (t • star (U.row j)) ᵥ* Z = 0 := by
  rw [star_smul,star_star,smul_vecMul,row_kill U Z j h,smul_zero]

omit [DecidableEq B] [Fintype B] in
theorem rank_term (u v : B → ℂ) (s t : ℂ) (hs : 0 < s) (ht : 0 < t) (he : star t = t) :
    (s*t)⁻¹ • vecMulVec (s • u) (star (t • v)) = vecMulVec u (star v) := by
  rw [star_smul,he,smul_vecMulVec,vecMulVec_smul,smul_smul s t,inv_smul_smul₀ (mul_pos hs ht).ne']

end SupportCompletion

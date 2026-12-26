import TargetTest

noncomputable section
namespace TargetForms
open Matrix QCert QuantumCommon BlockDiagMemory CongruentForms RayForms NearForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {D : Type} [Fintype D] [DecidableEq D]

theorem sym_reciprocal {A : Sq D} (ha : A.PosDef) (k : ℕ) :
    symAct A⁻¹ k = (symAct A k)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [symAct_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit),
    symAct_one]

theorem sym_outer (u v : D → ℂ) (k : ℕ) :
    symAct (vecMulVec v (star u)) k = vecMulVec (pureCoord k v) (star (pureCoord k u)) := by
  exact NearForms.sym_outer v u k

theorem pure_pair_power (u v : D → ℂ) (k : ℕ) :
    star (pureCoord k u) ⬝ᵥ pureCoord k v = (star u ⬝ᵥ v)^k := by
  simpa only [symAct_one, Matrix.one_mulVec] using pure_bilinear u v (1 : Sq D) k

end TargetForms
#print axioms TargetForms.sym_reciprocal
#print axioms TargetForms.sym_outer
#print axioms TargetForms.pure_pair_power

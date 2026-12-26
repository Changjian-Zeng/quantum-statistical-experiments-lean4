import AxisSymbol

noncomputable section
namespace SphereCalculus
open Matrix MvPolynomial QCert CircleLimits
set_option maxHeartbeats 1200000

variable {D : Type} [Fintype D] [DecidableEq D]

omit [DecidableEq D] [Fintype D] in
def ambient (f : Poly D) (x : D → ℂ) : Sq D :=
  Matrix.of fun i j => ev x (db i (dz j f))

theorem levi_ambient (f : Poly D) (x : D → ℂ) :
    levi f x = ambient f x - (ev x (rz f)) • (1 : Sq D)
      - vecMulVec (fun i => ev x (db i (rz f))) (star x)
      - vecMulVec x (fun j => ev x (rb (tangL j f))) := by
  ext i j : 1
  have e : db i (tangL j f) = db i (dz j f) -
      ((if i = j then 1 else 0) * rz f + X (Sum.inr j) * db i (rz f)) := by
    simp [tangL, db, Pi.single_apply, eq_comm, add_comm]
  change ev x (tang i (tangL j f)) = _
  rw [tang, e]
  simp only [ambient, Matrix.of_apply, map_sub, map_mul, map_add, ev_Xbar, ev_X,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    vecMulVec_apply, Pi.star_apply, apply_ite (ev x), map_one, map_zero]
  ring

theorem levi_restrict {x y : D → ℂ} (o : star x ⬝ᵥ y = 0) (v : star y ⬝ᵥ y = 1)
    (f : Poly D) :
    quad (levi f x) y = quad (ambient f x) y - (ev x (rz f)).re := by
  have yo : star y ⬝ᵥ x = 0 := by rw [star_dotProduct y x, o, star_zero]
  rw [quad, levi_ambient, sub_mulVec, sub_mulVec, sub_mulVec,
    vecMulVec_mulVec, o, MulOpposite.op_zero, zero_smul, sub_zero, vecMulVec_mulVec,
    smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, yo, smul_zero,
    sub_zero, dotProduct_sub, dotProduct_smul, v, smul_eq_mul, mul_one, Complex.sub_re]
  rfl

end SphereCalculus

#print axioms SphereCalculus.ambient
#print axioms SphereCalculus.levi_ambient
#print axioms SphereCalculus.levi_restrict

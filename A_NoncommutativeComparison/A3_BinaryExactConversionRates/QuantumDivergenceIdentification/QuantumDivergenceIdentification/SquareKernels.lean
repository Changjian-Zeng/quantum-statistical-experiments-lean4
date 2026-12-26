import QuantumDivergenceIdentification.BlockPowers

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder
open WordFixed Real
set_option maxHeartbeats 1600000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem kernel_product (X Y : Rows) (u v : ℝ) :
    atKernel (X.product Y).val u v = atKernel X.val u v ⊗ₖ atKernel Y.val u v := by
  unfold atKernel
  change atAnglePower (X.val 0 ⊗ₖ Y.val 0) u * atAnglePower (X.val 1 ⊗ₖ Y.val 1) v = _
  rw [power_kron (X.state 0).1 (Y.state 0).1,power_kron (X.state 1).1 (Y.state 1).1,
    ← mul_kronecker_mul]

theorem kernel_scale (X : Rows) {p : ℝ} (hp : 0 < p) (u v : ℝ) :
    atKernel (fun i => p • X.val i) u v = p^((u+v)/2) • atKernel X.val u v := by
  unfold atKernel
  rw [angle_scale (X.state 0).1 hp,angle_scale (X.state 1).1 hp,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Real.rpow_add hp,add_div]

theorem kernel_blocks (X Y : Rows) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (u v : ℝ) :
    atKernel (fun i => blk (p • X.val i) (q • Y.val i)) u v =
      blk (p^((u+v)/2) • atKernel X.val u v) (q^((u+v)/2) • atKernel Y.val u v) := by
  rw [← kernel_scale X hp,← kernel_scale Y hq]
  unfold atKernel
  rw [angle_blocks ((X.state 0).1.smul hp.le) ((Y.state 0).1.smul hq.le),
    angle_blocks ((X.state 1).1.smul hp.le) ((Y.state 1).1.smul hq.le),blk_mul]

omit [DecidableEq I] [DecidableEq J] in
theorem moment_kron (M : Sq I) (N : Sq J) (s : ℝ) :
    atMoment (M ⊗ₖ N) s = atMoment M s * atMoment N s := by
  classical
  unfold atMoment
  rw [conjTranspose_kronecker,← mul_kronecker_mul,
    power_kron (posSemidef_self_mul_conjTranspose M) (posSemidef_self_mul_conjTranspose N),
    trace_kronecker,atMoment_trace,atMoment_trace,← Complex.ofReal_mul,
    Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_re]

omit [DecidableEq I] [DecidableEq J] in
theorem moment_blocks (M : Sq I) (N : Sq J) (s : ℝ) :
    atMoment (blk M N) s = atMoment M s + atMoment N s := by
  classical
  unfold atMoment
  rw [blk_star,blk_mul,
    angle_blocks (posSemidef_self_mul_conjTranspose M) (posSemidef_self_mul_conjTranspose N),
    blk_trace,Complex.add_re]

omit [DecidableEq I] in
theorem moment_scale (M : Sq I) {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    atMoment (p^s • M) s = p * atMoment M s := by
  classical
  have e : (p^s * p^s)^((1/s)/2) = p := by
    rw [← Real.rpow_add hp,← Real.rpow_mul hp.le,
      show (s+s)*(1/s/2) = 1 by field_simp; ring,Real.rpow_one]
  unfold atMoment
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    angle_scale (posSemidef_self_mul_conjTranspose M) (by positivity),e,trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul]

theorem kernel_ne (X : Rows) (nx : X.val 0 * X.val 1 ≠ 0)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    atKernel X.val u v ≠ 0 :=
  ((atG_read X.state nx).envelope X.state hu hv).ne

end QuantumDivergenceIdentification

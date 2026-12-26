import PowerTarget

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1550000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def step (B : Matrix O O ℂ) (K : Matrix I I ℂ) (z : I × O) : Matrix O I ℂ :=
  Matrix.of fun x y => B x z.2 * K z.1 y

omit [DecidableEq O] [DecidableEq I] in
theorem step_gram (B : Matrix O O ℂ) (K : Matrix I I ℂ) :
    ∑ z, (step B K z)ᴴ * step B K z = (Bᴴ * B).trace • (Kᴴ * K) := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,trace,diag,Fintype.sum_prod_type,
    Matrix.mul_apply,Matrix.conjTranspose_apply,step,Matrix.of_apply,star_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun o _ => by ring

omit [DecidableEq O] [DecidableEq I] in
theorem step_action (B : Matrix O O ℂ) (K : Matrix I I ℂ) (X : Matrix I I ℂ) :
    ∑ z, step B K z * X * (step B K z)ᴴ = (K * X * Kᴴ).trace • (B * Bᴴ) := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,trace,diag,Fintype.sum_prod_type,
    Matrix.mul_apply,Matrix.conjTranspose_apply,step,Matrix.of_apply,star_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring


def reset (E : Matrix I I ℂ) (A : Matrix O O ℂ) :=
  step (CFC.sqrt A) (CFC.sqrt E)

theorem reset_gram {E : Matrix I I ℂ} {A : Matrix O O ℂ}
    (e : E.PosSemidef) (a : A.PosSemidef) (t : A.trace = 1) :
    ∑ z, (reset E A z)ᴴ * reset E A z = E := by
  rw [reset,step_gram,(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
    (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self _ a.nonneg,
    CFC.sqrt_mul_sqrt_self _ e.nonneg,t,one_smul]

theorem reset_action {E : Matrix I I ℂ} {A : Matrix O O ℂ}
    (e : E.PosSemidef) (a : A.PosSemidef) (X : Matrix I I ℂ) :
    applyFamily (reset E A) X = (X*E).trace • A := by
  rw [applyFamily,reset,step_action,(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ a.nonneg,trace_mul_cycle,trace_mul_comm _ X,
    (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self _ e.nonneg]

def send (E : Matrix I I ℂ) (A : Matrix O O ℂ) :=
  reset (E ⊗ₖ (1 : Matrix Bool Bool ℂ)) (ray north ⊗ₖ A)

theorem send_gram {E : Matrix I I ℂ} {A : Matrix O O ℂ}
    (e : E.PosSemidef) (a : A.PosSemidef) (t : A.trace = 1) :
    ∑ z, (send E A z)ᴴ * send E A z = E ⊗ₖ (1 : Matrix Bool Bool ℂ) :=
  reset_gram (e.kronecker PosSemidef.one) ((posSemidef_vecMulVec_self_star _).kronecker a)
    (by rw [trace_kronecker,t,ray_trace north_unit,one_mul])

theorem send_action {E : Matrix I I ℂ} {A : Matrix O O ℂ}
    (e : E.PosSemidef) (a : A.PosSemidef) (X : Matrix I I ℂ) {t : ℝ} (h : (X*E).trace = t) :
    applyFamily (send E A) (X ⊗ₖ ray north) = t • (ray north ⊗ₖ A) := by
  rw [send,reset_action (A := ray north ⊗ₖ A) (e.kronecker PosSemidef.one)
    ((posSemidef_vecMulVec_self_star _).kronecker a),← mul_kronecker_mul,Matrix.mul_one,
    trace_kronecker,ray_trace north_unit,mul_one,h]
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

end FlagPowers

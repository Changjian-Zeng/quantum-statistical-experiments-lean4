import QuantumCommon.IndexDegreeModes
import QuantumCommon.IndexDegreeCircle

/-! Factorization through order two in a real parameter.
All equalities below are finite algebraic identities. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Coefficients of orders zero, one and two in
`(1+t*u+t²*v)ᴴ * (1+t*X+t²*Y) * (1+t*u+t²*v)` for real `t`. -/
def indexDegree_coeff (u v X Y : Sq ι) : Sq ι × Sq ι × Sq ι :=
  (1, uᴴ + X + u, vᴴ + uᴴ * X + Y + uᴴ * u + X * u + v)

def indexDegree_series (t : ℝ) (X Y : Sq ι) : Sq ι :=
  1 + (t : ℂ) • X + (t : ℂ)^2 • Y

def indexDegree_rest (t : ℝ) (u v X Y : Sq ι) : Sq ι :=
  let A := X + u
  let B := Y + X*u + v
  let C := Y*u + X*v
  let D := Y*v
  (C + uᴴ*B + vᴴ*A) + (t : ℂ) • (D + uᴴ*C + vᴴ*B) +
    (t : ℂ)^2 • (uᴴ*D + vᴴ*C) + (t : ℂ)^3 • (vᴴ*D)

/-- Exact remainder, with the third power of the parameter factored out. -/
theorem indexDegree_expansion (t : ℝ) (u v X Y : Sq ι) :
    let T := indexDegree_coeff u v X Y
    (indexDegree_series t u v)ᴴ * indexDegree_series t X Y * indexDegree_series t u v =
      indexDegree_series t T.2.1 T.2.2 + (t : ℂ)^3 • indexDegree_rest t u v X Y := by
  rw [show (indexDegree_series t u v)ᴴ = indexDegree_series t uᴴ vᴴ by
    simp [indexDegree_series]]
  simp only [indexDegree_coeff,indexDegree_series,indexDegree_rest,Matrix.mul_assoc,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,smul_add]
  module

theorem indexDegree_coeff_inverse (u v X Y : Sq ι) :
    let T := indexDegree_coeff u v X Y
    indexDegree_coeff (-u) (u * u - v) T.2.1 T.2.2 = (1,X,Y) := by
  simp only [indexDegree_coeff,conjTranspose_neg,conjTranspose_sub,conjTranspose_mul,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,neg_neg,Prod.mk.injEq,true_and]
  constructor <;> abel

theorem indexDegree_factor (H C F G D : Sq ι) (hh : H.IsHermitian) {z : ℂ} (hz : ‖z‖ = 1) :
    let p := z • D
    let b := z • (F - H * D) + z^2 • G
    let L := C - Dᴴ * D
    let W := H + p + pᴴ
    let V := C + z • F + (z • F)ᴴ + z^2 • G + (z^2 • G)ᴴ
    indexDegree_coeff p b H L = (1,W,V) ∧
      indexDegree_coeff (-p) (p * p - b) W V = (1,H,L) := by
  intro p b L W V
  have hp : pᴴ * p = Dᴴ * D := by
    dsimp [p]
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      mul_comm (star z) z,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    simp
  have hb : b = z • F - H * p + z^2 • G := by
    dsimp [b,p]
    rw [smul_sub,Matrix.mul_smul]
  have he : indexDegree_coeff p b H L = (1,W,V) := by
    simp only [indexDegree_coeff,hb,conjTranspose_add,conjTranspose_sub,conjTranspose_mul,
      hh.eq,hp,W,V,L,Prod.mk.injEq,true_and]
    constructor <;> abel
  refine ⟨he,?_⟩
  have hi := indexDegree_coeff_inverse p b H L
  rw [he] at hi
  exact hi

def indexDegree_quadratic (A B : Sq ι) (i j : ι) : Polynomial ℂ :=
  Polynomial.C ((1 : Sq ι) i j) + Polynomial.X * Polynomial.C (A i j) +
    Polynomial.X^2 * Polynomial.C (B i j)

omit [Fintype ι] in
theorem indexDegree_quadratic_eval (A B : Sq ι) (z : ℂ) :
    indexDegree_evalMat (indexDegree_quadratic A B) z = 1 + z • A + z^2 • B := by
  ext i j : 1
  simp [indexDegree_evalMat,indexDegree_quadratic]
  ring

/-- Both trial factors are ordinary polynomials in z with constant term one. -/
theorem indexDegree_trials (H F G D : Sq ι) (t : ℝ) :
    ∃ P Q : ι → ι → Polynomial ℂ,
      indexDegree_evalMat P 0 = 1 ∧ indexDegree_evalMat Q 0 = 1 ∧ ∀ z : ℂ,
        let p := z • D
        let b := z • (F - H * D) + z^2 • G
        indexDegree_evalMat P z = indexDegree_series t p b ∧
          indexDegree_evalMat Q z = indexDegree_series t (-p) (p*p-b) := by
  let A := (t : ℂ) • D + (t : ℂ)^2 • (F - H * D)
  refine ⟨indexDegree_quadratic A ((t : ℂ)^2 • G),
    indexDegree_quadratic (-A) ((t : ℂ)^2 • (D*D-G)),?_,?_,?_⟩
  · simp [indexDegree_quadratic_eval]
  · simp [indexDegree_quadratic_eval]
  intro z p b
  simp only [indexDegree_quadratic_eval,indexDegree_series,A,p,b,
    Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_add]
  constructor <;> module

/-- A common pair of trial polynomials works on the entire circle. -/
theorem indexDegree_harmonic (H C F G D : Sq ι) (hh : H.IsHermitian) (t : ℝ) :
    ∃ P Q : ι → ι → Polynomial ℂ,
      indexDegree_evalMat P 0 = 1 ∧ indexDegree_evalMat Q 0 = 1 ∧ ∀ z : ℂ, ‖z‖ = 1 →
        let p := z • D
        let b := z • (F - H * D) + z^2 • G
        let L := C - Dᴴ * D
        let W := H + p + pᴴ
        let V := C + z • F + (z • F)ᴴ + z^2 • G + (z^2 • G)ᴴ
        (indexDegree_evalMat P z)ᴴ * indexDegree_series t H L * indexDegree_evalMat P z =
          indexDegree_series t W V + (t : ℂ)^3 • indexDegree_rest t p b H L ∧
        (indexDegree_evalMat Q z)ᴴ * indexDegree_series t W V * indexDegree_evalMat Q z =
          indexDegree_series t H L + (t : ℂ)^3 • indexDegree_rest t (-p) (p*p-b) W V := by
  obtain ⟨P,Q,hP,hQ,he⟩ := indexDegree_trials H F G D t
  refine ⟨P,Q,hP,hQ,?_⟩
  intro z hz p b L W V
  obtain ⟨hp,hq⟩ := he z
  obtain ⟨hl,hu⟩ := indexDegree_factor H C F G D hh hz
  have e := indexDegree_expansion t p b H L
  have f := indexDegree_expansion t (-p) (p*p-b) W V
  rw [hl] at e
  rw [hu] at f
  rw [hp,hq]
  exact ⟨e,f⟩

theorem indexDegree_series_trace (R H L : Sq ι) (t : ℝ) :
    (R * indexDegree_series t H L).trace.re =
      R.trace.re + t * (R*H).trace.re + t^2 * (R*L).trace.re := by
  simp only [indexDegree_series,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,trace_add,
    trace_smul,smul_eq_mul,Complex.add_re,← Complex.ofReal_pow,Complex.re_ofReal_mul]

theorem indexDegree_series_separation {R A B : Sq (Fin 2)} (hr : State R)
    (ha : A.PosDef) (hb : B.PosDef) (hne : (R*A*B).trace ≠ (R*B*A).trace)
    (H C : Sq (Fin 2)) {t : ℝ} (ht : t ≠ 0) :
    let D := indexDegree_mode (mlog (indexRelative R A)) (mlog (indexRelative R B))
    (R * indexDegree_series t H (C - Dᴴ * D)).trace.re ≠
      (Rᵀ * indexDegree_series t Hᵀ (Cᵀ - Dᵀᴴ * Dᵀ)).trace.re := by
  intro D
  rw [indexDegree_series_trace,indexDegree_series_trace,← transpose_mul,
    trace_transpose,trace_transpose,trace_mul_comm H R]
  exact fun h => indexDegree_log_real_separation hr ha hb hne C
    (mul_left_cancel₀ (pow_ne_zero 2 ht) (add_left_cancel h))

end QuantumCommon

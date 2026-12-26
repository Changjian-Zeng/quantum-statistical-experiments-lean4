import PinDiffSuccess

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}


open JointLift JointGrid
variable {I O E : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] {A B a b : ℝ} {T H : Sq I} {K : E → Matrix O I ℂ}

theorem diff_column (K : E → Matrix O I ℂ) (R : Sq I) (k : ℝ) :
    diffAdj (fun j => k • (K j * R)) 1 = (k*k) • (Rᴴ * diffAdj K 1 * R) := by
  simp only [diffAdj,Matrix.mul_one,conjTranspose_smul,star_trivial,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum,
    Matrix.mul_assoc]

theorem diff_failure (S : E → Sq I) (hs : IsQuantumState T)
    (h : 0 ≤ 1 - diffAdj S 1) :
    ∃ (D : Type) (_ : Fintype D) (F : D → Matrix Unit I ℂ),
      diffAdj F 1 = 1 - diffAdj S 1 ∧
      diffApply F T = (1 - (diffApply S T).trace.re) • (1:Sq Unit) := by
  let Q := relabel (Equiv.punitProd I).symm (Equiv.refl Unit) (partialChannel Unit I)
  let R := CFC.sqrt (1 - diffAdj S 1)
  let F := fun j => Q.kraus j * R
  have g : diffAdj Q.kraus 1 = 1 := by simpa [diffAdj] using Q.trace_preserving
  have d : diffAdj F 1 = 1 - diffAdj S 1 := by
    have p := diff_column Q.kraus R 1
    rw [g,Matrix.mul_one,(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ h] at p
    simpa only [one_smul,one_mul] using p
  refine ⟨Fin Q.krausLen,inferInstance,F,d,?_⟩
  have v := diffAdj_trace F 1 T
  rw [d,Matrix.sub_mul,Matrix.trace_sub,Matrix.one_mul,Matrix.one_mul,diffAdj_trace,Matrix.one_mul,
    hs.2] at v
  have p := (diffApply_pos S hs.1).trace_nonneg
  have z : (((diffApply S T).trace.re:ℝ):ℂ) = (diffApply S T).trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp p).2
  ext i j : 1
  cases i
  cases j
  rw [← z] at v
  simpa [Matrix.trace,Complex.real_smul] using v.symm

theorem diff_row_trace (h : diffAdj K 1 ≤ a • (1:Sq I)) :
    diffApply K 1 ≤ (a * Fintype.card I) • (1:Sq O) := by
  refine (diff_upper (diffApply_pos K Matrix.PosSemidef.one)).trans (diff_id_le ?_)
  have p := diff_trace_mono Matrix.PosSemidef.one h
  rw [← Matrix.one_mul (diffApply K 1),← diffAdj_trace,Matrix.mul_one]
  simpa [Matrix.trace_smul,Complex.smul_re] using p

variable {R : Sq I} {F : E → Matrix Unit I ℂ} {M u v : ℝ}

theorem diff_flag_bounds (p : R * H = 1)
    (lo : exp (-u) • (1:Sq I) ≤ Rᴴ * R) (hi : Rᴴ * R ≤ exp u • (1:Sq I))
    (dim : (Fintype.card I : ℝ) ≤ exp v)
    (l : exp (-r) • (1:Sq I) ≤ diffAdj F 1) (h : diffAdj F 1 ≤ 1)
    (hr : 0 ≤ r) (hv : 0 ≤ v) :
    ∃ W : E → Matrix Unit I ℂ,
      (∀ j, W j * H = (exp (t/2) • (1:Sq Unit)) * F j) ∧
      diffApply W 1 ≤ exp (t + (u+v+r)) • (1:Sq Unit) ∧
      diffAdj W 1 ≤ exp (t + (u+v+r)) • (1:Sq I) ∧
      exp (t - (u+v+r)) • (1:Sq I) ≤ diffAdj W 1 := by
  let W := fun j => exp (t/2) • (F j * R)
  have eq : diffAdj W 1 = exp t • (Rᴴ * diffAdj F 1 * R) := by
    rw [show W = _ from rfl,diff_column,← exp_add,add_halves]
  have k : diffAdj W 1 ≤ exp (t + u) • (1:Sq I) := by
    have c := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same R
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff,Matrix.mul_one] at c
    rw [eq,exp_add,mul_smul]
    exact smul_le_smul_of_nonneg_left (c.trans hi) (exp_pos _).le
  refine ⟨W,fun j => ?_,?_,?_,?_⟩
  · simp only [W,Matrix.smul_mul,Matrix.mul_assoc,p,Matrix.mul_one,Matrix.one_mul]
  · refine (diff_row_trace k).trans (diff_id_le ?_)
    refine (mul_le_mul_of_nonneg_left dim (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  · exact k.trans (diff_id_le (exp_le_exp.mpr (by linarith)))
  · have c := (Matrix.le_iff.mp l).conjTranspose_mul_mul_same R
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at c
    rw [eq]
    have h1 := smul_le_smul_of_nonneg_left
      ((smul_le_smul_of_nonneg_left lo (exp_pos (-r)).le).trans c) (exp_pos t).le
    rw [smul_smul,smul_smul,← exp_add,← exp_add] at h1
    exact (diff_id_le (exp_le_exp.mpr (by linarith))).trans h1

end PinnedRates
#print axioms PinnedRates.diff_column
#print axioms PinnedRates.diff_failure
#print axioms PinnedRates.diff_row_trace
#print axioms PinnedRates.diff_flag_bounds
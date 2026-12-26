import PinDiffBlock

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

def DiffCoupling (H F : Sq I) (t : ℝ) : Prop :=
  ∃ U : Sq I, U * H = H * F ∧ U * Uᴴ ≤ exp t • (1:Sq I) ∧ Uᴴ * U ≤ exp t • (1:Sq I)

def DiffBandScaled (Y : Packet (Option L)) : Prop :=
  ∀ η δ : ℝ, 0 < η → 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∀ σ : Sq (Fin n → Y.D), IsQuantumState σ →
        σ ≤ exp (ε*n) • tensorPowerMat (Y.val none) n →
        ∃ (E : Type) (_ : Fintype E) (G : E → Sq (Fin n → Y.D)) (F : Sq (Fin n → Y.D)),
          let K := fun j => F * G j * F
          diffApply K σ ≤ tensorPowerMat (Y.val none) n ∧
          1-η ≤ (diffApply K σ).trace.re ∧
          diffAdj K 1 ≤ (1:Sq (Fin n → Y.D)) ∧
          diffApply G 1 ≤ exp (δ*n) • (1:Sq (Fin n → Y.D)) ∧
          diffAdj G 1 ≤ exp (δ*n) • (1:Sq (Fin n → Y.D)) ∧
          ∀ i, DiffSlice (tensorPowerMat (Y.val (some i)) n) G (δ*n) ∧
            DiffCoupling (tensorPowerMat (Y.val (some i)) n) F (δ*n)

def DiffCore (Y : Packet (Option L)) : Prop :=
  ∀ η δ : ℝ, 0 < η → 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∀ σ : Sq (Fin n → Y.D), IsQuantumState σ →
        σ ≤ exp (ε*n) • tensorPowerMat (Y.val none) n →
        ∃ (E : Type) (_ : Fintype E) (K : E → Sq (Fin n → Y.D)),
          diffApply K σ ≤ tensorPowerMat (Y.val none) n ∧
          1-η ≤ (diffApply K σ).trace.re ∧
          diffAdj K 1 ≤ (1:Sq (Fin n → Y.D)) ∧
          ∀ i, ∃ V : E → Sq (Fin n → Y.D),
            (∀ j, V j * tensorPowerMat (Y.val (some i)) n =
              tensorPowerMat (Y.val (some i)) n * K j) ∧
            diffApply V 1 ≤ exp (δ*n) • (1:Sq (Fin n → Y.D)) ∧
            diffAdj V 1 ≤ exp (δ*n) • (1:Sq (Fin n → Y.D))


variable {U : Sq I} {V : E → Sq I}

theorem diff_apply_mono (K : E → Matrix O I ℂ) (h : T ≤ H) :
    diffApply K T ≤ diffApply K H := by
  refine Finset.sum_le_sum fun j _ => ?_
  have p := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same (K j)
  rwa [Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff] at p

theorem diff_scale_row (r : diffApply V 1 ≤ exp (4*t) • (1:Sq I))
    (g : U * Uᴴ ≤ exp t • (1:Sq I)) :
    diffApply (fun j => U * V j * U) 1 ≤ exp (6*t) • (1:Sq I) := by
  have e : diffApply (fun j => U * V j * U) 1 = U * diffApply V (U * Uᴴ) * Uᴴ := by
    simp only [diffApply,Matrix.mul_one,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc,
      conjTranspose_mul]
  rw [e]
  have h := diff_apply_mono V g
  have eq : diffApply V (exp t • 1) = exp t • diffApply V 1 := by
    simp only [diffApply,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
  rw [eq] at h
  have a := h.trans (smul_le_smul_of_nonneg_left r (exp_pos _).le)
  rw [smul_smul,← exp_add] at a
  have b := (Matrix.le_iff.mp a).mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul] at b
  refine b.trans ?_
  have d := smul_le_smul_of_nonneg_left g (exp_pos (t+4*t)).le
  rwa [smul_smul,← exp_add,show t + 4*t + t = 6*t by ring] at d

theorem diff_scale_col (r : diffAdj V 1 ≤ exp (4*t) • (1:Sq I))
    (g : Uᴴ * U ≤ exp t • (1:Sq I)) :
    diffAdj (fun j => U * V j * U) 1 ≤ exp (6*t) • (1:Sq I) := by
  have a : diffApply (fun j => (V j)ᴴ) 1 ≤ exp (4*t) • (1:Sq I) := by
    simpa only [diffApply,diffAdj,conjTranspose_conjTranspose] using r
  have h := diff_scale_row (U:=Uᴴ) a (by rwa [conjTranspose_conjTranspose])
  simpa only [diffApply,diffAdj,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc] using h

end PinnedRates
#print axioms PinnedRates.DiffCoupling
#print axioms PinnedRates.DiffBandScaled
#print axioms PinnedRates.DiffCore
#print axioms PinnedRates.diff_apply_mono
#print axioms PinnedRates.diff_scale_row
#print axioms PinnedRates.diff_scale_col

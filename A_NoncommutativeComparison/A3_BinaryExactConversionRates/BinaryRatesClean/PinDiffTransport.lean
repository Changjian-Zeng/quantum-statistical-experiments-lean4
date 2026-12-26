import PinDiffMatrix
import SinglePinGram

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

def diffAmp (J : Type) [DecidableEq J] (K : E → Matrix O I ℂ) :
    E → Matrix (J × O) (J × I) ℂ := fun e => (1 : Sq J) ⊗ₖ K e

variable (J : Type) [Fintype J] [DecidableEq J]

theorem diffAmp_row (K : E → Matrix O I ℂ) :
    diffApply (diffAmp J K) 1 = (1:Sq J) ⊗ₖ diffApply K 1 := by
  simp only [diffApply,diffAmp,conjTranspose_kronecker,conjTranspose_one,Matrix.mul_one,
    ← mul_kronecker_mul,Matrix.one_mul]
  ext ⟨i,j⟩ ⟨u,v⟩ : 1
  simp only [Matrix.sum_apply,kronecker_apply,Finset.mul_sum]

theorem diffAmp_col (K : E → Matrix O I ℂ) :
    diffAdj (diffAmp J K) 1 = (1:Sq J) ⊗ₖ diffAdj K 1 := by
  simp only [diffAdj,diffAmp,conjTranspose_kronecker,conjTranspose_one,Matrix.mul_one,
    ← mul_kronecker_mul,Matrix.one_mul]
  ext ⟨i,j⟩ ⟨u,v⟩ : 1
  simp only [Matrix.sum_apply,kronecker_apply,Finset.mul_sum]

theorem diffAmp_scale (I : Type) [DecidableEq I] (r : ℝ) :
    (1:Sq J) ⊗ₖ (r • (1:Sq I)) = r • (1:Sq (J × I)) := by
  rw [← one_kronecker_one]
  ext ⟨i,j⟩ ⟨u,v⟩ : 1
  simp only [kronecker_apply, Matrix.smul_apply, mul_smul_comm]

theorem diffAmp_change {Φ : CPTPMap I O} {M : Sq O}
    {W : Fin Φ.krausLen → Matrix O I ℂ} (eq : ∀ j, W j * H = M * Φ.kraus j)
    (T : Sq (J × I)) :
    diffApply (diffAmp J W) (((1:Sq J) ⊗ₖ H) * T * ((1:Sq J) ⊗ₖ H)ᴴ) =
      ((1:Sq J) ⊗ₖ M) * (amp J Φ).apply T * ((1:Sq J) ⊗ₖ M)ᴴ := by
  rw [diffApply,amp_sum,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have e : diffAmp J W j * ((1:Sq J) ⊗ₖ H) = ((1:Sq J) ⊗ₖ M) * ((1:Sq J) ⊗ₖ Φ.kraus j) := by
    simp only [diffAmp,← mul_kronecker_mul,eq]
  have f := congrArg Matrix.conjTranspose e
  rw [conjTranspose_mul,conjTranspose_mul] at f
  rw [← Matrix.mul_assoc (diffAmp J W j),← Matrix.mul_assoc (diffAmp J W j),e]
  simp only [Matrix.mul_assoc,f]

def DiffForm (Φ : CPTPMap I O) (H : Sq I) (M : Sq O) (s t : ℝ) : Prop :=
  ∃ (W : Fin Φ.krausLen → Matrix O I ℂ) (a b : ℝ),
    (∀ j, W j * H = M * Φ.kraus j) ∧
    diffApply W 1 ≤ exp b • (1:Sq O) ∧
    (0 < s → diffAdj W 1 ≤ exp a • (1:Sq I)) ∧
    (s < 0 → exp a • (1:Sq I) ≤ diffAdj W 1) ∧
    Signed s ((1-s)*a+s*b) (s*t)

theorem DiffForm.full {Φ : CPTPMap I O} {M : Sq O} (hu : s < 1)
    (h : DiffForm Φ H M s t) : Full Φ H M s t := by
  obtain ⟨W,a,b,eq,row,col,neg,cost⟩ := h
  intro J _ _ T ht
  have r : diffApply (diffAmp J W) 1 ≤ exp b • (1:Sq (J × O)) := by
    rw [diffAmp_row,← diffAmp_scale]
    exact pin_amp_order row
  have c (p : 0 < s) : diffAdj (diffAmp J W) 1 ≤ exp a • (1:Sq (J × I)) := by
    rw [diffAmp_col,← diffAmp_scale]
    exact pin_amp_order (col p)
  have n (p : s < 0) : exp a • (1:Sq (J × I)) ≤ diffAdj (diffAmp J W) 1 := by
    rw [diffAmp_col,← diffAmp_scale]
    exact pin_amp_order (neg p)
  rw [← diffAmp_change J eq]
  exact diff_gauge (ht.mul_mul_conjTranspose_same _) hu r c n cost

def DiffTransport (w : L → ℝ) (Y : Packet (Option L)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η < 1 →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∀ σ : Sq (Fin n → Y.D), IsQuantumState σ →
        σ ≤ exp (ε*n) • tensorPowerMat (Y.val none) n →
        ∃ (z : ℝ≥0) (hz : 0 < z) (_ : (z:ℝ) ≤ η)
          (P Q : Sq (Fin n → Y.D)) (_ : P.PosDef) (_ : Q.PosDef)
          (_ : P + Q = tensorPowerMat (Y.val none) n)
          (Φ : CPTPMap (Fin n → Y.D) ((Fin n → Y.D) ⊕ Unit)),
          Φ.apply σ = fromBlocks P 0 0 ((z:ℝ) • (1:Sq Unit)) ∧
          ∀ i, DiffForm Φ (tensorPowerMat (Y.val (some i)) n)
            (fromBlocks (tensorPowerMat (Y.val (some i)) n) 0 0
              ((diffFlag w hz (C*n)).val (some i))) (w i) (η*n)

theorem DiffTransport.recovery (hw : OpenPowers w) (r : DiffTransport w Y) : DiffRecovery w Y := by
  obtain ⟨C,c,f⟩ := r
  refine ⟨C,c,fun η hη u => ?_⟩
  obtain ⟨ε,e,p⟩ := f η hη u
  refine ⟨ε,e,?_⟩
  filter_upwards [p] with n g
  intro σ hs lin
  obtain ⟨z,hz,le,P,Q,a,b,eq,Φ,t,v⟩ := g σ hs lin
  exact ⟨z,hz,le,P,Q,a,b,eq,Φ,t,fun i => (v i).full (hw i).2.1⟩

end PinnedRates
#print axioms PinnedRates.diffAmp
#print axioms PinnedRates.diffAmp_row
#print axioms PinnedRates.diffAmp_col
#print axioms PinnedRates.diffAmp_scale
#print axioms PinnedRates.diffAmp_change
#print axioms PinnedRates.DiffForm
#print axioms PinnedRates.DiffForm.full
#print axioms PinnedRates.DiffTransport
#print axioms PinnedRates.DiffTransport.recovery

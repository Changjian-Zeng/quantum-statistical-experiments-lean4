import PartialSpectrum

noncomputable section
namespace RegularBridge
open WindowBridge Matrix QuantumCommon QCert Real BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    {S : J → Sq J} {d : J → ℝ}

theorem cancel_spectral (ps : ProjectionFamily S) (hd : ∀ i, 0 < d i) (s : ℝ) :
    (binEval S (fun i => d i ^ (-s/2)))ᴴ * binEval S (fun i => d i ^ s) *
      binEval S (fun i => d i ^ (-s/2)) = 1 := by
  have h (u : J → ℝ) : (binEval S u)ᴴ = binEval S u := by
    simp [binEval,conjTranspose_sum,ps.herm]
  rw [h,spectral_mul ps,spectral_mul ps,binEval,← ps.total]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← rpow_add (hd i),← rpow_add (hd i),show -s/2+s+-s/2 = 0 by ring,
    rpow_zero,one_smul]

omit [DecidableEq D] in
theorem trace_conjugate (P X A : Sq D) :
    (P * (X*A*Xᴴ)).trace = (Xᴴ*P*X*A).trace := by
  rw [Matrix.trace_mul_cycle']
  simp only [Matrix.mul_assoc]

theorem sandwich_partial (ps : ProjectionFamily S) (hd : ∀ i, 0 < d i)
    (s : ℝ) (X : Sq D) (T : Sq (D × J)) :
    let b := binEval S (fun i => d i ^ (-s/2))
    weightedPartial (binEval S (fun j => (d j)^s)) ((X ⊗ₖ b)*T*(X ⊗ₖ b)ᴴ) =
      X * weightedPartial (1:Sq J) T * Xᴴ := by
  intro b
  have e (P : Sq D) :
      (P * weightedPartial (binEval S (fun j => (d j)^s)) ((X ⊗ₖ b)*T*(X ⊗ₖ b)ᴴ)).trace =
        (P * (X * weightedPartial (1:Sq J) T * Xᴴ)).trace := by
    rw [weighted_partial_read,trace_conjugate,trace_conjugate P X,weighted_partial_read,
      conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
      show bᴴ * binEval S (fun i => d i ^ s) * b = 1 from cancel_spectral ps hd s]
  ext i j : 1
  simpa only [Matrix.trace_single_mul,one_smul] using e (Matrix.single j i 1)

def partialChannel (D J : Type) [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] :
    CPTPMap (D × J) D :=
  CPTPMap.ofIsometry (env := J) (1 : Sq (D × J)) (by simp)

theorem partial_apply (T : Sq (D × J)) :
    (partialChannel D J).apply T = weightedPartial (1:Sq J) T := by
  ext a b : 1
  rw [partialChannel,CPTPMap.ofIsometry_apply]
  simp [weightedPartial,Matrix.one_apply,ite_mul]

end RegularBridge
#print axioms RegularBridge.cancel_spectral
#print axioms RegularBridge.trace_conjugate
#print axioms RegularBridge.sandwich_partial
#print axioms RegularBridge.partialChannel
#print axioms RegularBridge.partial_apply

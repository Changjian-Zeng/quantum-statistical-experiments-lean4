import ArcResult

noncomputable section
namespace ArcOrder
open Matrix JointGrid CircleRead WordFixed SlopeForms TargetForms PeakForms RayForms
open CongruentForms QuantumCommon QCert BlockDiagMemory ConsumerResolvent WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2600000

variable {L I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

theorem sample_tensor (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (a : L → Fin 2) (s : L → ℝ) (n : ℕ) :
    sample (blockChart u n) (fcBlock_state hz n) a s = (sample u hz a s).tensor n := by
  unfold sample Packet.tensor
  congr 1
  funext l
  change CFC.sqrt ((blockChart u n).form (a l) (s l)) =
    tensorPowerMat (CFC.sqrt (u.form (a l) (s l))) n
  rw [(blockChart u n).form_restore (fcBlock_state hz n)]
  exact u.root_tensor hz n (a l) (s l)

theorem plus_tensor (X : Packet L) (n : ℕ) :
    plusInput (X.tensor n) = (plusInput X).tensor n := by
  unfold plusInput Packet.tensor
  congr 1
  funext l
  change ((tensorPowerMat (X.val l) n)ᴴ * tensorPowerMat (X.val l) n)⁻¹ =
    tensorPowerMat ((X.val l)ᴴ * X.val l)⁻¹ n
  rw [tensorPowerMat_conjTranspose, tensorPowerMat_mul, ray_inverse (plus_gram_pos (X.hp l))]

theorem minus_tensor (b : L) (X : Packet L) (n : ℕ) :
    minusInput b (X.tensor n) = (minusInput b X).tensor n := by
  unfold minusInput packetOf Packet.tensor
  congr 1
  funext l
  change minusAt b (fun i => tensorPowerMat (X.val i) n) l =
    tensorPowerMat (minusAt b X.val l) n
  by_cases e : l = b
  · rw [e, minus_base, minus_base, sq, sq, tensorPowerMat_mul]
  rw [minus_other _ _ e, minus_other _ _ e, sq, tensorPowerMat_mul,
    ← sq, ray_inverse (square_pd (X.hp l)), tensorPowerMat_mul, tensorPowerMat_mul]

theorem sample_plus_tensor (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (a : L → Fin 2) (s : L → ℝ) (n : ℕ) :
    plusInput (sample (blockChart u n) (fcBlock_state hz n) a s) =
      (plusInput (sample u hz a s)).tensor n := by
  rw [sample_tensor, plus_tensor]

theorem sample_minus_tensor (b : L) (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (a : L → Fin 2) (s : L → ℝ) (n : ℕ) :
    minusInput b (sample (blockChart u n) (fcBlock_state hz n) a s) =
      (minusInput b (sample u hz a s)).tensor n := by
  rw [sample_tensor, minus_tensor]

variable [Fintype L]

theorem pair_tensor_value (i : PhaseLabel (Pairs L)) (X : Packet L) (n : ℕ) (q : ℝ)
    (hq : 0 < q) :
    traceValue (TargetForms.overlap (readOp i) (partner i)) q (X.tensor n) =
      traceValue (TargetForms.overlap (readOp i) (partner i)) q X ^ n :=
  trace_tensor hq (overlap_pos (compatible_read i) (compatible_read (reflect i)))
    (coupled_tensor (compatible_read i) (compatible_read (reflect i))) X n

theorem single_tensor_value (i : PhaseLabel L) (X : Packet L) (n : ℕ) (q : ℝ)
    (hq : 0 < q) :
    traceValue (partner i) q (X.tensor n) = traceValue (partner i) q X ^ n :=
  trace_tensor hq (read_pos (reflect i)) (compatible_read (reflect i)).tensor X n

end ArcOrder
#print axioms ArcOrder.sample_tensor
#print axioms ArcOrder.plus_tensor
#print axioms ArcOrder.minus_tensor
#print axioms ArcOrder.sample_plus_tensor
#print axioms ArcOrder.sample_minus_tensor
#print axioms ArcOrder.pair_tensor_value
#print axioms ArcOrder.single_tensor_value

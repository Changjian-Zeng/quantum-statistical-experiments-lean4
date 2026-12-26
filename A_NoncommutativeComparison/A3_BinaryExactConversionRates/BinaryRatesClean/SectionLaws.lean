import SectionLawsSide

noncomputable section
namespace TargetForms
open Matrix QCert QuantumCommon BlockDiagMemory JointGrid CongruentForms PeakForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000

variable {L : Type} {N M : ∀ W : Packet (Pairs L), Sq W.D}

theorem coupled_add (n : Compatible N) (m : Compatible M) (X Y : Packet L) :
    coupled (secondRead M) (firstRead N) (X.sum Y) =
      fromBlocks (coupled (secondRead M) (firstRead N) X) 0 0
        (coupled (secondRead M) (firstRead N) Y) := by
  have a : firstRead N (X.sum Y) = blk (firstRead N X) (firstRead N Y) :=
    side_read_add n Prod.fst X Y
  have b : secondRead M (X.sum Y) = blk (secondRead M X) (secondRead M Y) :=
    side_read_add m Prod.snd X Y
  have x : (firstRead N X).PosDef := n.pos _
  have y : (firstRead N Y).PosDef := n.pos _
  unfold coupled
  rw [a,b]
  change CFC.sqrt (blk (firstRead N X) (firstRead N Y)) *
    blk (secondRead M X) (secondRead M Y) * CFC.sqrt (blk (firstRead N X) (firstRead N Y)) =
    blk (CFC.sqrt (firstRead N X) * secondRead M X * CFC.sqrt (firstRead N X))
      (CFC.sqrt (firstRead N Y) * secondRead M Y * CFC.sqrt (firstRead N Y))
  rw [form_sqrt_sum x y,blk_mul,blk_mul]

theorem coupled_unitary (n : Compatible N) (m : Compatible M) (X Y : Packet L)
    (U : Matrix Y.D X.D ℂ) (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (link : ∀ i, U * X.val i = Y.val i * U) :
    U * coupled (secondRead M) (firstRead N) X =
      coupled (secondRead M) (firstRead N) Y * U := by
  have a : U * firstRead N X = firstRead N Y * U :=
    side_read_unitary n Prod.fst X Y U hu hv link
  have b : U * secondRead M X = secondRead M Y * U :=
    side_read_unitary m Prod.snd X Y U hu hv link
  have x : (firstRead N X).PosDef := n.pos _
  have y : (firstRead N Y).PosDef := n.pos _
  have e := form_sqrt_unitary x y hu hv a
  unfold coupled
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.mul_assoc _ U,b,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ U,e,← Matrix.mul_assoc]

theorem coupled_tensor (n : Compatible N) (m : Compatible M) (X : Packet L) (k : ℕ) :
    coupled (secondRead M) (firstRead N) (X.tensor k) =
      tensorPowerMat (coupled (secondRead M) (firstRead N) X) k := by
  have a : firstRead N (X.tensor k) = tensorPowerMat (firstRead N X) k :=
    side_read_tensor n Prod.fst X k
  have b : secondRead M (X.tensor k) = tensorPowerMat (secondRead M X) k :=
    side_read_tensor m Prod.snd X k
  have x : (firstRead N X).PosDef := n.pos _
  unfold coupled
  rw [a,b]
  change CFC.sqrt (tensorPowerMat (firstRead N X) k) * tensorPowerMat (secondRead M X) k *
    CFC.sqrt (tensorPowerMat (firstRead N X) k) =
      tensorPowerMat (CFC.sqrt (firstRead N X) * secondRead M X * CFC.sqrt (firstRead N X)) k
  rw [section_sqrt_tensor x,tensorPowerMat_mul,tensorPowerMat_mul]

end TargetForms
#print axioms TargetForms.coupled_add
#print axioms TargetForms.coupled_unitary
#print axioms TargetForms.coupled_tensor
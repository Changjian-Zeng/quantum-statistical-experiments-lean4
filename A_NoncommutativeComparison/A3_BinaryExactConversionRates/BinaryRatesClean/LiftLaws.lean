import PacketBase
import AcrossSum

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
variable {L : Type} {w : L → ℝ}

theorem sum_law (hw : OpenPowers w) : SumLaw w := by
  intro X Y Z T h k
  exact JointLift.across_sum (fun i => (hw i).2.1) h k

theorem flag_law (hw : OpenPowers w) : FlagLaw w := by
  intro a b ha hb
  have e (c : ℝ) (hc : 0 < c) (s : ℝ) :
      JointLift.weight c s (1:Sq Unit) = exp (-s * log c / 2) • (1:Sq Unit) := by
    rw [JointLift.weight,rpow_def_of_pos hc,show log c * (-s/2) = -s * log c / 2 by ring]
  have law := JointLift.across_split (fun i => (hw i).2.1) (fun _ => (1:Sq Unit)) ha hb
  simpa only [e a ha,e b hb,e (a+b) (add_pos ha hb)] using law.symm

end JointGrid
#print axioms JointGrid.sum_law
#print axioms JointGrid.flag_law

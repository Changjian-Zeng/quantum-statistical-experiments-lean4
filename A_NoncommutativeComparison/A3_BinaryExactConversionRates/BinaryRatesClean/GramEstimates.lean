import GramExists
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

theorem envelope_nonneg (h : Ordinary c g) (X : Packet L) (A : Sq X.D) :
    0 ≤ envelope c g X A :=
  Real.sInf_nonneg fun _ u => Bound.nonneg h (Decomp.bound u)

theorem envelope_zero (h : Ordinary c g) (X : Packet L) : envelope c g X 0 = 0 :=
  le_antisymm ((Decomp.zero c g X).upper h) (envelope_nonneg h X _)

theorem envelope_lower {A : Sq X.D} {r : ℝ} (ha : A.PosSemidef)
    (p : ∀ a, Decomp c g X A a → r ≤ a) : r ≤ envelope c g X A :=
  le_csInf (decomp_exists c g X ha) (fun {_} a => p _ a)

theorem envelope_branch (h : Ordinary c g) (u : Branch X) :
    envelope c g X u.gram ≤ u.val c g := (Decomp.single c g u).upper h

end RayForms
#print axioms RayForms.envelope_nonneg
#print axioms RayForms.envelope_zero
#print axioms RayForms.envelope_lower
#print axioms RayForms.envelope_branch

import BoundScale
import RayProduct
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

def Decomp (c : L → ℝ) (g : Packet L → ℝ) (X : Packet L) (A : Sq X.D) (a : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → Branch X),
    A = ∑ i, (f i).gram ∧ (∑ i, (f i).val c g) = a

def envelope (c : L → ℝ) (g : Packet L → ℝ) (X : Packet L) (A : Sq X.D) : ℝ :=
  sInf {a | Decomp c g X A a}

theorem Decomp.bound {a : ℝ} {A : Sq X.D} (p : Decomp c g X A a) : Bound c g X A a := by
  obtain ⟨I,fi,f,x,y⟩ := p
  exact ⟨I,fi,f,x.le,y.le⟩

theorem Decomp.single (c : L → ℝ) (g : Packet L → ℝ) (u : Branch X) :
    Decomp c g X u.gram (u.val c g) :=
  ⟨Unit,inferInstance,fun _ => u,by simp,by simp⟩

theorem Decomp.zero (c : L → ℝ) (g : Packet L → ℝ) (X : Packet L) : Decomp c g X 0 0 :=
  ⟨Empty,inferInstance,Empty.elim,by simp,by simp⟩

theorem Decomp.upper (h : Ordinary c g) {A : Sq X.D} {a : ℝ} (p : Decomp c g X A a) :
    envelope c g X A ≤ a :=
  csInf_le (s := {b | Decomp c g X A b})
    ⟨0,fun _ u => Bound.nonneg h (Decomp.bound u)⟩ p

end RayForms
#print axioms RayForms.Decomp
#print axioms RayForms.envelope
#print axioms RayForms.Decomp.bound
#print axioms RayForms.Decomp.single
#print axioms RayForms.Decomp.zero
#print axioms RayForms.Decomp.upper

import FullEnds
import ShiftScale

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {L D O F I J : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def Across (w : L → ℝ) (A : L → Sq D) (B : L → Sq O) : Prop :=
  ∃ Φ : CPTPMap D O, ∀ i, Full Φ (A i) (B i) (w i) 0

theorem Across.refl (w : L → ℝ) (A : L → Sq D) : Across w A A :=
  ⟨CPTPMap.id D,fun i => full_self (A i) (w i)⟩

variable {w : L → ℝ} {A : L → Sq D} {B : L → Sq O}

theorem Across.trans {C : L → Sq F} (a : Across w A B) (b : Across w B C) :
    Across w A C := by
  obtain ⟨Φ,hΦ⟩ := a
  obtain ⟨Ψ,hΨ⟩ := b
  exact ⟨Ψ.comp Φ,fun i => by simpa only [add_zero] using (hΦ i).trans (hΨ i)⟩

theorem Across.move (a : Across w A B) (hu : ∀ i, w i < 1) (e : I ≃ D) (f : J ≃ O) :
    Across w (fun i => (A i).submatrix e e) (fun i => (B i).submatrix f f) := by
  obtain ⟨Φ,hΦ⟩ := a
  exact ⟨relabel e f Φ,fun i => (hΦ i).move (hu i) e f⟩

theorem Across.left (a : Across w A B) (hu : ∀ i, w i < 1) (C : L → Sq J) :
    Across w (fun i => C i ⊗ₖ A i) (fun i => C i ⊗ₖ B i) := by
  obtain ⟨Φ,hΦ⟩ := a
  exact ⟨amp J Φ,fun i => (hΦ i).push (hu i) (C i)⟩

theorem Across.right (a : Across w A B) (hu : ∀ i, w i < 1) (C : L → Sq J) :
    Across w (fun i => A i ⊗ₖ C i) (fun i => B i ⊗ₖ C i) := by
  simpa only [kron_comm] using
    (a.left hu C).move hu (Equiv.prodComm D J) (Equiv.prodComm O J)

theorem Across.scale (a : Across w A B) (r : L → ℝ) :
    Across w (fun i => r i • A i) (fun i => r i • B i) := by
  obtain ⟨Φ,hΦ⟩ := a
  refine ⟨Φ,?_⟩
  intro i I fi di
  simpa only [smul_kronecker,kronecker_smul] using (hΦ i).weight (r i • (1:Sq I))

end JointGrid
#print axioms JointGrid.Across
#print axioms JointGrid.Across.refl
#print axioms JointGrid.Across.trans
#print axioms JointGrid.Across.move
#print axioms JointGrid.Across.left
#print axioms JointGrid.Across.right
#print axioms JointGrid.Across.scale

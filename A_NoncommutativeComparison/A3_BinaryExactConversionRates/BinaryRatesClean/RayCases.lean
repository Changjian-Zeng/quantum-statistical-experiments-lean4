import RaySeparation
import RaySlot
import RayRedundant
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

open ExteriorPowers

def Concentrated (c : L → ℝ) (i : L) : Prop := ∀ j, j ≠ i → c j = 0

theorem concentrated_trace (h : Ordinary c g) {i : L} (p : Concentrated c i) (X : Packet L) :
    g X = traceValue (slot i) (∑ j,c j) X :=
  (repeat_value h X i p).trans (constant_trace h i (repeatSlot X i) (fun _ => rfl))

def Cases (c : L → ℝ) (g : Packet L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  (∀ i, Concentrated c i →
    traceValue (slot i) (∑ j,c j) X ^ a ≤ traceValue (slot i) (∑ j,c j) Y ^ b) ∧
  ((¬ ∃ i, Concentrated c i) →
    ∃ (I : Type) (M : I → ∀ W : Packet L, Sq W.D),
      (∀ i, Compatible (M i)) ∧
      (CommonPeak c g M ∨ (Expanding g ∧ Resolves c M)) ∧
      ∀ i, traceValue (M i) (∑ j,c j) X ^ a ≤ traceValue (M i) (∑ j,c j) Y ^ b)

theorem cases_blocks [Nonempty Y.D] {a b : ℕ} (h : Ordinary c g)
    (t : Cases c g X Y a b) : g X ^ a ≤ g Y ^ b := by
  by_cases hc : ∃ i, Concentrated c i
  · obtain ⟨i,e⟩ := hc
    rw [concentrated_trace h e X,concentrated_trace h e Y]
    exact t.1 i e
  obtain ⟨I,M,m,p,f⟩ := t.2 hc
  exact blocks_from_peak h m (p.elim id fun z => peak_from_direction h z.1 m z.2) f

variable [DecidableEq L] {w : L → ℝ} {a b : ℕ}
def SplitTests (w : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
    ∀ c g T, Admissible (selected w P) c g T →
      Cases c g (T (trim P X)) (T (trim P Y)) a b

theorem form_of_cases [Nonempty Y.D] (s : SplitTests w X Y a b) :
    FormTests w X Y (fun x y => x^a ≤ y^b) := by
  intro P d hp v f T e
  have : Nonempty (T (trim P Y)).D := by
    rcases e.2 with ⟨_,rfl⟩|⟨_,_,_,rfl⟩ <;> exact ‹Nonempty Y.D›
  exact cases_blocks e.1 (s P hp v f T e)

end RayForms
#print axioms RayForms.Concentrated
#print axioms RayForms.concentrated_trace
#print axioms RayForms.Cases
#print axioms RayForms.cases_blocks
#print axioms RayForms.SplitTests
#print axioms RayForms.form_of_cases

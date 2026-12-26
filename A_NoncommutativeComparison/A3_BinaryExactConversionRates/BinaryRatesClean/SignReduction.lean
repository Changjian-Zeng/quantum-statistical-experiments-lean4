import MinusOrdinary
import StackOrder
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 550000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

variable [DecidableEq L]

def Admissible (w c : L → ℝ) (g : Packet L → ℝ) (T : Packet L → Packet L) : Prop :=
  Ordinary c g ∧ ((PosDegree w c ∧ T = plusInput) ∨
    ∃ b, NegDegree b w c ∧ Expanding g ∧ T = minusInput b)

theorem transform_reading (hw : OpenPowers w) (r : Reading w f)
    (hp : ∀ i, 0 < coeff w f i) :
    ∃ c g T, Admissible w c g T ∧ ∀ X, f X = g (T X) := by
  rcases weight_cases hw r hp with a | ⟨b,h⟩
  · refine ⟨_,_,_,⟨plus_ordinary hw r a.1,Or.inl
      ⟨pos_degree hp (coeff_sum hw r) a,rfl⟩⟩,fun X => ?_⟩
    rw [plus_recover]
  obtain ⟨ord,ex⟩ := minus_ordinary hw r h.1 (hp b) h.2.1
  refine ⟨_,_,_,⟨ord,Or.inr ⟨b,negative_degree hp (coeff_sum hw r) h,ex,rfl⟩⟩,fun X => ?_⟩
  rw [minus_recover]

theorem represent_reading (hw : OpenPowers w) (r : Reading w f) :
    ∃ (P : L → Prop) (_ : DecidablePred P), (∃ i, P i) ∧
      ∃ c g T, Admissible (selected w P) c g T ∧ ∀ X, f X = g (T (trim P X)) := by
  classical
  obtain ⟨P,hP,_,a,ra,h,ha⟩ := positive_support hw r
  obtain ⟨d,v,T,H,e⟩ := transform_reading (selected_open hw P) ra ha
  exact ⟨P,inferInstance,hP,d,v,T,H,fun X => (h X).trans (e _)⟩

def FormTests (w : L → ℝ) (X Y : Packet L) (p : ℝ → ℝ → Prop) : Prop :=
  ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
    ∀ c g T, Admissible (selected w P) c g T →
      p (g (T (trim P X))) (g (T (trim P Y)))

theorem form_check (hw : OpenPowers w) {X Y : Packet L} {p : ℝ → ℝ → Prop}
    (h : FormTests w X Y p) : CheckFamily w X Y p := by
  intro a r
  obtain ⟨P,d,hP,v,u,T,H,e⟩ := represent_reading hw r
  rw [e X,e Y]
  exact h P hP v u T H

end CongruentForms
#print axioms CongruentForms.Admissible
#print axioms CongruentForms.transform_reading
#print axioms CongruentForms.represent_reading
#print axioms CongruentForms.FormTests
#print axioms CongruentForms.form_check

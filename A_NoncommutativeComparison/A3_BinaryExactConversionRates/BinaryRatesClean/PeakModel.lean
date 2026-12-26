import EvalLaw
noncomputable section
namespace PeakForms
open JointGrid SingleSign CongruentForms TraceStates Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1000000
variable {L : Type} {D : ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

structure PeakModel (D : ℝ) (g p : Packet L → ℝ) : Prop where
  eval : EvalLaw D g
  nonneg : ∀ X, 0 ≤ p X
  lower : ∀ X, p X ≤ g X
  upper : ∀ X, g X ≤ (Fintype.card X.D:ℝ) * p X

variable {p : Packet L → ℝ}

theorem PeakModel.pos (h : PeakModel D g p) (X : Packet L) [Nonempty X.D] :
    0 < p X := by
  have a := (h.eval.pos X ‹_›).trans_le (h.upper X)
  exact pos_of_mul_pos_right a (Nat.cast_nonneg _)

theorem PeakModel.nonempty (h : PeakModel D g p) (X : Packet L) (a : 0 < g X) :
    Nonempty X.D := by
  by_contra! e
  exact a.ne' (h.eval.empty X)

variable [Fintype L] {c : L → ℝ}

def spectralValue (c : L → ℝ) (g : Packet L → ℝ) (X : Packet L) :=
  symRadius c g X ^ (∑ i,c i)

theorem peak_model (h : Ordinary c g) :
    PeakModel (∑ i,c i) g (spectralValue c g) := by
  refine ⟨eval_ordinary h,fun X => Real.rpow_nonneg (sym_nonneg h X) _,radius_value h,?_⟩
  intro X
  rcases isEmpty_or_nonempty X.D with e|e
  · rw [ordinary_empty h X,Fintype.card_eq_zero, Nat.cast_zero,zero_mul]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,bound⟩ := ordinary_radius h X
  exact bound

def PeakTest {I : Type*} (p : Packet L → ℝ) (q : I → Packet L → ℝ) : Prop :=
  ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D →
    ∃ i, p X * q i Y ≤ 2 * (p Y * q i X)

end PeakForms
#print axioms PeakForms.PeakModel
#print axioms PeakForms.PeakModel.pos
#print axioms PeakForms.PeakModel.nonempty
#print axioms PeakForms.spectralValue
#print axioms PeakForms.peak_model
#print axioms PeakForms.PeakTest

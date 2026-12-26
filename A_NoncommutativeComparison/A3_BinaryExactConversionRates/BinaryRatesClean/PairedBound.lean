import PureInput
import InversePeak
import TraceControl
import LimitControl
import LevelGrid
import ManyStrict

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open PeakForms Real
variable [Fintype L] {I : Type*} {M : I → ∀ W : Packet L, Sq W.D}

def inverseForm (A : Sq α) (x : α → ℂ) : ℝ :=
  (star x ⬝ᵥ (A⁻¹ *ᵥ x)).re

def JointLimit (v : L → ℝ) (g : Packet L → ℝ)
    (M : I → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D →
    ∃ (x : X.D → ℂ) (z w : ℝ), star x ⬝ᵥ x = 1 ∧
      (z,w) ∈ closure (Set.range (fun i => (inverseForm (M i X) x, (M i Y).trace.re))) ∧
      (symRadius v g X / symRadius v g Y) * z * w / (Fintype.card Y.D : ℝ) ≤ 1

theorem dimension_of_limit (r : Ordinary v g) (m : ∀ i, Compatible (M i))
    (b : JointLimit v g M) : DimensionPeak v g M := by
  intro X Y hx hy
  obtain ⟨x,z,w,unit,t,h⟩ := b X Y hx hy
  have p := (ordinary_top r).pos Y hy
  have d : 0 < (Fintype.card Y.D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨i,hi⟩ := actual_pair (a := symRadius v g X) (u := fun i => inverseForm (M i X) x)
    (v := fun i => (M i Y).trace.re) p d t h
  exact ⟨i,bound_chain (sym_nonneg r X) p.le ((compatible_top (m i)).pos X hx)
    ((compatible_top (m i)).pos Y hy).le d.le (inverse_peak (M := M i) X ((m i).pos X) x unit)
    (trace_peak (m i) Y) hi⟩

theorem limit_simultaneous (r : Ordinary v g) (m : ∀ i, Compatible (M i))
    (b : JointLimit v g M) : FiniteTest v g M :=
  (peak_iff_finite r m).mp ((peak_iff_dimension r m).mpr (dimension_of_limit r m b))

end ExteriorPowers
#print axioms ExteriorPowers.inverseForm
#print axioms ExteriorPowers.JointLimit
#print axioms ExteriorPowers.dimension_of_limit
#print axioms ExteriorPowers.limit_simultaneous

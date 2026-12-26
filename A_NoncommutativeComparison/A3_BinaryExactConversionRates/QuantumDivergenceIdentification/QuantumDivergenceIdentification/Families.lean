import QuantumDivergenceIdentification.UpperFamily
import QuantumDivergenceIdentification.DirectFamily
import QuantumDivergenceIdentification.FixedFamily
import QuantumDivergenceIdentification.SectorOperations

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open JointGrid WordFixed CongruentForms CircleRead ArcOrder RegularBridge WindowBridge PeakForms Real
set_option maxHeartbeats 2000000
open SlopeForms SingleSign TargetForms DiskForms ArcForms
variable {L : Type}

def properFamily := fixedFamily ∪ upperFamily
def sharedFamily := squareFamily ∪ directFamily

theorem proper_ratios (x y : Rows) (m : HasMeet x.val) :
    properValues (chart x) (chart y) x.state y.state = readRatios properFamily x y := by
  rw [properValues,properFamily,readRatios_union,fixed_ratios x y m,upper_ratios]

theorem transfer_meet {x u : Rows} (e : profile x = profile u) (m : HasMeet u.val) :
    HasMeet x.val := e.ge.2.2.2.1 m

theorem left_input (u : Rows) (sh : shape (profile u) = .L) : SectorInput u properFamily := by
  have m : HasMeet u.val := (admissible u).2.1 (Or.inl (shape_left sh).1)
  refine ⟨by simp [sh],by simp [sh],?_,?_⟩
  · rintro f (h|h)
    · exact Or.inr (ordinary_law m (fixed_rule h))
    · exact Or.inr (neg_law m (upper_rule h))
  · intro x y e _
    rw [sh,← proper_ratios x y (transfer_meet e m)]
    rfl

theorem right_input (u : Rows) (sh : shape (profile u) = .R) :
    SectorInput u (reverseFamily properFamily) := by
  have m : HasMeet u.val := (admissible u).2.1 (Or.inr (shape_right sh).2)
  refine ⟨by simp [sh],by simp [sh],?_,?_⟩
  · rintro _ ⟨g,h,rfl⟩
    rcases h with h|h
    · exact Or.inr (ordinary_law m (ordinary_flip (fixed_rule h)))
    · exact Or.inr (neg_law m (ordinary_flip (upper_rule h)))
  · intro x y e _
    rw [sh,reverse_ratios,← proper_ratios _ _ (flipped_meet x (transfer_meet e m))]
    rfl

theorem shared_input (u : Rows) (sh : shape (profile u) = .J) : SectorInput u sharedFamily := by
  have m : HasMeet u.val := by
    have h := (profile_iff (admissible u) (admissible u)).mp le_rfl
    rw [sh] at h
    exact h
  refine ⟨by simp [sh],by simp [sh],?_,?_⟩
  · rintro f (h|h)
    · exact Or.inl h
    · exact Or.inr (ordinary_law m (direct_rule h))
  · intro x y e _
    rw [sh,sharedFamily,readRatios_union,← square_ratios,← direct_ratios _ _ (transfer_meet e m)]
    rfl

def family : Region → Set (Rows → ℝ)
  | .S => equalFamily
  | .L => properFamily
  | .R => reverseFamily properFamily
  | .J => sharedFamily
  | .N => squareFamily
  | _ => ∅

theorem inputs_of_shape (u : Rows) (d : shape (profile u) ≠ .T) (o : shape (profile u) ≠ .O) :
    SectorInput u (family (shape (profile u))) := by
  cases h : shape (profile u) with
  | T => exact (d h).elim
  | O => exact (o h).elim
  | S => exact equal_input u h
  | L => exact left_input u h
  | R => exact right_input u h
  | J => exact shared_input u h
  | N => exact square_input u h

end QuantumDivergenceIdentification

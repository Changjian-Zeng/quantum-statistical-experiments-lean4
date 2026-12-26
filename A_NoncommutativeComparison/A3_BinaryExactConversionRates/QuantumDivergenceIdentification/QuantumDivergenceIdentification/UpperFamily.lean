import QuantumDivergenceIdentification.TraceForms
import QuantumDivergenceIdentification.SectorTests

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

def unitFamily : Set (Rows → ℝ) :=
  {f | ∃ j k : PhaseLabel (Option (Fin 2)), 0 < tableOrder (fun _ => 1) j k ∧
    f = positiveRead id (fun _ => 1) j k}

def upperFamily : Set (Rows → ℝ) :=
  {f | ∃ (K : Type) (_ : Fintype K) (s : K → ℝ) (j k : PhaseLabel (Option (Option K))),
    (∀ l, 0 < s l) ∧ (∀ l, s l < 1) ∧ 0 < tableOrder (anchorWeight s) j k ∧
    f = upperRead s j k}

def reverseFamily (P : Set (Rows → ℝ)) := (fun f => f ∘ flipped) '' P

theorem reverse_ratios (P : Set (Rows → ℝ)) (x y : Rows) :
    readRatios (reverseFamily P) x y = readRatios P (flipped x) (flipped y) := by
  ext r
  constructor
  · rintro ⟨_,⟨f,h,rfl⟩,p,e⟩
    exact ⟨f,h,p,e⟩
  rintro ⟨f,h,p,e⟩
  exact ⟨_,⟨f,h,rfl⟩,p,e⟩

theorem unit_ratios (x y : Rows) :
    unitValues (chart x) (chart y) x.state y.state = readRatios unitFamily x y := by
  ext r
  constructor
  · rintro ⟨j,k,h,p,e⟩
    exact ⟨_,⟨j,k,h,rfl⟩,p,e⟩
  rintro ⟨_,⟨j,k,h,rfl⟩,p,e⟩
  exact ⟨j,k,h,p,e⟩

theorem upper_ratios (x y : Rows) :
    upperValues (chart x) (chart y) x.state y.state = readRatios upperFamily x y := by
  ext r
  constructor
  · rintro ⟨K,d,s,j,k,g,b,h,p,e⟩
    exact ⟨_,⟨K,d,s,j,k,g,b,h,rfl⟩,p,e⟩
  rintro ⟨_,⟨K,d,s,j,k,g,b,h,rfl⟩,p,e⟩
  exact ⟨K,d,s,j,k,g,b,h,p,e⟩

theorem upper_rule {f : Rows → ℝ} (h : f ∈ upperFamily) : OrdinaryReading (-f) := by
  obtain ⟨K,d,s,j,k,_,_,p,rfl⟩ := h
  exact upper_read s j k p

def equalFamily := squareFamily ∪ unitFamily ∪ (upperFamily ∪ reverseFamily upperFamily)

theorem equal_input (u : Rows) (sh : shape (profile u) = .S) : SectorInput u equalFamily := by
  have m : HasMeet u.val := (admissible u).2.1 (Or.inl (shape_equal sh).1)
  refine ⟨by simp [sh],by simp [sh],?_,?_⟩
  · rintro f ((h|⟨j,k,p,rfl⟩)|h|⟨g,h,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (ordinary_law m (positive_read id _ j k p))
    · exact Or.inr (neg_law m (upper_rule h))
    · exact Or.inr (neg_law m (ordinary_flip (upper_rule h)))
  · intro x y _ _
    rw [sh,equalFamily,readRatios_union,readRatios_union,readRatios_union,reverse_ratios,
      ← square_ratios,← unit_ratios,← upper_ratios,← upper_ratios]
    rfl

end QuantumDivergenceIdentification

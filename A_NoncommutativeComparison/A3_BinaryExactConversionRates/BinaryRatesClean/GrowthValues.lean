import LimitNonnegative
import StrictClosure
import AnchorFinite

noncomputable section
namespace ArcOrder
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert


open CircleRead ArcForms PeakForms SlopeForms DiskForms TargetForms SingleSign
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    {R : ℝ}

variable (h : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    (t : HasAnchor B)
include hz hy h t

def growthValues (Z : Fin 2 → Sq I) (B : Fin 2 → Sq O) : Set ℝ :=
  {x | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x = (b:ℝ)/a ∧ 0 < anchorLimit Z B a b}

theorem growth_iff :
    StrictAt Z B R ↔ R ∈ lowerBounds (growthValues Z B) := by
  constructor
  · rintro f x ⟨a,b,ha,hb,rfl,p⟩
    by_contra! e
    exact (anchor_positive hz hy h t ha hb).mp p
      (fun r hr lt => f r hr (lt.trans e))
  intro f r hr lt
  obtain ⟨a,b,ha,hb,c,d⟩ := rate_pair hr lt
  have pos : (0:ℝ) < a := by exact_mod_cast ha
  have k : StrictAt Z B ((b:ℝ)/a) := by
    by_contra e
    exact ((div_lt_iff₀ pos).mpr d).not_ge
      (f ⟨a,b,ha,hb,rfl,(anchor_positive hz hy h t ha hb).mpr e⟩)
  exact k r hr ((lt_div_iff₀ pos).mpr c)

theorem growth_closed (nn : 0 ≤ R) :
    R ∈ closure (blockSlopes (plainBlocks Z B)) ↔
    R ∈ lowerBounds (growthValues Z B) :=
  (strict_closure hz hy nn).symm.trans (growth_iff hz hy h t)

theorem growth_nonempty (ne : B 0 ≠ B 1) : (growthValues Z B).Nonempty := by
  obtain ⟨x,hx⟩ := square_cap hz hy (anchor_overlap hz h.le) (anchor_overlap hy t) ne
  obtain ⟨b,p⟩ := exists_nat_gt (max 0 x)
  obtain ⟨pos,lt⟩ := max_lt_iff.mp p
  have hb : 0 < b := by exact_mod_cast pos
  refine ⟨(b:ℝ)/↑(1:ℕ),1,b,Nat.one_pos,hb,rfl,
    (anchor_positive hz hy h t Nat.one_pos hb).mpr ?_⟩
  simp only [Nat.cast_one, div_one]
  intro g
  exact lt.not_ge (closure_minimal (t := Iic x) (fun _ r => hx r) isClosed_Iic
    ((strict_closure hz hy pos.le).mp g))

theorem growth_optimum (ne : B 0 ≠ B 1) :
    let P := sInf (growthValues Z B)
    IsLUB (blockSlopes (plainBlocks Z B)) P ∧ IsLUB (eventualRates (plainBlocks Z B)) P ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 P) ∧ StrictAt Z B P := by
  have : Nonempty O := by
    by_contra! e
    have a := (hy 0).2
    simp [Matrix.trace] at a
  let P := sInf (growthValues Z B)
  have e := growth_nonempty hz hy h t ne
  have z : 0 ∈ lowerBounds (growthValues Z B) :=
    (growth_iff hz hy h t).mp (fun _ hr lt => (lt.not_ge hr).elim)
  have nn : 0 ≤ P := le_csInf e z
  have low : StrictAt Z B P := (growth_iff hz hy h t).mpr (fun _ r => csInf_le ⟨0,z⟩ r)
  have cap : P ∈ upperBounds (blockSlopes (plainBlocks Z B)) :=
    fun _ g => le_csInf e ((growth_iff hz hy h t).mp
      (strict_from_closed hz hy (subset_closure g)))
  obtain ⟨a,b,c⟩ := strict_limit
    (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)) nn cap low
  exact ⟨a,b,c,low⟩

end ArcOrder
#print axioms ArcOrder.growthValues
#print axioms ArcOrder.growth_iff
#print axioms ArcOrder.growth_closed
#print axioms ArcOrder.growth_nonempty
#print axioms ArcOrder.growth_optimum

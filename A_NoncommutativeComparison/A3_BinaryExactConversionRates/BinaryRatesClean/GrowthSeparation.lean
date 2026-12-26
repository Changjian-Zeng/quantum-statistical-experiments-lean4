import GrowthValues
import ProperTables
import AnchorWitness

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

theorem growth_open {x : ℝ} (e : x ∈ growthValues Z B) :
    ∃ y ∈ growthValues Z B, y < x := by
  by_contra! c
  have f := (growth_iff hz hy h t).mpr (show x ∈ lowerBounds (growthValues Z B)
    from fun y g => c y g)
  obtain ⟨a,b,p,q,rfl,w⟩ := e
  exact (anchor_positive hz hy h t p q).mp w f

theorem growth_strict (u : Charts Z) (v : Charts B) :
    (∀ R : ℝ, 0 ≤ R → R ∈ lowerBounds (properValues u v hz hy) → StrictAt Z B R) ↔
      ∀ a b : ℕ, 0 < a → 0 < b → 0 < anchorLimit Z B a b →
        ∃ x ∈ properValues u v hz hy, x < (b:ℝ)/a := by
  constructor
  · intro s a b p q c
    by_contra! e
    exact (anchor_positive hz hy h t p q).mp c
      (s _ (by positivity) (fun x r => e x r))
  intro s R _ g
  apply (growth_iff hz hy h t).mpr
  rintro _ ⟨a,b,p,q,rfl,c⟩
  obtain ⟨y,r,lt⟩ := s a b p q c
  exact (g r).trans lt.le

theorem growth_complete (u : Charts Z) (v : Charts B) (ne : B 0 ≠ B 1) :
    (∀ a b : ℕ, 0 < a → 0 < b → 0 < anchorLimit Z B a b →
        ∃ x ∈ properValues u v hz hy, x < (b:ℝ)/a) ↔
      ((properValues u v hz hy).Nonempty ∧
        sInf (properValues u v hz hy) = sInf (growthValues Z B)) := by
  have j := growth_nonempty hz hy h t ne
  have z := proper_zero hz hy u v h.le t
  have z' : 0 ∈ lowerBounds (growthValues Z B) :=
    (growth_iff hz hy h t).mp (fun _ hr lt => (lt.not_ge hr).elim)
  constructor
  · intro s
    have e : (properValues u v hz hy).Nonempty := by
      obtain ⟨_,a,b,p,q,_,c⟩ := j
      obtain ⟨x,g,_⟩ := s _ _ p q c
      exact ⟨x,g⟩
    refine ⟨e,le_antisymm (le_csInf j ?_) (le_csInf e ?_)⟩
    · rintro _ ⟨a,b,p,q,rfl,c⟩
      obtain ⟨x,g,lt⟩ := s _ _ p q c
      exact (csInf_le ⟨0,z⟩ g).trans lt.le
    · exact proper_closed hz hy u v h.le t
        ((growth_closed hz hy h t (le_csInf j z')).mpr fun _ r => csInf_le ⟨0,z'⟩ r)
  rintro ⟨e,k⟩
  apply (growth_strict hz hy h t u v).mp
  intro R _ p
  have l := le_csInf e p
  rw [k] at l
  exact (growth_iff hz hy h t).mpr fun _ g => l.trans (csInf_le ⟨0,z'⟩ g)

end ArcOrder
#print axioms ArcOrder.growth_open
#print axioms ArcOrder.growth_strict
#print axioms ArcOrder.growth_complete

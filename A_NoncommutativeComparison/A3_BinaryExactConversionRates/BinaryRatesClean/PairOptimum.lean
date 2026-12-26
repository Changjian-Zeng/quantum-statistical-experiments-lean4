import PhaseRateValue
import SupportRateTop

noncomputable section
namespace ArcRates
open SlopeForms ArcForms CircleRead JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1700000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {ρ σ : Sq G} {d R : ℝ}

open scoped ENNReal Classical

def optimumAt (Z : Fin 2 → Sq I) (B : Fin 2 → Sq G) (R : ℝ) : Prop :=
  IsLUB (blockSlopes (plainBlocks Z B)) R ∧
  IsLUB (eventualRates (plainBlocks Z B)) R ∧
  Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 R) ∧
  ∀ r : ℝ, 0 ≤ r → r < R → EventuallyFloor (plainBlocks Z B) r

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))

def finiteValue (u : Charts Z) (v : Charts B) : ℝ :=
  if PairTests Z B then sInf (ArcOrder.allRatios u v hz hy) else 0

def pairValue (u : Charts Z) (v : Charts B) : ℝ≥0∞ :=
  if Z 0 * Z 1 = 0 ∨ B 0 = B 1 then ⊤ else ENNReal.ofReal (finiteValue hz hy u v)

variable (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)

include hz hy

theorem void_optimum (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (ne : B 0 ≠ B 1) (no : ¬ HasMeet Z) :
    optimumAt Z B (sInf (squareValues Z B)) := by
  have e := ArcOrder.square_nonempty Z hy hny ne
  obtain ⟨a,b,c⟩ := void_exact hz hy hnz hny no e
  exact ⟨a,b,c,fun _ => void_rate hz hy hnz hny no (square_infimum hz hnz e).2.1⟩

include h₀ h₁

theorem pair_optimum (hnz : Z 0 * Z 1 ≠ 0) (ne : B 0 ≠ B 1)
    (u : Charts Z) (v : Charts B) : optimumAt Z B (finiteValue hz hy u v) := by
  unfold finiteValue
  split
  next t =>
    have hny := t.2.2.1 hnz
    by_cases hm : HasMeet Z
    · exact ArcOrder.ratio_optimum hz hy hnz hny h₀ h₁ (t.2.2.2 hm) u v ne
    rw [void_ratios hz hy hm u v]
    exact void_optimum hz hy hnz hny ne hm
  next t =>
    obtain ⟨_,_,a,b,c⟩ := pair_failed hz hy t
    exact ⟨a,b,c,fun _ nn lt => (lt.not_ge nn).elim⟩

theorem pair_rate (u : Charts Z) (v : Charts B) :
    CatalystCenterPetz.asymptoticRateOf (plainBlocks Z B) = pairValue hz hy u v := by
  unfold pairValue
  split
  next h => exact (free_rate hz hy h).2
  next h =>
    obtain ⟨hnz,ne⟩ := not_or.mp h
    exact extended_of_limit (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2))
      (pair_optimum hz hy h₀ h₁ hnz ne u v).2.1

theorem pair_independent (u u' : Charts Z) (v v' : Charts B) :
    pairValue hz hy u v = pairValue hz hy u' v' :=
  (pair_rate hz hy h₀ h₁ u v).symm.trans (pair_rate hz hy h₀ h₁ u' v')

end ArcRates
#print axioms ArcRates.optimumAt
#print axioms ArcRates.finiteValue
#print axioms ArcRates.pairValue
#print axioms ArcRates.void_optimum
#print axioms ArcRates.pair_optimum
#print axioms ArcRates.pair_rate
#print axioms ArcRates.pair_independent

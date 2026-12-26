import OverlapLimit
import PhaseRateCancelEqual
import SupportRateNormalizeEnd
import PairOptimum

noncomputable section
namespace ArcRates
open SlopeForms ArcForms CircleRead JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1700000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {ρ σ : Sq G} {d R : ℝ}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    {n m : ℕ}
include hz hy

theorem overlap_cancel (h : overlapBlocks Z B n m) (hn : 0 < n)
    (r : ℝ) (nn : 0 ≤ r) (lt : r < (m:ℝ)/n) : EventuallyFloor (plainBlocks Z B) r := by
  by_cases e : Z 0 = Z 1
  · exact repeated_cancel_ratio hz hy e h hn r nn lt
  by_cases a : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin
  · rcases a.eq_or_lt with p|p
    · exact same_cancel_ratio hz hy e p h hn r nn lt
    · exact strict_cancel_ratio hz hy 0 1 p h hn r nn lt
  by_cases b : LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin
  · exact strict_cancel_ratio hz hy 1 0 (lt_of_le_not_ge b a) h hn r nn lt
  by_cases z : HasMeet Z
  · obtain ⟨D,f,d,L,s,t,p⟩ := normalize_overlap hz hy h
    refine fixed_cancel hz hy s ⟨fun eq => (e eq).elim,?_,fun _ => meet_overlap s t,fun _ => t⟩
      p hn r nn lt
    intro i j sub
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact (a sub).elim
    · exact (b sub).elim
    · exact le_rfl
  exact void_cancel_ratio hz hy z h hn r nn lt

theorem overlap_strict (r : ℝ) :
    CatalystCenterPetz.EventuallyAchievesRate (overlapBlocks Z B) r ↔
      CatalystCenterPetz.EventuallyAchievesRate (plainBlocks Z B) r :=
  strict_reduction (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2))
    (fun _ _ p => overlap_contains_shared (ordinary_shared p))
    (fun _ _ => overlap_cancel hz hy) r

theorem overlap_rate :
    CatalystCenterPetz.asymptoticRateOf (overlapBlocks Z B) =
      CatalystCenterPetz.asymptoticRateOf (plainBlocks Z B) :=
  limit_reduction (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2))
    (fun _ _ p => overlap_contains_shared (ordinary_shared p))
    (fun _ _ => overlap_cancel hz hy)

theorem overlap_formula
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (u : Charts Z) (v : Charts B) :
    CatalystCenterPetz.asymptoticRateOf (overlapBlocks Z B) = pairValue hz hy u v :=
  (overlap_rate hz hy).trans (pair_rate hz hy h₀ h₁ u v)

end ArcRates
#print axioms ArcRates.overlap_cancel
#print axioms ArcRates.overlap_strict
#print axioms ArcRates.overlap_rate
#print axioms ArcRates.overlap_formula

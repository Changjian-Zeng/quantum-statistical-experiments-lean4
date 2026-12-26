import SupportRateMeet
import ArcOptimum

noncomputable section
namespace ArcRates
open ArcOrder SlopeForms QuantumCommon Matrix BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))

include hz hy

theorem finite_blocks (hnz : Z 0 * Z 1 ≠ 0) (ne : B 0 ≠ B 1) :
    BddAbove (blockSlopes (plainBlocks Z B)) := by
  by_cases hny : B 0 * B 1 ≠ 0
  · have t : (1 : ℝ) / 2 ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    refine ⟨atG Z (1/2) (1/2) / atG B (1/2) (1/2), ?_⟩
    intro x hx
    exact (le_div_iff₀ (square_positive hy hny ne)).mpr
      (square_necessary hz hy hnz hny hx _ _ t t)
  · have fail : ¬ PairTests Z B := fun h => hny (h.2.2.1 hnz)
    exact ⟨0, (pair_failed hz hy fail).2.2.1.1⟩

theorem finite_limit (hnz : Z 0 * Z 1 ≠ 0) (ne : B 0 ≠ B 1) :
    let R := sSup (blockSlopes (plainBlocks Z B))
    IsLUB (blockSlopes (plainBlocks Z B)) R ∧ IsLUB (eventualRates (plainBlocks Z B)) R ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 R) := by
  have s := plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)
  have b := finite_blocks hz hy hnz ne
  have p := block_sup_lub s b
  exact ⟨p, (block_lub_iff s).mp p, best_tendsto s b⟩

theorem rate_finite_iff :
    CatalystCenterPetz.asymptoticRateOf (plainBlocks Z B) < ⊤ ↔
      Z 0 * Z 1 ≠ 0 ∧ B 0 ≠ B 1 := by
  constructor
  · intro lt
    exact ⟨fun h => lt.ne (free_rate hz hy (.inl h)).2,
      fun h => lt.ne (free_rate hz hy (.inr h)).2⟩
  · rintro ⟨hnz, ne⟩
    obtain ⟨b, hb⟩ := finite_blocks hz hy hnz ne
    rw [rate_eq_blocks (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2))]
    refine lt_of_le_of_lt (b := ENNReal.ofReal b) (sSup_le ?_) ENNReal.ofReal_lt_top
    rintro _ ⟨r, hr, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hb hr)

theorem rate_top_iff :
    CatalystCenterPetz.asymptoticRateOf (plainBlocks Z B) = ⊤ ↔
      Z 0 * Z 1 = 0 ∨ B 0 = B 1 := by
  refine ⟨fun h => ?_, fun h => (free_rate hz hy h).2⟩
  by_contra f
  exact ((rate_finite_iff hz hy).mpr (not_or.mp f)).ne h

theorem rate_zero_iff :
    CatalystCenterPetz.asymptoticRateOf (plainBlocks Z B) = 0 ↔ ¬ PairTests Z B := by
  have s := plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)
  refine ⟨fun h p => ?_, fun f => (pair_failed hz hy f).2.1⟩
  exact ((positive_iff_floor s).mpr ((pair_positive hz hy).mpr p)).ne' h

theorem rate_positive_finite_iff :
    (0 < CatalystCenterPetz.asymptoticRateOf (plainBlocks Z B) ∧
      CatalystCenterPetz.asymptoticRateOf (plainBlocks Z B) < ⊤) ↔
    PairTests Z B ∧ Z 0 * Z 1 ≠ 0 ∧ B 0 ≠ B 1 := by
  have s := plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)
  exact and_congr ((positive_iff_floor s).trans (pair_positive hz hy)) (rate_finite_iff hz hy)

end ArcRates
#print axioms ArcRates.finite_blocks
#print axioms ArcRates.finite_limit
#print axioms ArcRates.rate_finite_iff
#print axioms ArcRates.rate_top_iff
#print axioms ArcRates.rate_zero_iff
#print axioms ArcRates.rate_positive_finite_iff

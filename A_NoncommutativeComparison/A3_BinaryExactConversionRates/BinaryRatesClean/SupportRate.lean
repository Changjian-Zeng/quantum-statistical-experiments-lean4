import ArcResult
import QuantumCommon.Obstructions

noncomputable section
namespace ArcRates
open SlopeForms QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

theorem meet_crosses (Z : Fin 2 → Sq I) :
    HasMeet Z ↔ Crosses Z Set.univ Set.univ := by
  rw [crosses_self]
  constructor
  · rintro ⟨x, hx, h₀, h₁⟩
    refine ⟨x, ?_, hx⟩
    intro i _
    have h : binFlagProj (Z i) *ᵥ x = x := by
      fin_cases i
      · exact h₀
      · exact h₁
    exact h ▸ (show binFlagProj (Z i) *ᵥ x ∈ LinearMap.range (Z i).mulVecLin from
      arcOrbitProj_mem _ x)
  · rintro ⟨x, hx, ne⟩
    exact ⟨x, ne, arcOrbitProj_fix (hx 0 (Set.mem_univ _)),
      arcOrbitProj_fix (hx 1 (Set.mem_univ _))⟩

theorem support_blocks (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    {n m : ℕ} (h : plainBlocks Z B n m) (hm : 0 < m) : SupportTests Z B := by
  have s := plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)
  exact block_support_tests (fun i => (hz i).1) ((plain_one_iff Z B n).mp (s.down h hm))

theorem support_obstruction (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hf : ¬ SupportTests Z B) (n m : ℕ) : plainBlocks Z B n m ↔ m = 0 := by
  constructor
  · intro h
    exact Nat.eq_zero_of_not_pos fun hm => hf (support_blocks hz hy h hm)
  · rintro rfl
    exact (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)).empty n

theorem support_zero (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hf : ¬ SupportTests Z B) :
    IsLUB (blockSlopes (plainBlocks Z B)) 0 ∧ IsLUB (eventualRates (plainBlocks Z B)) 0 ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 0) := by
  refine strict_limit (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2))
    le_rfl ?_ (fun _ a b => (b.not_ge a).elim)
  rintro _ ⟨n, m, _, h, rfl⟩
  rw [(support_obstruction hz hy hf n m).mp h, Nat.cast_zero, zero_div]

theorem support_zero_extended (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hf : ¬ SupportTests Z B) : CatalystCenterPetz.asymptoticRateOf (plainBlocks Z B) = 0 := by
  have e : plainBlocks Z B = fun _ m => m = 0 :=
    funext fun n => funext fun m => propext (support_obstruction hz hy hf n m)
  rw [e, empty_output_rate_zero]

theorem meet_failed (hm : HasMeet Z) (h₀ : ¬ HasMeet B) : ¬ SupportTests Z B :=
  fun h => h₀ ((meet_crosses B).mpr (h.2.2 _ _ ((meet_crosses Z).mp hm)))

theorem meet_obstruction (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hm : HasMeet Z) (h₀ : ¬ HasMeet B) (n m : ℕ) : plainBlocks Z B n m ↔ m = 0 :=
  support_obstruction hz hy (meet_failed hm h₀) n m

theorem meet_zero (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hm : HasMeet Z) (h₀ : ¬ HasMeet B) :
    IsLUB (blockSlopes (plainBlocks Z B)) 0 ∧ IsLUB (eventualRates (plainBlocks Z B)) 0 ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 0) :=
  support_zero hz hy (meet_failed hm h₀)

theorem meet_zero_extended (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hm : HasMeet Z) (h₀ : ¬ HasMeet B) : CatalystCenterPetz.asymptoticRateOf (plainBlocks Z B) = 0 :=
  support_zero_extended hz hy (meet_failed hm h₀)

end ArcRates
#print axioms ArcRates.meet_crosses
#print axioms ArcRates.support_blocks
#print axioms ArcRates.support_obstruction
#print axioms ArcRates.support_zero
#print axioms ArcRates.support_zero_extended
#print axioms ArcRates.meet_failed
#print axioms ArcRates.meet_obstruction
#print axioms ArcRates.meet_zero
#print axioms ArcRates.meet_zero_extended

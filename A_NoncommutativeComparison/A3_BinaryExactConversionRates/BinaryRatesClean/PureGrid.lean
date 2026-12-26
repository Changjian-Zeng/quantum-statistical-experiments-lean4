import ExteriorConclusion

noncomputable section
namespace ExteriorPowers
open PeakForms JointGrid SingleSign CongruentForms TraceStates Real Matrix QCert QuantumCommon
open BlockDiagMemory WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

def PureChecks {L : Type} [Fintype L] [DecidableEq L] (w : L → ℝ)
    (X Y : Packet L) (a b : ℕ) : Prop :=
  ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
    ∀ c g T, Admissible (selected w P) c g T →
      ∃ (J : Type) (F : J → ∀ W : Packet {i // P i}, Sq W.D),
        (∀ i, Compatible (F i)) ∧ PureTest c g F ∧
        ∀ i, traceValue (F i) (∑ j, c j) (T (trim P X)) ^ a ≤
          traceValue (F i) (∑ j, c j) (T (trim P Y)) ^ b

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r : ℝ} {k₀ a b : ℕ}

def PureGrid (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (k₀ a b : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∃ _ : Fintype (Slots k), ∃ _ : DecidableEq (Slots k),
    PureChecks (powerAt k) (chartPacket u hz hk) (chartPacket v hy hk) a b

theorem level_grid_of_pure {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    (p : PureGrid u v hz hy k₀ a b) : LevelGrid u v hz hy k₀ a b := by
  intro k hk kt
  obtain ⟨f, d, checks⟩ := p k hk kt
  refine ⟨f, d, ?_⟩
  intro P dp hp c g T e
  obtain ⟨J, F, laws, pure, test⟩ := checks P hp c g T e
  exact ⟨J, F, laws, (level_iff_finite e.1 laws).mpr (pure_simultaneous e.1 laws pure), test⟩

theorem rate_of_pure_grid [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : PureGrid u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r*a < b) : EventuallyFloor (plainBlocks Z B) r :=
  rate_of_level_grid hz hy hnz hny h₀ h₁ ha hb hcmp hm (level_grid_of_pure p) hr hab

end ExteriorPowers
#print axioms ExteriorPowers.PureChecks
#print axioms ExteriorPowers.PureGrid
#print axioms ExteriorPowers.level_grid_of_pure
#print axioms ExteriorPowers.rate_of_pure_grid

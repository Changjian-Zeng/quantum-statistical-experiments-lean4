import LevelEquiv

noncomputable section
namespace ExteriorPowers
open PeakForms JointGrid SingleSign CongruentForms TraceStates Real Matrix QCert QuantumCommon
open BlockDiagMemory WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

def LevelChecks {L : Type} [Fintype L] [DecidableEq L] (w : L → ℝ)
    (X Y : Packet L) (a b : ℕ) : Prop :=
  ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
    ∀ c g T, Admissible (selected w P) c g T →
      ∃ (J : Type) (F : J → ∀ W : Packet {i // P i}, Sq W.D),
        (∀ i, Compatible (F i)) ∧ LevelTest c g F ∧
        ∀ i, traceValue (F i) (∑ j, c j) (T (trim P X)) ^ a ≤
          traceValue (F i) (∑ j, c j) (T (trim P Y)) ^ b

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r : ℝ} {k₀ a b : ℕ}

def LevelGrid (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (k₀ a b : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∃ _ : Fintype (Slots k), ∃ _ : DecidableEq (Slots k),
    LevelChecks (powerAt k) (chartPacket u hz hk) (chartPacket v hy hk) a b

theorem matrix_grid_of_level {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    (p : LevelGrid u v hz hy k₀ a b) : MatrixGrid u v hz hy k₀ a b := by
  intro k hk kt
  obtain ⟨f, d, checks⟩ := p k hk kt
  refine ⟨f, d, matrix_tests_of_compatible ?_⟩
  intro P dp hp c g T e
  obtain ⟨J, F, laws, level, test⟩ := checks P hp c g T e
  exact ⟨J, F, laws, (peak_iff_level e.1 laws).mpr level, test⟩

theorem rate_of_level_grid [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : LevelGrid u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r*a < b) : EventuallyFloor (plainBlocks Z B) r :=
  rate_of_matrix_grid hz hy hnz hny h₀ h₁ ha hb hcmp hm (matrix_grid_of_level p) hr hab

end ExteriorPowers
#print axioms ExteriorPowers.LevelChecks
#print axioms ExteriorPowers.LevelGrid
#print axioms ExteriorPowers.matrix_grid_of_level
#print axioms ExteriorPowers.rate_of_level_grid

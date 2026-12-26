import PowerReading
import EmptyRead
import ReadExists
noncomputable section
namespace JointGrid
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

open WordFixed
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {r R : ℝ} {k₀ a b : ℕ}

theorem power_choice {u u' : Charts Z} {v v' : Charts Y}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (Y i)}
    (p : PowerReadings u v hz hy R k₀) : PowerReadings u' v' hz hy R k₀ := by
  intro k h hk f rd
  rw [chart_choice u' u hz hk rd,chart_choice v' v hy hk rd]
  exact p k h hk f rd

theorem power_of_log {u : Charts Z} {v : Charts Y}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (Y i)}
    (hm : HasMeet Y) (p : LogReadings u v hz hy R k₀) : PowerReadings u v hz hy R k₀ := by
  intro k h hk f rd
  let _ := slots_finite hk
  have nb : Nonempty (chartPacket v hy hk).D := v.nonempty hm
  have pos := read_pos (slots_open hk) rd (chartPacket v hy hk)
  rcases (read_nonneg (slots_open hk) rd (chartPacket u hz hk)).eq_or_lt with z|xp
  · rw [← z]
    exact (rpow_pos_of_pos pos R).le
  rw [← log_le_log_iff xp (rpow_pos_of_pos pos R),log_rpow pos]
  simpa only [mul_neg,neg_le_neg_iff] using p k h hk f rd

theorem rate_from_power [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (sq : SquareRate Z Y R) (hm : HasMeet Y)
    {u : Charts Z} {v : Charts Y} (p : PowerReadings u v hz hy R k₀)
    (hr : 0 ≤ r) (lt : r < R) : EventuallyFloor (plainBlocks Z Y) r := by
  obtain ⟨a,b,ha,hb,lo,hi,comp⟩ := square_pair hy hny sq hr lt
  exact rate_of_readings hz hy hnz hny h₀ h₁ ha hb comp hm (power_block hm p hi.le) hr lo

theorem rate_from_log [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (sq : SquareRate Z Y R) (hm : HasMeet Y)
    {u : Charts Z} {v : Charts Y} (p : LogReadings u v hz hy R k₀)
    (hr : 0 ≤ r) (lt : r < R) : EventuallyFloor (plainBlocks Z Y) r :=
  rate_from_power hz hy hnz hny h₀ h₁ sq hm (power_of_log hm p) hr lt

theorem rate_from_charts [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (sq : SquareRate Z Y R) (hm : HasMeet Y)
    (p : ∀ u : Charts Z, Nonempty u.F →
      ∃ v : Charts Y, ∃ k₀ : ℕ, LogReadings u v hz hy R k₀)
    (hr : 0 ≤ r) (lt : r < R) : EventuallyFloor (plainBlocks Z Y) r := by
  obtain ⟨u⟩ := charts_exist Z
  rcases isEmpty_or_nonempty u.F with he|ne
  · exact rate_empty hz hy hnz hny h₀ h₁ sq hm u hr lt
  · obtain ⟨v,k,p⟩ := p u ne
    exact rate_from_log hz hy hnz hny h₀ h₁ sq hm p hr lt

end JointGrid
#print axioms JointGrid.power_choice
#print axioms JointGrid.power_of_log
#print axioms JointGrid.rate_from_power
#print axioms JointGrid.rate_from_log
#print axioms JointGrid.rate_from_charts

import ChartChoice
import ReadRate

noncomputable section
namespace JointGrid
open WordFixed Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge
open scoped MatrixOrder ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {R : ℝ} {k₀ a b : ℕ}
    {u u' : WordFixed.Charts Z} {v v' : WordFixed.Charts Y}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (Y i)}

theorem log_choice (p : LogReadings u v hz hy R k₀) : LogReadings u' v' hz hy R k₀ := by
  intro k h hk f rd
  rw [chart_choice u' u hz hk rd,chart_choice v' v hy hk rd]
  exact p k h hk f rd

theorem block_choice (p : BlockReadings u v hz hy a b k₀) :
    BlockReadings u' v' hz hy a b k₀ := by
  intro k h hk f rd
  rw [chart_choice u' u hz hk rd,chart_choice v' v hy hk rd]
  exact p k h hk f rd

end JointGrid
#print axioms JointGrid.log_choice
#print axioms JointGrid.block_choice

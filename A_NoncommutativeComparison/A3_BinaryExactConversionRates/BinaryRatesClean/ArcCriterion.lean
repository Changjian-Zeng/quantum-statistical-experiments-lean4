import ArcBound
import VariationalRate
noncomputable section
namespace ArcForms
open SlopeForms CircleRead JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {R r : ℝ}

variable {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}

theorem direct_guard (hm : HasMeet B) (u : Charts Z) (v : Charts B) :
    PhaseBound hz hy R ↔ SquareRate Z B R ∧ (Nonempty u.F → DirectRows u v hz hy R) := by
  simp only [guarded_iff hm u v,direct_rows_iff]

theorem direct_closed (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) :
    IsClosed {r : ℝ | DirectRows u v hz hy r} := by
  simp only [direct_rows_iff]
  exact step_closed u v hz hy

theorem direct_choice (hm : HasMeet B) (u : Charts Z) (v : Charts B)
    (u' : Charts Z) (v' : Charts B) :
    (Nonempty u.F → DirectRows u v hz hy R) ↔
      (Nonempty u'.F → DirectRows u' v' hz hy R) := by
  simp only [direct_rows_iff]
  exact guarded_choice hm u v u' v'

theorem direct_limit {u : Charts Z} {v : Charts B} {f : ℕ → ℝ}
    (t : Tendsto f atTop (𝓝 R)) (p : ∀ᶠ n in atTop, DirectRows u v hz hy (f n)) :
    DirectRows u v hz hy R :=
  (direct_closed u v hz hy).mem_of_tendsto t p

end ArcForms
#print axioms ArcForms.direct_guard
#print axioms ArcForms.direct_closed
#print axioms ArcForms.direct_choice
#print axioms ArcForms.direct_limit

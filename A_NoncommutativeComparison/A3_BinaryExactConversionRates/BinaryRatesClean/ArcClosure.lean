import SlopeConclusion
import ArcConclusion

noncomputable section
namespace ArcForms
open Matrix QCert QuantumCommon BlockDiagMemory JointGrid WordFixed SlopeForms CircleRead
open Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {R : ℝ}

theorem step_closed (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) :
    IsClosed {r : ℝ | StepRows u v hz hy r} := by
  apply isClosed_of_closure_subset
  intro r hr
  have keep {L : Type} {F : ∀ W : Packet L, Sq W.D} {a : ℝ} {X Y : Packet L}
      (q : ∀ t, StepRows u v hz hy t → AtSlope t F a X Y) : AtSlope r F a X Y := by
    have c : IsClosed {t : ℝ | AtSlope t F a X Y} := by
      unfold AtSlope
      exact isClosed_le (continuous_id.mul continuous_const) continuous_const
    exact closure_minimal (fun t h => q t h) c hr
  intro K f d n a s h
  constructor
  · intro pos i st pm
    exact keep fun _ t => (t K a s h).1 pos i st pm
  · intro b neg pos i st pm
    exact keep fun _ t => (t K a s h).2 b neg pos i st pm

theorem step_limit {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    {f : ℕ → ℝ} (t : Tendsto f atTop (𝓝 R))
    (q : ∀ᶠ n in atTop, StepRows u v hz hy (f n)) :
    StepRows u v hz hy R :=
  (step_closed u v hz hy).mem_of_tendsto t q

end ArcForms
#print axioms ArcForms.step_closed
#print axioms ArcForms.step_limit

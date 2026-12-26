import SquareClosure
import ArcChoice
import ArcClosure
noncomputable section
namespace ArcForms
open SlopeForms CircleRead JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {R r : ℝ}

variable {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    {u : Charts Z} {v : Charts B}

theorem bound_closed (hm : HasMeet B) :
    IsClosed {x : ℝ | PhaseBound hz hy x} := by
  obtain ⟨a⟩ := charts_exist Z
  obtain ⟨b⟩ := charts_exist B
  simp only [guarded_iff hm a b]
  by_cases n : Nonempty a.F
  · simp only [n, true_implies]
    exact (square_closed Z B).inter (step_closed a b hz hy)
  · simpa only [n, false_implies, and_true] using square_closed Z B

theorem bound_limit (hm : HasMeet B) {f : ℕ → ℝ} (t : Tendsto f atTop (𝓝 R))
    (q : ∀ᶠ n in atTop, PhaseBound hz hy (f n)) : PhaseBound hz hy R :=
  (bound_closed hm).mem_of_tendsto t q

theorem step_bound_limit (hm : HasMeet B) (sq : SquareRate Z B R) {f : ℕ → ℝ}
    (t : Tendsto f atTop (𝓝 R))
    (p : Nonempty u.F → ∀ᶠ n in atTop, StepRows u v hz hy (f n)) :
    PhaseBound hz hy R :=
  (guarded_iff hm u v).mpr ⟨sq,fun n => step_limit t (p n)⟩

end ArcForms
#print axioms ArcForms.bound_closed
#print axioms ArcForms.bound_limit
#print axioms ArcForms.step_bound_limit

import SlopeConclusion
import ArcConclusion

noncomputable section
namespace ArcForms
open Matrix QCert QuantumCommon BlockDiagMemory WordFixed JointGrid SlopeForms CircleRead
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {R : ℝ}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}

theorem guarded_steps (hm : HasMeet B) (u : Charts Z) (v : Charts B) :
    (Nonempty u.F → PhaseTests u v hz hy R) ↔
      (Nonempty u.F → StepRows u v hz hy R) := by
  have : Nonempty v.F := v.nonempty hm
  have bridge (ne : Nonempty u.F) : StepRows u v hz hy R ↔ PhaseTests u v hz hy R :=
    steps_iff (u := u) (v := v)
  exact ⟨fun p ne => (bridge ne).mpr (p ne), fun p ne => (bridge ne).mp (p ne)⟩

theorem guarded_iff (hm : HasMeet B) (u : Charts Z) (v : Charts B) :
    PhaseBound hz hy R ↔ SquareRate Z B R ∧ (Nonempty u.F → StepRows u v hz hy R) :=
  (phase_bound_iff u v).trans (and_congr_right fun _ => guarded_steps hm u v)

theorem chart_inhabited (hz : ∀ i, IsQuantumState (Z i)) (u u' : Charts Z)
    (ne : Nonempty u.F) : Nonempty u'.F := by
  obtain ⟨U, e, _, _⟩ := chart_pair u u' hz
  by_contra! bad
  obtain ⟨i⟩ := ne
  have b := congrArg (fun W : Sq u.F => W i i) e
  simp [Matrix.mul_apply] at b

theorem guarded_choice (hm : HasMeet B) (u : Charts Z) (v : Charts B)
    (u' : Charts Z) (v' : Charts B) :
    (Nonempty u.F → StepRows u v hz hy R) ↔
      (Nonempty u'.F → StepRows u' v' hz hy R) := by
  rw [← guarded_steps hm u v, ← guarded_steps hm u' v']
  have h : PhaseTests u v hz hy R ↔ PhaseTests u' v' hz hy R := phase_iff u' v'
  exact ⟨fun p ne => h.mp (p (chart_inhabited hz u' u ne)),
    fun p ne => h.mpr (p (chart_inhabited hz u u' ne))⟩

end ArcForms

#print axioms ArcForms.guarded_steps
#print axioms ArcForms.guarded_iff
#print axioms ArcForms.chart_inhabited
#print axioms ArcForms.guarded_choice

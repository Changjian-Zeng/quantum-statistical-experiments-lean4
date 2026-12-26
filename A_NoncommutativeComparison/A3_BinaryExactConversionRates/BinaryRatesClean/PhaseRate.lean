import PhaseChoice
import PairOrderIff
import SingleOrderIff
noncomputable section
namespace SlopeForms
open DiskForms
open TargetForms SphereCalculus SphereMoments CircleLimits
open NearForms CommonForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology
open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r R : ℝ} {T : System}
    {u : Charts Z} {v : Charts B}

open CircleRead

def PhaseBound (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (R : ℝ) : Prop :=
  SquareRate Z B R ∧ ∃ (u : Charts Z) (v : Charts B), Nonempty u.F → PhaseTests u v hz hy R

theorem phase_bound_iff {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    (u : Charts Z) (v : Charts B) :
    PhaseBound hz hy R ↔ SquareRate Z B R ∧ (Nonempty u.F → PhaseTests u v hz hy R) := by
  constructor
  · rintro ⟨sq,x,y,p⟩
    refine ⟨sq,fun ne => ?_⟩
    obtain ⟨U,e,_,_⟩ := chart_pair u x hz
    have nx : Nonempty x.F := by
      by_contra! bad
      obtain ⟨i⟩ := ne
      have b := congrArg (fun W : Sq u.F => W i i) e
      simp [Matrix.mul_apply] at b
    exact phase_choice (p nx)
  · exact fun h => ⟨h.1,u,v,h.2⟩

variable [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (hm : HasMeet B)

include hnz hny h₀ h₁ hm

theorem rate_from_phase (p : PhaseBound hz hy R) (hr : 0 ≤ r) (lt : r < R) :
    EventuallyFloor (plainBlocks Z B) r := by
  obtain ⟨sq,u,v,q⟩ := p
  rcases isEmpty_or_nonempty u.F with e|n
  · exact rate_empty hz hy hnz hny h₀ h₁ sq hm u hr lt
  have : Nonempty v.F := v.nonempty hm
  exact rate_from_log hz hy hnz hny h₀ h₁ sq hm (log_of_phase (q n)) hr lt

theorem rate_from_inner_phase (p : ∀ x : ℝ, 0 < x → x < R → PhaseBound hz hy x)
    (hr : 0 ≤ r) (lt : r < R) : EventuallyFloor (plainBlocks Z B) r := by
  obtain ⟨x,l,u⟩ := exists_between lt
  exact rate_from_phase hz hy hnz hny h₀ h₁ hm (p x (hr.trans_lt l) u) hr l

end SlopeForms
#print axioms SlopeForms.PhaseBound
#print axioms SlopeForms.phase_bound_iff
#print axioms SlopeForms.rate_from_phase
#print axioms SlopeForms.rate_from_inner_phase

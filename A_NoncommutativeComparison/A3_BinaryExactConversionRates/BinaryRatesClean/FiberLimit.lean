import SupportBound
import ScalarLimit
import TiltEstimate

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

variable [Fintype L] [Fintype D] [DecidableEq D] {c : L → ℝ} {G : L → Sq D} {x : D → ℂ}

theorem fiber_limit {f : I → ℝ} (hn : ∀ i, 0 ≤ c i) (hd : 0 < ∑ i, c i)
    (g : ∀ i, (G i).PosDef) (z : 0 < a) (v : AllDegrees c G x a)
    (pos : ∀ i, 0 < f i) (w0 : ∃ i, p i = degreePart c)
    (m : Mixes p (fun i => log (f i)))
    (l : Adjusts p (fun i => log (f i)) (degreePart c))
    (b : PeakSection G x p (fun i => log (f i))) :
    ∃ t ∈ closure (Set.range (fun i : {i // p i = degreePart c} => f i.val)), a*t ≤ 1 := by
  refine scalar_limit z (fun i => pos i.val) ?_
  intro ε e
  obtain ⟨i,u,y⟩ := support_actual m l w0 (tilted_bound hn hd g z v b) e
  exact ⟨⟨i,u⟩,y⟩

end CircleLimits
#print axioms CircleLimits.fiber_limit

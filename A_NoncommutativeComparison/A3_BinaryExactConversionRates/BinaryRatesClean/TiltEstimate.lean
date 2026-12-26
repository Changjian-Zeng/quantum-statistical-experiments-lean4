import VectorTest
import GrowthControl
import TiltWeight

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

variable [Fintype L] [Fintype D] [DecidableEq D] {c : L → ℝ} {G : L → Sq D} {x : D → ℂ}

theorem component_nn {A : Sq D} (q : A.PosDef) (m : ℕ) (j : (Fin m → D) → ℂ) :
    0 ≤ component A m j :=
  (Complex.nonneg_iff.mp ((tensorPowerMat_posDef q m).posSemidef.dotProduct_mulVec_nonneg j)).1

theorem tilted_bound (hn : ∀ i, 0 ≤ c i) (hd : 0 < ∑ i, c i) (g : ∀ i, (G i).PosDef)
    (z : 0 < a) (v : AllDegrees c G x a) (f : PeakSection G x p h) :
    NoGap p h (degreePart c) (-log a) := by
  intro y k l
  obtain ⟨C,q,d⟩ := f y k l
  have bound : a ≤ exp (slope (degreePart c) y - k) := by
    apply remove_power z.le (exp_pos _) q (Fintype.card D)
    intro m hm
    obtain ⟨j,u,o⟩ := d m hm
    have i := v m hm j
    rw [u,mul_one] at i
    exact i.trans (tilt_weight hn hd (by positivity) m (fun t => component_nn (g t) m j) o)
  have := log_le_log z bound
  rw [log_exp] at this
  linarith only [this]

end CircleLimits
#print axioms CircleLimits.component_nn
#print axioms CircleLimits.tilted_bound

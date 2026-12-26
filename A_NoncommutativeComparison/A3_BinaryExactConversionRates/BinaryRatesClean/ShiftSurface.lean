import SurfacePolynomial
import UniformDefect
import LogExtend
import LogScale
import KernelFunction

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

variable [DecidableEq D] [Nonempty D]

variable {B : (D → ℂ) → ℝ}

theorem surface_of_shift (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (a : Invariant B) (s : ShiftTest (fun z => Real.log (B z))) (x : D → ℂ) (m : ℕ) :
    SurfaceApprox B x m := by
  intro r hr
  obtain ⟨g,c,v,h⟩ := log_extend b p a
  have st : ShiftTest g := shift_congr (fun z u => (h z u).symm) s
  obtain ⟨ε,e,l⟩ := log_close p m hr
  obtain ⟨δ,d,w⟩ := small_rescale b p ε e
  obtain ⟨n,q,i,j⟩ := (st.and_eventually
    ((uniform_axis c v δ d).and (uniform_defect c v δ d))).exists
  obtain ⟨P,pP,uP,evP,kP⟩ := kernel_poly c n
  have lP : ∀ z, star z ⬝ᵥ z = 1 → |(ev z P).re - Real.log (B z)| ≤ δ := by
    intro z u
    rw [evP, ← h z u]
    exact i z u
  let Q := C (((1+δ)⁻¹ : ℝ) : ℂ) * P
  have cur : Curvature Q := by
    refine rescale_curvature d fun z y u => ?_
    rw [kP _ _ u]
    linarith only [q z y u, (abs_le.mp (j z y u)).1]
  have cq : conjPoly Q = Q := by unfold Q; rw [map_mul,conjPoly_C,pP]; simp
  exact ⟨_,real_continuous Q,fun z _ => real_pos Q z,l _ (w P lP),
    surface_polynomial cq (order_smul _ uP) cur x m⟩

end SphereCalculus
#print axioms SphereCalculus.surface_of_shift

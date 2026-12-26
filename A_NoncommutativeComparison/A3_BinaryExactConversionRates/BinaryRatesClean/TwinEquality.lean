import StepIntegral
import LaurentVector
import TwinOrder
import ReadReflect

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 
variable (k : PhaseLabel L) (W : Packet L)

theorem error_integrable (P A Q : W.D → Polynomial ℂ) :
    Integrable (errorAt k W P A Q) (directions Unit) := by
  apply vector_integrable k (fun i w => flux W P i w - (vecAt A (w ()) + star (vecAt Q (w ()))))
  intro i
  exact (flux_cont W P i).sub (((vec_cont A).comp (continuous_apply ())).add
    ((vec_cont Q).comp (continuous_apply ())).star)

theorem support_step {a b c d r s : ℝ} (u : r - b ≤ s) (v : b ≤ d) (w : a ≤ c) :
    a - s ≤ c + d - r := by linarith

theorem dual_equal (x : W.D → ℂ) : low k W x = dualVal k W x := by
  refine le_antisymm ?_ (dual_lower k W x)
  by_cases n : x = 0
  · subst x
    rw [← read_value]
    simp [dualVal,inverseForm]
  have : Nonempty W.D := by
    by_contra! d
    exact n (Subsingleton.elim _ _)
  have : Nonempty L := ⟨k.pick 0⟩
  obtain ⟨t,r,p,q,h⟩ := step_constants W
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨P,v,u⟩ := low_approx k W x (show 0 < r*ε/2 by positivity)
  obtain ⟨A,Q,z,w⟩ := vector_laurent k (flux W P) (flux_cont W P) (r*ε/2/t) (by positivity)
  have b := step_integral k W p q h P A Q z (error_integrable k W P A Q)
  rw [v] at b
  change (∫ w, errorAt k W P A Q w ∂directions Unit) < _ at w
  have j := low_le k W P
  rw [v] at j
  have bound : low k (twin W) (vecAt Q 0) ≤ labelEnergy (twin W) 0 k.pick Q := low_le k (twin W) Q
  have l := mul_le_mul_of_nonneg_left
    (show low k W x - dualVal k W x ≤ labelEnergy W 0 k.pick P +
        labelEnergy (twin W) 0 k.pick Q - 2 * (vecAt Q 0 ⬝ᵥ x).re by
      exact support_step (dual_support k W x (vecAt Q 0)) bound j) q.le
  apply le_of_mul_le_mul_left _ q
  linarith only [l,b,u,(lt_div_iff₀ p).mp w]

theorem read_twin : readOp k (twin W) = ((readOp k W)⁻¹).map star :=
  twin_matrix k W (dual_equal k W)

#print axioms CircleRead.support_step
end CircleRead
#print axioms CircleRead.error_integrable
#print axioms CircleRead.dual_equal
#print axioms CircleRead.read_twin

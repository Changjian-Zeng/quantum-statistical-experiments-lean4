import SurfaceData
import LiftGreen
import LiftLower
import DifferentialEstimate

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable [DecidableEq D]
variable {B : (D → ℂ) → ℝ} {x : D → ℂ} {m : ℕ}
variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {F T : E →ₗ[ℝ] FieldSpace D}
variable {v : E → C(D → ℂ, D → ℂ)} {k : E → (Fin m → D) → ℂ}

variable {W : C(D → ℂ, D → ℂ)} {H : (D → ℂ) → Sq D}

theorem system_of_surface (a : SurfaceSystem B x m F T v k W H) :
    DifferentialSystem (E := E × ↥(vanishSpace D)) B x m (liftedBase F) (liftedTerm T)
      (fun z => v z.1) (fun z => k z.1) W H := by
  refine ⟨fun j hj => lifted_range (a.base j hj),
    fun n i j c => lifted_lower (a.lower n i j c),
    fun j hj => lifted_lower (a.firstGrade j hj),
    fun z => a.sym z.1,fun z => a.term z.1,a.phase,fun z => a.degree z.1,?_,?_⟩
  · intro z
    obtain ⟨M,hM⟩ := a.fields z.1
    refine ⟨M,fun t ht => ?_⟩
    obtain ⟨w,r,h⟩ := hM t ht
    exact ⟨w,r,lift_green (lifted_eq F T t z _) h⟩
  · intro z j hj
    have e := lifted_eq F T 1 z (wordEval m (k z.1))
    simp only [one_smul] at e
    exact (lift_pairing e B m _).trans (a.dual z.1 j hj)

theorem smooth_of_surface (a : SurfaceTests B x m) : SmoothTests B x m := by
  obtain ⟨E,i,j,F,T,v,k,W,H,g⟩ := a
  exact ⟨E × ↥(vanishSpace D),inferInstance,inferInstance,_,_,_,_,W,H,system_of_surface g⟩

theorem static_of_surface [Nonempty D] (b : Continuous B)
    (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z) (u : star x ⬝ᵥ x = 1) (hm : 0 < m)
    (a : SurfaceApprox B x m) : StaticBound B x m := by
  apply static_of_approx b p u hm
  intro r hr
  obtain ⟨A,c,h,e,g⟩ := a r hr
  exact ⟨A,c,h,e,smooth_of_surface g⟩

end SphereMoments
#print axioms SphereMoments.system_of_surface
#print axioms SphereMoments.smooth_of_surface
#print axioms SphereMoments.static_of_surface

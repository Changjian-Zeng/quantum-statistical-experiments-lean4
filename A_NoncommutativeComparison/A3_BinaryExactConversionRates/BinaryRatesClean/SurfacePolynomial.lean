import TestSpace

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

variable [DecidableEq D] [Nonempty D] {P : Poly D}

theorem polynomial_system (p : conjPoly P = P) (a : Order 0 P) (h : Curvature P)
    (x : D → ℂ) (m : ℕ) :
    SurfaceSystem (realWeight P) x m (plainTest D m) (weightTest P m)
      (fun z => column (grad z.1.val)) (fun z => z.2.val)
      ((m:ℂ) • column (grad P)) (levi P) := by
  refine ⟨test_base,?_,?_,fun z => z.2.property,?_,?_,?_,?_,?_⟩
  · intro n i j c
    obtain ⟨f,b,e⟩ := coord_bi m (n+1) i j c
    rw [← e]
    exact test_lower b x (fun _ _ => rfl)
  · intro j _
    obtain ⟨f,b,e⟩ := drift_lift x m j
    exact test_lower b x e
  · intro z y _
    have e : weightTest P m z = lapMap (exponent P m 1) z.1.val - lapMap 0 z.1.val := by
      change (_ : FieldSpace D) + 0 = _
      rw [add_zero]
      rfl
    rw [e]
    exact lap_gradient p m z.1.val y
  · intro z _ c e
    simp only [ContinuousMap.smul_apply,grad_phase a z e,Nat.zero_add,pow_one]
    exact smul_comm _ _ _
  · intro z y _ c e
    exact grad_phase (m := m) z.1.property y e
  · intro z
    refine ⟨rows z.1.val,?_⟩
    intro t _
    rw [test_cancel]
    exact test_symbol p h z.1.property z.2.val t
  · intro z j _
    have e := test_cancel P m 1 z
    rw [one_smul] at e
    rw [e]
    exact drift_dual p m z.1.val x j

theorem surface_polynomial (p : conjPoly P = P) (a : Order 0 P) (h : Curvature P)
    (x : D → ℂ) (m : ℕ) : SurfaceTests (realWeight P) x m :=
  ⟨TestSpace D m,inferInstance,inferInstance,_,_,_,_,_,_,polynomial_system p a h x m⟩

end SphereCalculus
#print axioms SphereCalculus.polynomial_system
#print axioms SphereCalculus.surface_polynomial

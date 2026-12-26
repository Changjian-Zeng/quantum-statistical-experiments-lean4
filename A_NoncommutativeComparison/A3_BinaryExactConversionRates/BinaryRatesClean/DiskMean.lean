import DiskMinimum
import MenuSubtype
import DiskLocal

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open Polynomial
variable {B F : (D → ℂ) → ℝ}
omit [Fintype D] in
theorem disk_mean (b : Continuous B) (c : Continuous F) (a : DiskLaw B F) :
    DiskMean B := by
  intro P
  have v : Continuous (fun w : Unit → ℂ => B (vecAt P (w ()))) :=
    b.comp ((vec_cont P).comp (continuous_apply ()))
  have l (Q : D → Polynomial ℂ) (w : Unit → ℂ) : B (vecAt P (w ())) ≤ innerAverage F P Q w := by
    let T := fun i => C (vecAt P (w ()) i) + X * Q i
    have e (z : ℂ) : vecAt T z = vecAt P (w ()) + z • vecAt Q z := by
      funext i
      simp [T,vecAt]
    have p := a.1 T
    simp only [diskEnergy,e,zero_smul,add_zero] at p
    exact p
  apply (menu_subtype v (inner_cont c P) l
    (fun ε h w _ => a.2 (vecAt P (w ())) ε h) (B (vecAt P 0))).mpr
  intro s _ _
  exact disk_minimum c a P (fun i : ↥s => i.val)

theorem line_of_disk (b : Continuous B) (h : ∀ v, v ≠ 0 → 0 < B v)
    (a : ∀ x, ∀ q : ℂ, B (q • x) = ‖q‖ ^ 2 * B x) (m : DiskMean B) :
    LineMean B := by
  apply line_of_scalar b h a
  intro z v _ _ Q q
  obtain ⟨T,e,t⟩ := disk_factor z v Q q
  have k := m T
  simp only [diskEnergy,e,t] at k
  exact k

end SphereCalculus
#print axioms SphereCalculus.disk_mean
#print axioms SphereCalculus.line_of_disk

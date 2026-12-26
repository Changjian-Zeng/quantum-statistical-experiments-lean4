import SquareSharp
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
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {R r : ℝ}

def squareValues (Z : Fin 2 → Sq I) (B : Fin 2 → Sq G) : Set ℝ :=
  {t | ∃ u v : ℝ, u ∈ Set.Icc (0:ℝ) 1 ∧ v ∈ Set.Icc (0:ℝ) 1 ∧
    0 < atG B u v ∧ t = atG Z u v / atG B u v}

theorem square_lower (h : SquareRate Z B R) : R ∈ lowerBounds (squareValues Z B) := by
  rintro _ ⟨u,v,hu,hv,d,rfl⟩
  exact (le_div_iff₀ d).mpr (h u v hu hv)

theorem square_of_lower (hz : ∀ i, IsQuantumState (Z i)) (hnz : Z 0 * Z 1 ≠ 0)
    (r : 0 ≤ R) (h : R ∈ lowerBounds (squareValues Z B)) : SquareRate Z B R := by
  intro u v hu hv
  by_cases d : 0 < atG B u v
  · exact (le_div_iff₀ d).mp (h ⟨u,v,hu,hv,d,rfl⟩)
  exact (mul_nonpos_of_nonneg_of_nonpos r (le_of_not_gt d)).trans
    ((atG_read hz hnz).nonneg hz hu hv)

theorem square_infimum (hz : ∀ i, IsQuantumState (Z i)) (hnz : Z 0 * Z 1 ≠ 0)
    (ne : (squareValues Z B).Nonempty) :
    0 ≤ sInf (squareValues Z B) ∧ SquareRate Z B (sInf (squareValues Z B)) ∧
      SharpSquare Z B (sInf (squareValues Z B)) := by
  have l : (0:ℝ) ∈ lowerBounds (squareValues Z B) := by
    rintro _ ⟨u,v,hu,hv,d,rfl⟩
    exact div_nonneg ((atG_read hz hnz).nonneg hz hu hv) d.le
  have nn := le_csInf ne l
  exact ⟨nn,square_of_lower hz hnz nn (fun _ h => csInf_le ⟨0,l⟩ h),
    fun _ lt h => lt.not_ge (le_csInf ne (square_lower h))⟩

end SlopeForms
#print axioms SlopeForms.squareValues
#print axioms SlopeForms.square_lower
#print axioms SlopeForms.square_of_lower
#print axioms SlopeForms.square_infimum

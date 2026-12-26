import ResidualShift
import ResidualMeasurable
import ResidualIntegral

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open RayForms
open scoped Matrix.Norms.L2Operator
variable [DecidableEq D]

variable {x : D → ℂ} {B : (D → ℂ) → ℝ} {m : ℕ}

open QuantumCommon BlockDiagMemory
variable [Nonempty D]

theorem static_change (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (s : QuadraticScale B) (u : star x ⬝ᵥ x = 1) (t : ℝ) (m : ℕ)
    (j k : (Fin m → D) → ℂ) :
    (∫ z, residual B x t m j k z * density (axial x t) z ∂directions D) =
      ∫ z, residual (pulled B x t) x 0 m (tensorPowerMat (CFC.sqrt ((axial x t)⁻¹)) m *ᵥ j)
        (tensorPowerMat (CFC.sqrt ((axial x t)⁻¹)) m *ᵥ k) z ∂directions D := by
  let T := tensorPowerMat (CFC.sqrt ((axial x t)⁻¹)) m
  have e : (fun z => residual B x t m j k (direction (axial x t) z)) =ᵐ[directions D]
      residual (pulled B x t) x 0 m (T *ᵥ j) (T *ᵥ k) :=
    (directions_unit D).mono fun _ v => residual_shift s u v t m j k
  have i := static_integrable (pulled_cont b x t) (pulled_pos s p u t) x m (T *ᵥ j) (T *ᵥ k)
  exact ((angular_measure D).change _ (axial_pos u t) _ (residual_measurable b x t m j k)
    (i.congr e.symm)).2.trans (integral_congr_ae e)

theorem static_iff (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (s : QuadraticScale B) (u : star x ⬝ᵥ x = 1) (t : ℝ) (m : ℕ) :
    residualAt B x t m ↔ StaticBound (pulled B x t) x m := by
  constructor
  · intro a j hj
    obtain ⟨j',h',rfl⟩ := axis_undo u t hj
    obtain ⟨k,hk,r⟩ := a j' h'
    rw [static_change b p s u] at r
    exact ⟨_, symmetric_shift _ hk, r⟩
  · intro a j hj
    obtain ⟨k,hk,r⟩ := a _ (symmetric_shift (CFC.sqrt ((axial x t)⁻¹)) hj)
    obtain ⟨k',h',rfl⟩ := axis_undo u t hk
    exact ⟨k',h', (static_change b p s u t m j k').trans_le r⟩

theorem gram_iff_residual (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (u : star x ⬝ᵥ x = 1) (hm : 0 < m) (t : ℝ) :
    gramTwo B x m t ≤ gramOne B x m t * (gramAt B x m t)⁻¹ * gramOne B x m t ↔
      residualAt B x t m := by
  have a₁ : (gramOne B x m t).IsHermitian := gram_hermitian _ _
  have a₂ : (gramTwo B x m t).IsHermitian := gram_hermitian _ _
  rw [projection_iff (gram_positive b p u hm t) a₁ a₂]
  constructor
  · rintro a _ ⟨v,rfl⟩
    obtain ⟨w,h⟩ := a v
    exact ⟨_,⟨w,rfl⟩,(residual_integral b p u t m v w).trans_le
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h)⟩
  · intro a v
    obtain ⟨_,⟨w,rfl⟩,r⟩ := a _ ⟨v,rfl⟩
    rw [residual_integral b p u] at r
    exact ⟨w,nonpos_of_mul_nonpos_right r (Real.exp_pos _)⟩

theorem projection_iff_static (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (s : QuadraticScale B) (u : star x ⬝ᵥ x = 1) (hm : 0 < m) :
    ProjectionBound B x m ↔ ∀ t : ℝ, 0 < t → StaticBound (pulled B x t) x m :=
  forall_congr' fun t => forall_congr' fun _ =>
    (gram_iff_residual b p u hm t).trans (static_iff b p s u t m)

end SphereMoments
#print axioms SphereMoments.static_change
#print axioms SphereMoments.static_iff
#print axioms SphereMoments.gram_iff_residual
#print axioms SphereMoments.projection_iff_static

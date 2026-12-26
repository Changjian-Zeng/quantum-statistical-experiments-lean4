import JumpFormula
import FactorAction
import PulseDirections
import RadialVelocity
import RealSubspace

noncomputable section
namespace LieMemory
open MeasureTheory Matrix NormedSpace Topology
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} {V : Submodule ℝ (Space d)}

theorem unit_weight_zero (S : LineData d) (h : ∀ u, S.P u = 1) :
    deriv (stripMatrix S.forward) 0 = 0 := by
  have he : stripMatrix S.forward =ᶠ[nhds (0:ℂ)] fun _ => (1 : Space d) := by
    have hc : Continuous (fun z : ℂ => |z.re|) := Complex.continuous_re.abs
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
      (show |(0:ℂ).re| < 1 by simp))] with z hz
    rw [stripMatrix,S.pair.jump_formula (stripCoordinate_norm hz)]
    have hj : ∀ᵐ t ∂circleLaw, S.forward t - (S.backward t)ᴴ = 0 := by
      filter_upwards [S.pair.jump_ae] with t ht
      have eq : circleData S.P t = 1 := by simp [circleData,edgeField,h]
      rw [ht,eq,sub_self,zero_mul]
    rw [show (∫ t, (1 - fourier (-1) t * stripCoordinate z)⁻¹ •
        (S.forward t - (S.backward t)ᴴ) ∂circleLaw) = 0 from
      integral_eq_zero_of_ae (hj.mono fun _ ht => by simp only [ht,smul_zero,Pi.zero_apply]),add_zero]
  rw [he.deriv_eq,deriv_const]

theorem log_weight_in {Z : ℝ → Space d} (hz : ∀ u, Z u ∈ V)
    {S : LineData d} (hs : ∀ u, S.P u = exp (Z u)) :
    ∀ᵐ t ∂circleLaw, ∃ A ∈ V, circleData S.P t = exp A := by
  have hp : S.P = (fun u => exp (Z u)) := funext hs
  exact ae_of_all _ fun t => ⟨signedData Z t,signedData_mem hz t,by rw [hp,circleData_exp]⟩

theorem log_response_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (D : E →ₗ[ℝ] (ℝ → Space d))
    (hm : ∀ x, Measurable (D x)) (hb : ∀ x, ∃ B : ℝ, ∀ u, ‖D x u‖ ≤ B)
    {S : E → LineData d} (hs : ∀ x u, (S x).P u = exp (D x u))
    (hh : V ≤ hermitianPart d) (cl : ClosedUnderAction V)
    (hd : ∀ x u, D x u ∈ V) (x : E) : doubledField (lineField S) x ∈ V := by
  have h0 : doubledField (lineField S) ((0:ℝ) • x : E) = 0 := by
    rw [zero_smul]
    have hz : ∀ u, (S 0).P u = 1 := fun u => by rw [hs,map_zero,Pi.zero_apply,exp_zero]
    exact (congrArg (fun M : Space d => (2 : ℂ) • M) (unit_weight_zero _ hz)).trans
      (smul_zero _)
  have h := real_endpoint hh (F := fun r : ℝ => doubledField (lineField S) (r • x))
    h0 (radial_velocity D hm hb hs x) (fun s => ?_) (fun s => line_hermitian S (s • x))
  · simpa only [one_smul] using h
  apply (complexForm V).smul_mem
  refine firstMode_mem ((S (s • x)).signed_integrable (hm x) (hb x).choose_spec) ?_
  filter_upwards [(S (s • x)).pair.inverse_action_all hh cl
    (log_weight_in (hd _) (hs _))] with t ht
  have he := signedData_mem (hd x) t
  have ha := adjoint_mem hh (ht _ he)
  rw [conjTranspose_mul,conjTranspose_mul,(show (signedData (D x) t).IsHermitian from
    hh he).eq,← Matrix.mul_assoc] at ha
  exact ha

end LieMemory

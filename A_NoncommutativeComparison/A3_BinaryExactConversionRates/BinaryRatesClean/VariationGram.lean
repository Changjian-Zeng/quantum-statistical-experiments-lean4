import GramSmooth
import WeightedValue
import CostDerivative
import GramMinimum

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

variable [Nonempty D]

theorem variation_of_projection (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (u : star x ⬝ᵥ x = 1) (hm : 0 < m) (h : ProjectionBound B x m) :
    Variation (directions D) B x m := by
  have n := pure_unit_coord u m
  have g := gram_positive b p u hm
  have s := gram_smooth b p u m
  obtain ⟨c₁,c₂,pos,d,e,k⟩ := cost_derivatives g
    (fun t => gram_hermitian (weightOne B x m t) m) s.1 s.2 h n
  let C := cost (gramAt B x m) (pureCoord m x)
  refine ⟨(Fintype.card D : ℝ) - 1, C, c₁, c₂, fun t _ => pos t,
    fun t _ => d t, fun t _ => e t, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨0, 0, c₁ t ^ 2 / C t - c₂ t, le_rfl, by ring, ?_⟩
    exact sub_nonneg.mpr ((le_div_iff₀ (pos t)).mpr (by rw [mul_comm]; exact k t ht))
  · intro t _
    obtain ⟨v,hv,hc,_⟩ := gram_minimum (g t) n
    obtain ⟨i,r⟩ := weighted_value u m t v (weight_int b p u m t)
    refine ⟨_, ⟨v, rfl⟩, (sym_amplitude x m v).trans hv, i, ?_⟩
    rw [r, hc]
    rfl
  · intro t _
    obtain ⟨v,_,hc,minimal⟩ := gram_minimum (g t) n
    have a := minimal (pureCoord m x) (by rw [n, norm_one, one_pow])
    rw [hc] at a
    refine (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le).trans_eq ?_
    rw [← (weighted_value u m t (pureCoord m x) (weight_int b p u m t)).2]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      rw [valueAt, constant_amplitude]
      rfl)

end SphereMoments
#print axioms SphereMoments.variation_of_projection

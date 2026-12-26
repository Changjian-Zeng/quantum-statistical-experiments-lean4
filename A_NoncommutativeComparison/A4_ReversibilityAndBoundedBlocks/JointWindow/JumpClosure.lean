import NarrowPulse
import PulseData
import RatioDerivative

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator
variable {h d : ℕ}

def pulseRatios (X : Fin h → Space d) (a : Fin h) : Set (Space d) :=
  Set.range (fun P : PulseData X a => endRatio P.line)

theorem pulse_jump (X : Fin h → Space d) (a : Fin h) :
    rowTurns X a ⊆ closure (jumpDirections (pulseRatios X a)) := by
  refine (narrow_pulse X a).trans (closure_mono ?_)
  rintro M ⟨j,b,hc,hk,hn,rfl⟩
  obtain ⟨hm,⟨C,hb⟩,hh,ho,hi⟩ := narrow_data X a j hc hk
  let Y := narrowPulse X a j b
  let S := expLine_scaled hm hh hb
  have hs : ∀ u, (S 0).P u = 1 := by
    intro u
    change NormedSpace.exp ((0:ℝ) • Y u) = 1
    rw [zero_smul,NormedSpace.exp_zero]
  refine ⟨hi,(fun s => endRatio (S s)),endRatio_one (S 0) hs,
    (ratio_derivative hk hm hh hb ho).hasDerivWithinAt,?_⟩
  filter_upwards [narrow_scale hc hk hn] with s he
  let P : PulseData X a :=
    { K := tsupport b
      Z := fun u => s • Y u
      compact := hk
      measurable := (show Measurable (fun _ : ℝ => s) from measurable_const).smul hm
      bounded := by
        refine ⟨‖s‖ * C,fun u => ?_⟩
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hb u) (norm_nonneg _)
      outside := by
        intro u hu
        unfold Y
        rw [ho u hu,smul_zero]
      legal := by
        intro u
        exact ⟨j,s*b u,he u,smul_smul s (b u) _⟩ }
  exact ⟨P,endRatio_agreement P.line (S s) rfl⟩

end LieMemory

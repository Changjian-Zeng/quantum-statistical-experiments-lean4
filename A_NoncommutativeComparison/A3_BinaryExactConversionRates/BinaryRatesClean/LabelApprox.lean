import EnergyResidual
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section
namespace CircleRead
open SphereCalculus SphereMoments MeasureTheory

variable {L : Type} [Fintype L]

theorem label_sq_int (k : PhaseLabel L) (f : L → (Unit → ℂ) → ℂ)
    (c : ∀ i, Continuous (f i)) :
    Integrable (fun w => ‖f (k.pick w) w‖ ^ 2) (directions Unit) :=
  menu_integrable (f := fun i w => ‖f i w‖ ^ 2) (fun i => (c i).norm.pow 2)
    k.pick (Set.toFinite _) k.meas

theorem label_complex_int (k : PhaseLabel L) (f : L → (Unit → ℂ) → ℂ)
    (c : ∀ i, Continuous (f i)) :
    Integrable (fun w => f (k.pick w) w) (directions Unit) := by
  classical
  let F (i : L) := Set.indicator {w | k.pick w = i} (f i)
  have j (i : L) : Integrable (F i) (directions Unit) :=
    (shell_int (f := f i) fun _ _ => (c i).continuousAt).indicator (k.meas i)
  have eq : (fun w => f (k.pick w) w) = (fun w => ∑ i, F i w) := by
    funext w
    rw [Finset.sum_eq_single_of_mem (k.pick w) (Finset.mem_univ _)]
    · exact (Set.indicator_of_mem (show w ∈ {v | k.pick v = k.pick w} from rfl)
        (f (k.pick w))).symm
    intro i _ h
    exact Set.indicator_of_notMem (show w ∉ {v | k.pick v = i} from Ne.symm h) (f i)
  rw [eq]
  exact integrable_finsetSum _ fun i _ => j i

theorem label_approx (k : PhaseLabel L) (f : L → (Unit → ℂ) → ℂ)
    (c : ∀ i, Continuous (f i)) (ε : ℝ) (e : 0 < ε) :
    ∃ g : (Unit → ℂ) → ℂ, Continuous g ∧
      (∫ w, ‖f (k.pick w) w - g w‖ ^ 2 ∂directions Unit) < ε := by
  let _ := directions_prob Unit
  have h : MemLp (fun w => f (k.pick w) w) (ENNReal.ofReal 2) (directions Unit) := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq_norm
      (label_complex_int k f c).aestronglyMeasurable).mpr (label_sq_int k f c)
  obtain ⟨g, a, _⟩ := h.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num) (half_pos e)
  refine ⟨g, g.continuous, ?_⟩
  simpa only [Real.rpow_two] using a.trans_lt (half_lt_self e)

end CircleRead

#print axioms CircleRead.label_sq_int
#print axioms CircleRead.label_complex_int
#print axioms CircleRead.label_approx

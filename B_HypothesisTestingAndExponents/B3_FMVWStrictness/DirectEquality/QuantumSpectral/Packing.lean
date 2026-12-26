import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.Real

namespace QuantumSpectral
open MeasureTheory Metric
open scoped Function

theorem packing_estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (x : Fin k → E) (hx : ∀ i, ‖x i‖ ≤ R)
    (hs : ∀ i j, i ≠ j → r < ‖x i - x j‖) :
    (k : ℝ) ≤ (1 + 2 * R / r)^Module.finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let t := 1 + 2 * R / r
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * (r / 2) = r / 2 + R := by
    unfold t
    field_simp
  have sep : Pairwise (Disjoint on fun i => ball (x i) (r / 2)) := by
    intro i j hij
    apply ball_disjoint_ball
    rw [add_halves, dist_eq_norm]
    exact (hs i j hij).le
  have sub : (⋃ i, ball (x i) (r / 2)) ⊆ ball (0 : E) (t * (r / 2)) := by
    refine Set.iUnion_subset fun i => ball_subset_ball' ?_
    rw [dist_zero_right, ht']
    exact add_le_add le_rfl (hx i)
  have pos : 0 < μ.real (ball (0 : E) (r / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ (half_pos hr)).ne' measure_ball_lt_top.ne
  apply (mul_le_mul_iff_left₀ pos).mp
  calc
    (k : ℝ) * μ.real (ball (0 : E) (r / 2)) =
        μ.real (⋃ i, ball (x i) (r / 2)) := by
      rw [measureReal_iUnion_fintype sep (fun _ => measurableSet_ball)
        (fun _ => measure_ball_lt_top.ne)]
      simp only [μ.addHaar_real_ball_center, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ μ.real (ball (0 : E) (t * (r / 2))) :=
      measureReal_mono sub measure_ball_lt_top.ne
    _ = t^Module.finrank ℝ E * μ.real (ball (0 : E) (r / 2)) := by
      rw [measureReal_def, μ.addHaar_ball_mul_of_pos _ ht, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
      rfl

end QuantumSpectral

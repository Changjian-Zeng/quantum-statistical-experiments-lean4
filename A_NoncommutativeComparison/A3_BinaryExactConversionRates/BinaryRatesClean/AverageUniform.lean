import PhaseError
import AverageTail
import AverageError

noncomputable section
namespace SphereMoments
open Matrix Filter Topology CongruentForms CircleLimits

variable {D : Type} [Fintype D] [DecidableEq D]

theorem average_uniform_step {m : ℕ} {f : FieldSpace D} (a : PhaseOrder m f)
    (ε : ℝ) (e : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ R : ℝ, sizeAt D n * R ≤ ε ∧
    ∀ x, star x ⬝ᵥ x = 1 → ∀ z, star z ⬝ᵥ z = 1 →
      axisCoord x z ^ n * phaseError m f x z ≤ axisCoord x z ^ n * ε + R := by
  obtain ⟨r, K, p, h, k, b⟩ := phase_error a ε e
  have t : Tendsto (fun n : ℕ => sizeAt D n * (r ^ n * K)) atTop (𝓝 0) := by
    simpa only [mul_assoc, zero_mul] using (average_tail D p h).mul_const K
  obtain ⟨n, hn, l⟩ := ((eventually_gt_atTop 0).and (t.eventually (gt_mem_nhds e))).exists
  refine ⟨n, hn, r ^ n * K, le_of_lt l, ?_⟩
  intro x u z v
  have j := (axis_mem u v).1
  obtain ⟨f₁, f₂⟩ := b x u z v
  rcases le_or_gt (axisCoord x z) r with s | s
  · exact le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg j n) e.le)
      ((mul_le_mul_of_nonneg_left f₁ (pow_nonneg j n)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ j s n) k))
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (f₂ s) (pow_nonneg j n))
      (mul_nonneg (pow_nonneg p.le n) k)

theorem average_uniform [Nonempty D] {m : ℕ} {f : FieldSpace D} (a : PhaseOrder m f)
    (ε : ℝ) (e : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, star x ⬝ᵥ x = 1 → ‖avgWord m n f x - f x‖ ≤ ε := by
  obtain ⟨n, hn, R, b, h⟩ := average_uniform_step a (ε / 2) (half_pos e)
  refine ⟨n, hn, fun x u => (average_error u hn m f (h x u)).trans ?_⟩
  exact (add_le_add_right b _).trans_eq (add_halves ε)

end SphereMoments

#print axioms SphereMoments.average_uniform_step
#print axioms SphereMoments.average_uniform

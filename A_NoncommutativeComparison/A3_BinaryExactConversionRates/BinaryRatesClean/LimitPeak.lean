import RayCompactness
import ScalarLimit

noncomputable section
namespace CircleLimits
open Filter Topology Real

theorem limit_peak {I : Type*} {f : I → ℝ} {a K : ℝ} {d : ℕ → ℝ} {φ : ℕ → ℕ}
    (ha : 0 < a) (pos : ∀ i, 0 < f i) (s : StrictMono φ) (h : Tendsto d atTop (𝓝 0))
    (i : ℕ → I)
    (le : ∀ n, a * f (i n) ≤ (1 + 1 / ((φ n : ℝ) + 1)) * (1 + K * d n)) :
    ∃ z ∈ closure (Set.range f), a * z ≤ 1 := by
  have r : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp s.tendsto_atTop
  have t := (r.const_add 1).mul ((h.const_mul K).const_add 1)
  rw [mul_zero, add_zero, one_mul] at t
  apply scalar_limit ha pos
  intro ε hp
  obtain ⟨n, bound⟩ := (t.eventually_lt_const (one_lt_exp_iff.mpr hp)).exists
  have small := (log_lt_iff_lt_exp (mul_pos ha (pos (i n)))).mpr ((le n).trans_lt bound)
  rw [log_mul ha.ne' (pos (i n)).ne'] at small
  exact ⟨i n, by linarith only [small]⟩

end CircleLimits
#print axioms CircleLimits.limit_peak

import TiltWeight

noncomputable section
namespace CircleLimits
open CongruentForms Filter Topology

variable {L : Type} [Fintype L] {c s : L → ℝ} {a : ℝ}

theorem geometric_positive_scale (hn : ∀ i, 0 ≤ c i) (hd : 0 < ∑ i, c i)
    (hs : ∀ i, 0 < s i)
    (test : ∀ t : L → ℝ, (∀ i, 0 < t i) →
      weightFactor c t * a ≤ ∑ i, degreePart c i * (t i * s i)) :
    a ≤ weightFactor c s := by
  let t := fun i => (s i)⁻¹
  have ht (i) : 0 < t i := inv_pos.mpr (hs i)
  have e (i) : t i * s i = 1 := inv_mul_cancel₀ (hs i).ne'
  apply (mul_le_mul_iff_of_pos_left (weight_pos c ht)).mp
  refine (test t ht).trans_eq ?_
  rw [← weight_mul c ht hs]
  simp only [e, mul_one, (degree_parts hn hd).2, weight_const hd one_pos]

theorem geometric_of_scale (hn : ∀ i, 0 ≤ c i) (hd : 0 < ∑ i, c i)
    (hs : ∀ i, 0 ≤ s i)
    (test : ∀ t : L → ℝ, (∀ i, 0 < t i) →
      weightFactor c t * a ≤ ∑ i, degreePart c i * (t i * s i)) :
    a ≤ weightFactor c s := by
  have hc := (degree_parts hn hd).1
  let f (u : ℝ) := weightFactor c (fun i => s i + u)
  have cf : Continuous f := (weight_continuous hc).comp
    (continuous_pi fun _ => continuous_const.add continuous_id)
  have l : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := cf.continuousWithinAt
  rw [show f 0 = weightFactor c s by simp [f]] at l
  apply ge_of_tendsto l
  filter_upwards [self_mem_nhdsWithin] with u hu
  have up : 0 < u := hu
  apply geometric_positive_scale hn hd (fun i => add_pos_of_nonneg_of_pos (hs i) up)
  intro t ht
  refine (test t ht).trans (Finset.sum_le_sum fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right up.le)
    (ht i).le) (hc i)

end CircleLimits

#print axioms CircleLimits.geometric_positive_scale
#print axioms CircleLimits.geometric_of_scale

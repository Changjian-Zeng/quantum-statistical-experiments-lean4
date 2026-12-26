import QuantumCommon.ArcSlackRateLog

/-! Reciprocal comparisons yield proportional logarithmic coefficients.
The interval of validity may depend on the chosen positive margin. -/
namespace QuantumCommon
open Filter Topology
set_option maxHeartbeats 600000

variable {x y h k r : ℝ}

private theorem arcSlackRate_log
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 + t*x + t^2*h ≤ (1 + t*y + t^2*k)^r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Real.log (1 + t*x + t^2*h) ≤ r * Real.log (1 + t*y + t^2*k) := by
  filter_upwards [he,arcSlackRate_pos x h,arcSlackRate_pos y k] with t ht ha hb
  rw [← Real.log_rpow hb]
  exact Real.log_le_log ha ht

theorem arcSlackRate_scaled {a b : ℝ}
    (he : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] (0:ℝ),
      a * Real.log (1+t*x+t^2*(h-δ)) ≤ b * Real.log (1+t*y+t^2*(k+δ))) :
    a*x ≤ b*y ∧ (a*x = b*y → a*(h-x^2/2) ≤ b*(k-y^2/2)) := by
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  constructor
  · apply le_of_tendsto_of_tendsto
      ((tendsto_const_nhds (x := a)).mul (arcSlackRate_first x (h-1)))
      ((tendsto_const_nhds (x := b)).mul (arcSlackRate_first y (k+1)))
    filter_upwards [ht,he 1 zero_lt_one] with t hp hb
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hb hp.le
  intro ha
  have hb (δ : ℝ) (hδ : 0 < δ) : a*((h-δ)-x^2/2) ≤ b*((k+δ)-y^2/2) := by
    apply le_of_tendsto_of_tendsto
      ((tendsto_const_nhds (x := a)).mul (arcSlackRate_second x (h-δ)))
      ((tendsto_const_nhds (x := b)).mul (arcSlackRate_second y (k+δ)))
    filter_upwards [ht,he δ hδ] with t hp hl
    rw [← mul_div_assoc,← mul_div_assoc,mul_sub a,mul_sub b,
      mul_left_comm a t x,mul_left_comm b t y,ha]
    exact div_le_div_of_nonneg_right (sub_le_sub hl le_rfl) (sq_nonneg _)
  have hd : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (tendsto_const_nhds (x := a)).mul
    (((tendsto_const_nhds (x := h)).sub hd).sub (tendsto_const_nhds (x := x^2/2)))
  have hu := (tendsto_const_nhds (x := b)).mul
    (((tendsto_const_nhds (x := k)).add hd).sub (tendsto_const_nhds (x := y^2/2)))
  simpa only [sub_zero,add_zero] using le_of_tendsto_of_tendsto hl hu (ht.mono hb)

theorem arcSlackRate_side
    (he : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] (0:ℝ),
      1+t*x+t^2*(h-δ) ≤ (1+t*y+t^2*(k+δ)) ^ r) :
    x ≤ r*y ∧ (x = r*y → h-x^2/2 ≤ r*(k-y^2/2)) := by
  simpa only [one_mul] using arcSlackRate_scaled (x := x) (y := y) (h := h) (k := k)
    (a := 1) (b := r) (fun δ hδ => by simpa only [one_mul] using arcSlackRate_log (he δ hδ))

theorem arcSlackRate (hr : 0 < r)
    (he : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] (0:ℝ),
      1+t*x+t^2*(h-δ) ≤ (1+t*y+t^2*(k+δ)) ^ r ∧
      1+t*y+t^2*(k-δ) ≤ (1+t*x+t^2*(h+δ)) ^ (1/r)) :
    x = r*y ∧ h-x^2/2 = r*(k-y^2/2) := by
  have hf := arcSlackRate_side (fun δ hδ => (he δ hδ).mono fun _ e => e.1)
  have hg := arcSlackRate_side (fun δ hδ => (he δ hδ).mono fun _ e => e.2)
  have e : x = r*y := le_antisymm hf.1 (by
    simpa only [one_div,mul_inv_cancel_left₀ hr.ne'] using mul_le_mul_of_nonneg_left hg.1 hr.le)
  have f : y = 1/r*x := by rw [e,one_div,inv_mul_cancel_left₀ hr.ne']
  exact ⟨e,le_antisymm (hf.2 e) (by
    simpa only [one_div,mul_inv_cancel_left₀ hr.ne'] using mul_le_mul_of_nonneg_left (hg.2 f) hr.le)⟩

end QuantumCommon

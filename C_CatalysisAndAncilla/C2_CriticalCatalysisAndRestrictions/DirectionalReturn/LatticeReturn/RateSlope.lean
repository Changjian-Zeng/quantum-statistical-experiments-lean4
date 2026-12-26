import LatticeReturn.Moments

noncomputable section
namespace LatticeReturn.Step
open Real Filter Topology Set
variable (E : Step)

def rateRatio (t : ℝ) := (t * E.mu t - E.G t)/(E.mu t)^2

theorem mu_positive {t : ℝ} (ht : 0 < t) : 0 < E.mu t := by
  simpa only [E.mu_zero] using E.mu_strict ht

theorem ratio_witness (t : ℝ) (ht : 0 < t) :
    ∃ c ∈ Ioo 0 t, E.rateRatio t = 1 / (2 * (c⁻¹ * E.mu c)) := by
  let f := fun t : ℝ => t * E.mu t - E.G t
  let g := fun t : ℝ => (E.mu t)^2
  have hf (x : ℝ) : HasDerivAt f (x * E.variance x) x := by
    have h := (((hasDerivAt_id' x).mul (E.mu_deriv x)).sub (E.G_deriv x))
    rw [one_mul,add_sub_cancel_left] at h
    exact h
  have hg (x : ℝ) : HasDerivAt g (2 * E.mu x * E.variance x) x := by
    have h := (E.mu_deriv x).pow 2
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at h
    exact h
  obtain ⟨c,hc,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (fun x => x * E.variance x) ht
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
    g (fun x => 2 * E.mu x * E.variance x)
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  refine ⟨c,hc,?_⟩
  simp only [f,g,E.mu_zero,E.G_zero,zero_mul,sub_zero,zero_pow (by decide : 2 ≠ 0)] at he
  have hct := hc.1
  have hμc := E.mu_positive hct
  have hμt := E.mu_positive ht
  have hv := E.variance_pos c
  rw [← mul_assoc,← mul_assoc _ (2*E.mu c)] at he
  have h := mul_right_cancel₀ hv.ne' he
  unfold rateRatio
  field_simp
  linarith

theorem rateRatio_zero : Tendsto E.rateRatio (𝓝[>] 0) (𝓝 (1/(2*E.variance 0))) := by
  choose! c hc he using E.ratio_witness
  have hct : Tendsto c (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      nhdsWithin_le_nhds ?_ ?_,?_⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hc t ht).1.le
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hc t ht).2.le
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hc t ht).1
  have hmu : Tendsto (fun t => t⁻¹ * E.mu t) (𝓝[>] 0) (𝓝 (E.variance 0)) := by
    simpa only [smul_eq_mul,zero_add,E.mu_zero,sub_zero] using
      (E.mu_deriv 0).tendsto_slope_zero_right
  have hlim := tendsto_const_nhds (x := (1:ℝ)) |>.div
    ((hmu.comp hct).const_mul 2) (mul_pos (by norm_num) (E.variance_pos 0)).ne'
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (he t ht).symm

theorem inverse_near_zero {z : ℕ → ℝ} (ht : Tendsto z atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < z n) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝[>] 0) ∧ ∀ᶠ n in atTop, E.mu (t n) = z n := by
  let t := fun n => Function.invFun E.mu (z n)
  have he : ∀ᶠ n in atTop, E.mu (t n) = z n := by
    filter_upwards [hp,ht.eventually (gt_mem_nhds (E.mu_positive zero_lt_one))] with n h₁ h₂
    have hz : z n ∈ Icc (E.mu 0) (E.mu 1) := by
      rw [E.mu_zero]
      exact ⟨h₁.le,h₂.le⟩
    obtain ⟨u,_,hu⟩ := intermediate_value_Icc zero_le_one E.mu_cont.continuousOn hz
    exact Function.invFun_eq ⟨u,hu⟩
  have hpos : ∀ᶠ n in atTop, 0 < t n := by
    filter_upwards [he,hp] with n hn hh
    rw [← E.mu_strict.lt_iff_lt,E.mu_zero,hn]
    exact hh
  refine ⟨t,tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,hpos⟩,he⟩
  · intro x hx
    exact hpos.mono fun _ hh => hx.trans hh
  · intro x hx
    filter_upwards [he,ht.eventually (gt_mem_nhds (E.mu_positive hx))] with n hn hh
    exact E.mu_strict.lt_iff_lt.mp (hn.trans_lt hh)

end LatticeReturn.Step

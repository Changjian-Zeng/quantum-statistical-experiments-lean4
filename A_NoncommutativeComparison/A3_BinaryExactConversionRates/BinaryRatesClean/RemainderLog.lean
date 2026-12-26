import PacketBase

noncomputable section
namespace AnchorLift
open Real Filter Topology

theorem remaining_log {x y α d : ℝ} (px : 0 < x) (py : 0 < y) (ha : α < 1) (ne : α ≠ 0)
    (q : ∀ t : ℝ, d < t → ∃ z : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 →
      α * (exp (-t) ^ α * (1-ε) ^ (1-α) * x + ε ^ (1-α) * z) ≤ α*y) :
    (log x - log y) / α ≤ d := by
  have bound (t : ℝ) (ht : d < t) : α * (exp (-t) ^ α * x) ≤ α*y := by
    obtain ⟨z,hz⟩ := q t ht
    let f := fun ε : ℝ =>
      α * (exp (-t) ^ α * (1-ε) ^ (1-α) * x + ε ^ (1-α) * z)
    have hp := sub_pos.mpr ha
    have cp : Continuous (fun u : ℝ => u ^ (1-α)) :=
      continuous_id.rpow_const fun _ => Or.inr hp.le
    have cf : Continuous f := continuous_const.mul
      (((continuous_const.mul (cp.comp (continuous_const.sub continuous_id))).mul
        continuous_const).add (cp.mul continuous_const))
    have lim : Tendsto f (𝓝[>] 0) (𝓝 (α * (exp (-t) ^ α * x))) := by
      have eq : f 0 = α * (exp (-t) ^ α * x) := by simp [f, Real.zero_rpow hp.ne']
      rw [← eq]
      exact (cf.tendsto 0).mono_left nhdsWithin_le_nhds
    apply le_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε e u
    exact hz ε e u
  apply le_of_forall_pos_le_add
  intro δ pd
  have b := bound (d+δ) (lt_add_of_pos_right d pd)
  have p : 0 < exp (-(d+δ)) ^ α := Real.rpow_pos_of_pos (exp_pos _) _
  have l : log (exp (-(d+δ)) ^ α * x) = α * (-(d+δ)) + log x := by
    rw [Real.log_mul p.ne' px.ne', Real.log_rpow (exp_pos _), Real.log_exp]
  rcases lt_or_gt_of_ne ne with n | n
  · have h := Real.log_le_log py (le_of_not_gt fun h => b.not_gt (mul_lt_mul_of_neg_left h n))
    rw [l] at h
    exact (div_le_iff_of_neg n).mpr (by linarith)
  · have h := Real.log_le_log (mul_pos p px) (le_of_mul_le_mul_left b n)
    rw [l] at h
    exact (div_le_iff₀ n).mpr (by linarith)

end AnchorLift
#print axioms AnchorLift.remaining_log

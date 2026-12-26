import PacketBase

noncomputable section
namespace AnchorLift
open Real Filter Topology

theorem remaining_trace {x y d : ℝ}
    (q : ∀ t : ℝ, d < t → ∃ z : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 →
      y ≤ (1-ε) * (x + log ((1-ε)/exp (-t))) + ε * (z + log ε)) :
    y - x ≤ d := by
  apply le_of_forall_pos_le_add
  intro δ p
  let t := d + δ
  obtain ⟨z,h⟩ := q t (lt_add_of_pos_right d p)
  have bound : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), y ≤ (1-ε)*(x+t) + ε*z := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with ε e u
    have ep : 0 < ε := e
    have en : ε < 1 := u
    have k : log ((1-ε)/exp (-t)) ≤ t := by
      rw [log_div (sub_pos.mpr en).ne' (exp_pos _).ne',log_exp]
      linarith only [log_nonpos (sub_pos.mpr en).le (sub_le_self 1 ep.le)]
    exact (h ε ep en).trans (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add_right k x) (sub_pos.mpr en).le)
      (mul_le_mul_of_nonneg_left (add_le_of_nonpos_right (log_nonpos ep.le en.le)) ep.le))
  have c : Continuous (fun ε : ℝ => (1-ε)*(x+t) + ε*z) := by fun_prop
  have b := le_of_tendsto_of_tendsto tendsto_const_nhds
    (c.continuousAt.continuousWithinAt (s := Set.Ioi (0:ℝ))) bound
  simp only [sub_zero,one_mul,zero_mul,add_zero] at b
  exact sub_le_iff_le_add'.mpr b

end AnchorLift
#print axioms AnchorLift.remaining_trace

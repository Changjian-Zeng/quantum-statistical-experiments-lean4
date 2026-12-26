import LineWeights
import TwoLines

noncomputable section
namespace SingleSign
open Real Filter Topology JointGrid
set_option maxHeartbeats 1600000

theorem exp_vanish (B : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => exp (B + t*c)) atBot (𝓝 0) := by
  have lim : Tendsto (fun t : ℝ => B + t*c) atBot atBot := by
    apply tendsto_atBot.mpr
    intro a
    filter_upwards [eventually_le_atBot ((a-B)/c)] with t ht
    linarith [(le_div_iff₀ hc).mp ht]
  exact Real.tendsto_exp_atBot.comp lim

theorem exp_barrier {A B c : ℝ} (hc : 0 < c)
    (h : ∀ t : ℝ, 1 ≤ exp A + exp (B + t*c)) : 0 ≤ A := by
  have e := ge_of_tendsto ((tendsto_const_nhds (x := exp A)).add (exp_vanish B hc))
    (Eventually.of_forall h)
  rw [add_zero] at e
  exact Real.one_le_exp_iff.mp e

variable {L : Type} [Fintype L] [DecidableEq L] {w : L → ℝ} {f : Packet L → ℝ}

theorem branch_value (hw : OpenPowers w) (r : Reading w f) {i j : L}
    (hne : i ≠ j) (t : ℝ) :
    f (lineTest w (branch w i j t)) =
      exp (logLine hw r (branch w i j 0) + t * coeff w f j) := by
  rw [line_formula hw r, ← log_expansion hw r, branch_decomp hne t, map_add, single_log]

theorem negative_unique (hw : OpenPowers w) (r : Reading w f) {i j : L}
    (hi : w i < 0) (hj : w j < 0) (pi : 0 < coeff w f i) (pj : 0 < coeff w f j) :
    i = j := by
  by_contra hne
  have left := exp_vanish (logLine hw r (branch w i j 0)) pj
  have right := exp_vanish (logLine hw r (branch w j i 0)) pi
  have contra : 1 ≤ (0:ℝ) + 0 := by
    apply ge_of_tendsto (left.add right)
    apply Eventually.of_forall
    intro t
    have e := r.mono (branch_across hw hi hj hne t)
    rw [r.one, r.add, branch_value hw r hne, branch_value hw r (Ne.symm hne)] at e
    exact e
  norm_num at contra

end SingleSign
#print axioms SingleSign.exp_vanish
#print axioms SingleSign.exp_barrier
#print axioms SingleSign.branch_value
#print axioms SingleSign.negative_unique

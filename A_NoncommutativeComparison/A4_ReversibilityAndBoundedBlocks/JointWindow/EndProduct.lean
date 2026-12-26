import MovingEnd
import ShiftDisk

noncomputable section
namespace LieMemory
open Matrix Filter Complex
open scoped Matrix.Norms.L2Operator Topology

theorem shift_center_atTop : Tendsto (fun s : ℝ => shiftDisk s 0) atTop (𝓝 (-I)) := by
  have one : stripCoordinate 1 = 1 := by simpa using strip_edge_fraction 0
  have edge : Tendsto (fun s : ℝ => shiftDisk s 1) atTop (𝓝 (-I)) := by
    have t := strip_right_atBot.comp tendsto_neg_atTop_atBot
    apply t.congr
    intro s
    change stripCoordinate (1 + I * ↑(-s)) = _
    have t := shiftDisk_strip s (z := 1) (by simp)
    rw [one] at t
    rw [t,ofReal_neg,mul_neg,sub_eq_add_neg]
  have hn : -I + 1 ≠ 0 := by
    intro e
    have a := congrArg Complex.re e
    simp at a
  have eq : (-I - 1) / (-I + 1) = -I := by
    rw [div_eq_iff hn]
    linear_combination -I_sq
  have t := (edge.sub_const 1).div (edge.add_const 1) hn
  rw [eq] at t
  apply t.congr
  intro s
  have hh : shiftDisk s 1 + 1 ≠ 0 := by
    have t := shiftDisk_strip s (z := 1) (by simp)
    rw [one] at t
    rw [t,sub_eq_add_neg,← mul_neg,← ofReal_neg]
    intro e
    have a := congrArg Complex.re e
    rw [add_re,one_re,zero_re] at a
    linarith [(strip_height (-s)).1]
  change (shiftDisk s 1 - 1) / (shiftDisk s 1 + 1) = shiftDisk s 0
  rw [div_eq_iff hh]
  have g := (div_eq_iff (shiftDisk_ne s (w := 1) (by simp))).mp
    (show (1 + stripCoordinate (-I*s)) / (1 - stripCoordinate (-I*s)*1) =
      shiftDisk s 1 from rfl)
  rw [show shiftDisk s 0 = stripCoordinate (-I*s) by simp [shiftDisk]]
  linear_combination -g

variable {d : ℕ} {K : Set ℝ} {S : ℕ → LineData d} {R : LineData d} {c : ℕ → ℝ}

theorem normalized_center (hk : IsCompact K) (hs : ∀ n u, u ∉ K → (S n).P u = 1)
    (hr : ∀ u ∉ K, R.P u = 1) (h : Tendsto (fun n => (S n).lpWeight) atTop (𝓝 R.lpWeight))
    (hc : Tendsto c atTop atTop) :
    Tendsto (fun n => diskMatrix (S n).forward (shiftDisk (c n) 0)) atTop
      (𝓝 (continued R (-I))) := by
  have e := continued_tendsto hk hs hr h (shift_center_atTop.comp hc) (arcSupport_not_neg_I K)
  exact e.congr fun n => continued_inside (S n) (shiftDisk_norm (c n) (by simp))

theorem normalized_top (hk : IsCompact K) (hs : ∀ n u, u ∉ K → (S n).P u = 1)
    (hr : ∀ u ∉ K, R.P u = 1) (h : Tendsto (fun n => (S n).lpWeight) atTop (𝓝 R.lpWeight))
    (hc : Tendsto c atTop atTop) :
    Tendsto (fun n => continued (S n) I * (diskMatrix (S n).forward (shiftDisk (c n) 0))ᴴ)
      atTop (𝓝 (endRatio R)) := by
  have t := continued_tendsto hk hs hr h tendsto_const_nhds (arcSupport_not_I K)
  exact t.mul (normalized_center hk hs hr h hc).star

theorem normalized_old (hk : IsCompact K) (hs : ∀ n u, u ∉ K → (S n).P u = 1)
    (hr : ∀ u ∉ K, R.P u = 1) (h : Tendsto (fun n => (S n).lpWeight) atTop (𝓝 R.lpWeight))
    (hc : Tendsto c atTop atTop) (x : ℝ) :
    Tendsto (fun n => openTrace (S n) (x - c n) * (diskMatrix (S n).forward (shiftDisk (c n) 0))ᴴ)
      atTop (𝓝 1) := by
  have e : Tendsto (fun n => x - c n) atTop atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [hc.eventually (eventually_ge_atTop (x - b))] with n hn
    linarith
  have t := continued_tendsto hk hs hr h (strip_right_atBot.comp e) (arcSupport_not_neg_I K)
  have u : continued R (-I) * star (continued R (-I)) = 1 :=
    mem_unitaryGroup_iff.mp (end_unitary hk hr).2
  have p := t.mul (normalized_center hk hs hr h hc).star
  rw [u] at p
  exact p

end LieMemory

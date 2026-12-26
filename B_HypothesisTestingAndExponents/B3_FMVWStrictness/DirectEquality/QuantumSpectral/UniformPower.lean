import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

/-! Uniform upper bounds near the zero exponent with a positive logarithmic shift. -/
namespace QuantumSpectral
open Filter
open scoped Topology

private theorem exp_gap (v t : ℝ) :
    Real.exp (v*t) ≤ 1 + t*(v + v*(Real.exp (v*t)-1)) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(v*t)))
    (Real.exp_pos (v*t)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith only [h]

private theorem gap_bound {l v u t : ℝ} (ht : 0 ≤ t) (hl : l ≤ v) (hu : v ≤ u) :
    v*(Real.exp (v*t)-1) ≤ max (l*(Real.exp (l*t)-1)) (u*(Real.exp (u*t)-1)) := by
  rcases le_total 0 v with hp|hp
  · refine le_max_of_le_right ?_
    exact mul_le_mul hu
      (sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu ht)) le_rfl)
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hp ht))) (hp.trans hu)
  · refine le_max_of_le_left ?_
    have cmp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hl ht)
    have b : Real.exp (v*t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hp ht)
    exact (mul_le_mul_of_nonpos_right hl (sub_nonpos.mpr b)).trans
      (mul_le_mul_of_nonpos_left (sub_le_sub cmp le_rfl) (hl.trans hp))

theorem uniform_power {M δ ε : ℝ} (hM : 0 ≤ M) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x : ℝ, 0 ≤ x → x ≤ M →
      x^t ≤ 1 + t*(Real.log (x+δ)+ε) := by
  have edge (v : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, v*(Real.exp (v*t)-1) < ε := by
    have cont : Continuous (fun t : ℝ => v*(Real.exp (v*t)-1)) := by fun_prop
    exact cont.continuousWithinAt.tendsto.eventually_lt_const (by simpa using he)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [pos, edge (Real.log δ), edge (Real.log (M+δ))] with t ht l u
  intro x hx hxM
  have h : 0 < x+δ := add_pos_of_nonneg_of_pos hx hd
  have ll := Real.log_le_log hd (le_add_of_nonneg_left hx)
  have uu := Real.strictMonoOn_log.monotoneOn (show x+δ ∈ Set.Ioi (0:ℝ) from h)
    (show M+δ ∈ Set.Ioi (0:ℝ) from add_pos_of_nonneg_of_pos hM hd)
    (add_le_add hxM (le_refl δ))
  have gap := (gap_bound ht.le ll uu).trans (max_le l.le u.le)
  refine (Real.rpow_le_rpow hx (le_add_of_nonneg_right hd.le) ht.le).trans ?_
  rw [Real.rpow_def_of_pos h]
  exact (exp_gap (Real.log (x+δ)) t).trans (by gcongr)

theorem uniform_power_cont {K : Type} [TopologicalSpace K] [CompactSpace K]
    (f : K → ℝ) (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (δ ε : ℝ) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x : K, (f x)^t ≤ 1+t*(Real.log (f x+δ)+ε) := by
  obtain ⟨M, hM⟩ := (isCompact_range hc).bddAbove
  filter_upwards [uniform_power (le_max_left (0:ℝ) M) hd he] with t ht
  exact fun x => ht _ (hn x) ((hM (Set.mem_range_self x)).trans (le_max_right _ _))

end QuantumSpectral

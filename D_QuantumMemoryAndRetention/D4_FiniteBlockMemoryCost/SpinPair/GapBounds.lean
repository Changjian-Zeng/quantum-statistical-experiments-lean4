import AngleMerge
import Mathlib
noncomputable section
namespace AngleGap
open Real Filter AngleContact AngleCircle AngleArc AngleMerge
open scoped Topology
set_option maxHeartbeats 1500000
variable {ι : Type*} {l : Filter ι}
  {c s r y t W : ι → ℝ} {N i j : ι → ℕ} {C S R b θ : ℝ}

theorem pointwise {c s r θ d A t : ℝ} {N i j : ℕ}
    (h : Interior c s r) (ha : 0 < θ) (hs : θ < π/2)
    (hd : 0 < d) (hA : 1 ≤ A) (ht : 0 < t) (hn : 0 < (N:ℝ))
    (li : d*N ≤ (i:ℝ)) (hi : d*N ≤ (N:ℝ)-i)
    (lj : d*N ≤ (j:ℝ)) (hj : d*N ≤ (N:ℝ)-j)
    (hh : N * t^3 ≤ A)
    (hc : 1 ≤ curve c s r N j * t^2)
    (big : 2*AngleTail.scale (constant (1/A^2) θ) 1 ≤ (N:ℝ)^3)
    (mid : center c s r N j ≤ N * arc c s r N i j θ) :
    good c s r θ d (1/A^2) 1 N i j := by
  let u := (N:ℝ) ^ (1/3:ℝ)
  have pu : 0 < u := by unfold u; positivity
  have eq : u^3 = N := by
    unfold u
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  have ap : 0 < A := by linarith
  have v : u*t ≤ A := by
    by_contra! w
    have e := pow_lt_pow_left₀ w ap.le (show (3:ℕ) ≠ 0 by decide)
    rw [mul_pow,eq] at e
    exact (not_lt.mpr (hh.trans (le_self_pow₀ hA (by decide)))) e
  have m : 1/A^2 * u^2 ≤ curve c s r N j := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    refine le_trans ?_ hc
    rw [mul_assoc, ← mul_pow, one_div, inv_mul_le_iff₀ (sq_pos_of_pos ap),mul_one]
    exact pow_le_pow_left₀ (by positivity) v 2
  exact common h ha hs hd one_pos pu eq li hi lj hj (by positivity) m big (by simpa using mid)

theorem margins {x : ι → ℝ} {a : ℝ} (ha : 0 < a) (hb : a < 1)
    (hx : Tendsto x l (𝓝 a)) :
    ∃ d > 0, ∀ᶠ n in l, d ≤ x n ∧ d ≤ 1 - x n := by
  let d := min a (1-a)/2
  have e := sub_pos.mpr hb
  have v := half_lt_self (lt_min ha e)
  exact ⟨d,half_pos (lt_min ha e),(hx.eventually (le_mem_nhds (v.trans_le (min_le_left _ _)))).and
    ((hx.const_sub 1).eventually (le_mem_nhds (v.trans_le (min_le_right _ _))))⟩

theorem grow {u : ι → ℝ} {a : ℝ} (ha : 0 < a) (ht : Tendsto t l (𝓝 0))
    (h : Tendsto (fun n => u n * t n ^ 2) l (𝓝 a)) :
    Tendsto u l atTop := by
  refine tendsto_atTop.mpr ?_
  intro d
  have e := (ht.pow 2).const_mul d
  norm_num at e
  filter_upwards [e.eventually (gt_mem_nhds (half_pos ha)),
    h.eventually (lt_mem_nhds (half_lt_self ha))] with n hn gn
  by_contra! w
  exact (not_lt.mpr (mul_le_mul_of_nonneg_right w.le (sq_nonneg (t n)))) (hn.trans gn)

end AngleGap


import AirySlope

noncomputable section
namespace AiryTail
open AirySlope Set Filter Topology

variable {A B : ℝ → ℝ}

def equation (A B : ℝ → ℝ) : Prop :=
  (∀ x, HasDerivAt A (B x) x) ∧ (∀ x, HasDerivAt B (x*A x) x)

theorem product_deriv (s : equation A B) (x : ℝ) :
    HasDerivAt (fun t => A t * B t) (B x ^ 2 + x * A x ^ 2) x := by
  convert! (s.1 x).mul (s.2 x) using 1
  ring

theorem square_deriv (s : equation A B) (x : ℝ) :
    HasDerivAt (fun t => A t ^ 2) (2 * (A x * B x)) x := by
  convert! (s.1 x).pow 2 using 1
  norm_num
  ring

theorem product_mono (s : equation A B) : MonotoneOn (fun t => A t * B t) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x _ => (product_deriv s x).continuousAt.continuousWithinAt)
    (fun x _ => (product_deriv s x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(product_deriv s x).deriv]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (interior_subset hx) (sq_nonneg _))

theorem product_nonpos (s : equation A B) (h : Tendsto A atTop (𝓝 0))
    {x : ℝ} (hx : 0 ≤ x) : A x * B x ≤ 0 := by
  by_contra! b
  have h' : Tendsto (fun t => A t ^ 2) atTop (𝓝 0) := by simpa using h.pow 2
  obtain ⟨y,hy⟩ := eventually_atTop.1 ((eventually_ge_atTop x).and
    (h'.eventually_lt_const (show (0:ℝ) < 1 by norm_num)))
  apply bounded_growth (a := y) (L := 1) (v := fun t => 2*(A t * B t))
    (mul_pos (show (0:ℝ) < 2 by norm_num) b) (fun t _ => square_deriv s t)
    (fun t ht => (hy t ht).2.le)
  intro t ht
  exact mul_le_mul_of_nonneg_left (product_mono s hx (hx.trans (hy t ht).1) (hy t ht).1)
    (by norm_num)

theorem square_anti (s : equation A B) (h : Tendsto A atTop (𝓝 0)) :
    AntitoneOn (fun t => A t ^ 2) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x _ => (square_deriv s x).continuousAt.continuousWithinAt)
    (fun x _ => (square_deriv s x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(square_deriv s x).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (product_nonpos s h (interior_subset hx))

theorem positive_axis (s : equation A B) (h : Tendsto A atTop (𝓝 0))
    (pos : ∀ᶠ t in atTop, 0 < A t) (x : ℝ) (hx : 0 ≤ x) : 0 < A x := by
  obtain ⟨y,hy,p⟩ := ((eventually_ge_atTop x).and pos).exists
  by_contra! b
  have cont : ContinuousOn A (Icc x y) := fun z _ => (s.1 z).continuousAt.continuousWithinAt
  obtain ⟨z,hz,zero⟩ := intermediate_value_Icc hy cont (show (0:ℝ) ∈ Icc (A x) (A y) from ⟨b,p.le⟩)
  have w : A y ^ 2 ≤ A z ^ 2 := square_anti s h (hx.trans hz.1) (hx.trans hy) hz.2
  rw [zero] at w
  linarith [pow_pos p 2]

theorem solution_of_tail (s : equation A B) (h : Tendsto A atTop (𝓝 0))
    (pos : ∀ᶠ t in atTop, 0 < A t) : Solution A B := by
  have a := positive_axis s h pos
  have b : StrictMonoOn B (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun x _ =>
      (s.2 x).continuousAt.continuousWithinAt) (fun x hx => ?_)
    rw [interior_Ici,mem_Ioi] at hx
    rw [(s.2 x).deriv]
    exact mul_pos hx (a x hx.le)
  refine ⟨s.1,s.2,a,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro r hr
    have ex : ∃ x, 0 ≤ x ∧ r < B x := by
      by_contra! l
      exact bounded_growth (f := fun t => -A t) (v := fun t => -B t) (a := 0) (L := 0)
        (neg_pos.mpr hr) (fun t _ => (s.1 t).neg)
        (fun t ht => neg_nonpos.mpr (a t ht).le) (fun t ht => neg_le_neg (l t ht))
    obtain ⟨x,hx,hb⟩ := ex
    filter_upwards [eventually_ge_atTop x] with y hy
    exact hb.trans_le (b.monotoneOn hx (hx.trans hy) hy)
  intro r hr
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  by_contra! hn
  exact (product_nonpos s h hx).not_gt (mul_pos (a x hx) (hr.trans_le hn))

end AiryTail

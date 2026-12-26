import AiryIdentities

noncomputable section
namespace AirySlope
open Set Filter Topology

variable {A B : ℝ → ℝ} {x : ℝ}

theorem bounded_growth {f v : ℝ → ℝ} {a L c : ℝ} (hc : 0 < c)
    (df : ∀ x, a ≤ x → HasDerivAt f (v x) x)
    (ub : ∀ x, a ≤ x → f x ≤ L) (lb : ∀ x, a ≤ x → c ≤ v x) : False := by
  obtain ⟨b,hb⟩ := exists_gt (max a (a + (L-f a)/c))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hb
  have h3 : L - f a < (b-a)*c := (div_lt_iff₀ hc).mp (by linarith)
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope f v h1
    (fun x h => (df x h.1).continuousAt.continuousWithinAt)
    (fun x h => df x h.1.le)
  have h4 := (le_div_iff₀ (sub_pos.mpr h1)).mp ((lb t ht.1.le).trans_eq eq)
  linarith [ub b h1.le]

theorem B_increasing (s : Solution A B) : StrictMonoOn B (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun x _ =>
    (s.second x).continuousAt.continuousWithinAt) (fun x hx => ?_)
  rw [interior_Ici,mem_Ioi] at hx
  rw [(s.second x).deriv]
  exact mul_pos hx (s.positive x hx.le)

theorem B_negative (s : Solution A B) (hx : 0 ≤ x) : B x < 0 := by
  have h := B_increasing s (show x ∈ Ici 0 from hx) (show x+1 ∈ Ici 0 from by
    rw [mem_Ici]; linarith) (by linarith)
  by_contra! hn
  obtain ⟨t,ht,lt⟩ := ((eventually_ge_atTop (x+1)).and
    (s.decay.eventually_lt_const (hn.trans_lt h))).exists
  exact lt.not_ge ((B_increasing s).monotoneOn (show x+1 ∈ Ici 0 from by
    rw [mem_Ici]; linarith) (show t ∈ Ici 0 from by rw [mem_Ici]; linarith) ht)

theorem A_decreasing (s : Solution A B) : StrictAntiOn A (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun x _ =>
    (s.first x).continuousAt.continuousWithinAt) (fun x hx => ?_)
  rw [(s.first x).deriv]
  exact B_negative s (interior_subset hx)

theorem P_decreasing (s : Solution A B) : StrictAntiOn (P A B) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun x _ =>
    (P_deriv s x).continuousAt.continuousWithinAt) (fun x hx => ?_)
  rw [(P_deriv s x).deriv]
  exact neg_lt_zero.mpr (pow_pos (s.positive x (interior_subset hx)) 2)

theorem P_positive (s : Solution A B) (hx : 0 ≤ x) : 0 < P A B x := by
  by_contra! h
  let a := x+1
  have ha : 0 ≤ a := by unfold a; linarith
  have hp : 0 < -P A B a :=
    neg_pos.mpr ((P_decreasing s hx ha (by unfold a; linarith)).trans_le h)
  apply bounded_growth (f := B) (v := fun t => t*A t) (a := a) (L := 0)
    (div_pos hp (s.positive a ha)) (fun t _ => s.second t)
    (fun t ht => (B_negative s (ha.trans ht)).le)
  intro t ht
  have ht0 := ha.trans ht
  have q := (P_decreasing s).antitoneOn ha ht0 ht
  have l := (A_decreasing s).antitoneOn ha ht0 ht
  rw [div_le_iff₀ (s.positive a ha)]
  have w := mul_le_mul_of_nonneg_left l (mul_nonneg ht0 (s.positive t ht0).le)
  change B t ^ 2 - t*A t ^ 2 ≤ P A B a at q
  linarith [sq_nonneg (B t)]

theorem dg_positive (s : Solution A B) (hx : 0 ≤ x) : 0 < dg A B x := by
  have a := s.positive x hx
  rw [dg_eq B a.ne']
  exact div_pos (P_positive s hx) (pow_pos a _)

theorem H_decreasing (s : Solution A B) : StrictAntiOn (H A B) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun x hx =>
    (H_deriv s (s.positive x hx).ne').continuousAt.continuousWithinAt) (fun x hx => ?_)
  have h : 0 ≤ x := interior_subset hx
  rw [(H_deriv s (s.positive x h).ne').deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (dg_positive s h))
    (P_positive s h)

theorem small_root (s : Solution A B) {c : ℝ} (hx : 0 ≤ x)
    (h : H A B x ≤ -c) (b : -B x ≤ c/2) : Real.sqrt (A x) ≤ -B x := by
  have a := s.positive x hx
  have bp := neg_pos.mpr (B_negative s hx)
  have l : P A B x ≤ B x ^ 2 := sub_le_self _ (mul_nonneg hx (sq_nonneg _))
  have d : c ≤ 2 * (-B x / A x) * P A B x := by
    rw [H,g] at h
    linarith [sq_nonneg (A x)]
  have u : c ≤ 2 * (-B x) / A x * B x ^ 2 := by
    rw [mul_div_assoc]
    exact d.trans (mul_le_mul_of_nonneg_left l (mul_nonneg (by norm_num) (div_pos bp a).le))
  rw [div_mul_eq_mul_div,le_div_iff₀ a] at u
  have z : A x ≤ B x ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (-B x) from by positivity)
    exact (mul_le_mul_of_nonneg_right (by linarith : 2 * (-B x) ≤ c) a.le).trans u
  exact (Real.sqrt_le_iff).mpr ⟨bp.le,by simpa using z⟩

theorem H_positive (s : Solution A B) (hx : 0 ≤ x) : 0 < H A B x := by
  by_contra! h
  let a := x+1
  have ha : 0 ≤ a := by unfold a; linarith
  let c := -H A B a
  have hp : 0 < c :=
    neg_pos.mpr ((H_decreasing s hx ha (by unfold a; linarith)).trans_le h)
  obtain ⟨b,hb⟩ := eventually_atTop.1
    ((eventually_ge_atTop a).and (s.decay.eventually_const_lt (show -(c/2) < 0 by linarith)))
  have tb (t) (ht : b ≤ t) := ha.trans (hb t ht).1
  apply bounded_growth (f := fun t => -Real.sqrt (A t)) (v := fun t => -(B t / (2*Real.sqrt (A t))))
    (a := b) (L := 0) (show (0 : ℝ) < 1/2 by norm_num)
    (fun t ht => ((s.first t).sqrt (s.positive t (tb t ht)).ne').neg)
    (fun t _ => neg_nonpos.mpr (Real.sqrt_nonneg _))
  intro t ht
  have ht0 := tb t ht
  have q : H A B t ≤ -c := by
    unfold c
    rw [neg_neg]
    exact (H_decreasing s).antitoneOn ha ht0 (hb t ht).1
  have r := small_root s ht0 q (by linarith [(hb t ht).2])
  rw [← neg_div,le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 (s.positive t ht0)))]
  linarith

end AirySlope

import AirySlope

noncomputable section
namespace AiryWindow
open AirySlope Set Filter Topology

variable {A B : ℝ → ℝ} {x : ℝ}

def lower (A B : ℝ → ℝ) (x : ℝ) :=
  min (A x) (min (g A B x) (min (dg A B x) (-ddg A B x)))

def upper (A B : ℝ → ℝ) (x : ℝ) := max 1 (max (g A B x) (dg A B x))

theorem lower_continuous (s : Solution A B) (a : A x ≠ 0) : ContinuousAt (lower A B) x := by
  have cg := (g_deriv s a).continuousAt
  have ch := (dg_deriv s a).continuousAt
  have cj : ContinuousAt (ddg A B) x :=
    ((continuousAt_const.mul cg).mul ch).sub continuousAt_const
  exact (s.first x).continuousAt.min (cg.min (ch.min cj.neg))

theorem upper_continuous (s : Solution A B) (a : A x ≠ 0) : ContinuousAt (upper A B) x :=
  continuousAt_const.max ((g_deriv s a).continuousAt.max (dg_deriv s a).continuousAt)

theorem lower_positive (s : Solution A B) (hx : 0 ≤ x) : 0 < lower A B x := by
  have a := s.positive x hx
  have b : ddg A B x < 0 := by
    rw [ddg_eq B a.ne']
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (H_positive s hx)) (pow_pos a _)
  exact lt_min a (lt_min (slope_signs s hx).1 (lt_min (dg_positive s hx) (neg_pos.mpr b)))

theorem left_interval (s : Solution A B) :
    ∃ r > 0, ∀ x, -r ≤ x → 0 < lower A B x := by
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), 0 < lower A B t :=
    (lower_continuous s (s.positive 0 le_rfl).ne').tendsto.eventually_const_lt
      (lower_positive s le_rfl)
  obtain ⟨a,ha,h⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨a/2,half_pos ha,fun t ht => ?_⟩
  rcases le_total 0 t with hn|hn
  · exact lower_positive s hn
  apply h
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

theorem compact_control (s : Solution A B) :
    ∃ r > 0, ∀ M : ℝ, 0 ≤ M → ∃ c > 0, ∃ U : ℝ, 0 < U ∧
      ∀ x ∈ Icc (-r) M, c ≤ A x ∧ c ≤ g A B x ∧ c ≤ dg A B x ∧
        c ≤ -ddg A B x ∧ g A B x ≤ U ∧ dg A B x ≤ U := by
  obtain ⟨r,hr,h⟩ := left_interval s
  refine ⟨r,hr,fun M hM => ?_⟩
  have ne : (Icc (-r) M).Nonempty := ⟨0,neg_nonpos.mpr hr.le,hM⟩
  have p (x) (hx : x ∈ Icc (-r) M) : A x ≠ 0 :=
    ((h x hx.1).trans_le (min_le_left _ _)).ne'
  obtain ⟨u,hu,lo⟩ := isCompact_Icc.exists_isMinOn ne
    (f := lower A B) (fun x hx => (lower_continuous s (p x hx)).continuousWithinAt)
  obtain ⟨v,_,hi⟩ := isCompact_Icc.exists_isMaxOn ne
    (f := upper A B) (fun x hx => (upper_continuous s (p x hx)).continuousWithinAt)
  refine ⟨_,h u hu.1,upper A B v,zero_lt_one.trans_le (le_max_left _ _),fun x hx => ?_⟩
  have b : lower A B u ≤ lower A B x := lo hx
  have d : upper A B x ≤ upper A B v := hi hx
  simp only [lower,le_min_iff] at b
  simp only [upper,max_le_iff] at d
  exact ⟨b.1,b.2.1,b.2.2.1,b.2.2.2,d.2.1,d.2.2⟩

theorem log_interval (s : Solution A B) :
    ∃ r > 0, ∀ M : ℝ, 0 ≤ M → ∃ c > 0, ∀ x ∈ Icc (-r) M,
      let f := fun y => Real.log (A y)
      c ≤ A x ∧ deriv f x ≤ -c ∧ deriv (deriv f) x ≤ -c ∧
        c ≤ deriv (deriv (deriv f)) x := by
  obtain ⟨r,hr,h⟩ := compact_control s
  refine ⟨r,hr,fun M hM => ?_⟩
  obtain ⟨c,hc,_,_,k⟩ := h M hM
  refine ⟨c,hc,fun x hx => ?_⟩
  obtain ⟨a,b,d,e,_⟩ := k x hx
  have p := (hc.trans_le a).ne'
  dsimp only
  rw [(first_log s p).deriv,(second_log s p).deriv,(third_log s p).deriv]
  exact ⟨a,neg_le_neg b,neg_le_neg d,e⟩

end AiryWindow

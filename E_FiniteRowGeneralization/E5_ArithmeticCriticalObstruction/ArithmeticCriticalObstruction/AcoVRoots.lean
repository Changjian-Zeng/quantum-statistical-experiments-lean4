import Mathlib

namespace ArithmeticCriticalObstruction
open Filter Topology Set Metric

theorem eval_limit {A : Type} [CommRing A] (f : A →+* ℝ) (g : ℕ → A →+* ℝ)
    (h : ∀ a, Tendsto (fun n => g n a) atTop (nhds (f a)))
    (p : Polynomial A) (y : ℝ) (z : ℕ → ℝ) (hz : Tendsto z atTop (nhds y)) :
    Tendsto (fun n => (p.map (g n)).eval (z n)) atTop (nhds ((p.map f).eval y)) := by
  simp only [Polynomial.eval_map,Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  exact tendsto_finsetSum p.support (fun i _ => (h (p.coeff i)).mul (hz.pow i))

theorem simple_root_signs (p : Polynomial ℝ) (y : ℝ)
    (he : p.eval y = 0) (hd : p.derivative.eval y ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    (∃ a ∈ ball y ε, p.eval a < 0) ∧ (∃ b ∈ ball y ε, 0 < p.eval b) := by
  constructor
  · by_contra! h
    have hm : IsLocalMin (fun x => p.eval x) y := by
      filter_upwards [ball_mem_nhds y hε] with x hx
      exact he.trans_le (h x hx)
    exact hd (hm.hasDerivAt_eq_zero (p.hasDerivAt y))
  · by_contra! h
    have hm : IsLocalMax (fun x => p.eval x) y := by
      filter_upwards [ball_mem_nhds y hε] with x hx
      exact (h x hx).trans_eq he.symm
    exact hd (hm.hasDerivAt_eq_zero (p.hasDerivAt y))

theorem approximate_roots {A : Type} [CommRing A] (f : A →+* ℝ) (g : ℕ → A →+* ℝ)
    (h : ∀ a, Tendsto (fun n => g n a) atTop (nhds (f a)))
    (p : Polynomial A) (y : ℝ) (he : (p.map f).eval y = 0)
    (hd : (p.map f).derivative.eval y ≠ 0) :
    ∃ z : ℕ → ℝ, Tendsto z atTop (nhds y) ∧
      ∀ᶠ n in atTop, (p.map (g n)).eval (z n) = 0 := by
  let S (n : ℕ) := {x : ℝ | (p.map (g n)).eval x = 0}
  have near (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∃ x ∈ S n, dist x y < ε := by
    obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := simple_root_signs _ y he hd ε hε
    have hl (x : ℝ) := eval_limit f g h p x (fun _ => x) tendsto_const_nhds
    filter_upwards [(hl a).eventually_lt_const ha',(hl b).eventually_const_lt hb'] with n h₁ h₂
    obtain ⟨x,hx,hx'⟩ := intermediate_value_uIcc (a := a) (b := b)
      (p.map (g n)).continuous.continuousOn (Icc_subset_uIcc ⟨h₁.le,h₂.le⟩)
    have hc : (ball y ε).OrdConnected := by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
    exact ⟨x,hx',mem_ball.mp (hc.uIcc_subset ha hb hx)⟩
  have pick (n : ℕ) :
      ∃ x : ℝ, (S n).Nonempty → x ∈ S n ∧ infDist y (S n) = dist y x := by
    by_cases hn : (S n).Nonempty
    · have hs : IsClosed (S n) := isClosed_eq (p.map (g n)).continuous continuous_const
      obtain ⟨x,hx,heq⟩ := hs.exists_infDist_eq_dist hn y
      exact ⟨x,fun _ => ⟨hx,heq⟩⟩
    · exact ⟨y,fun h' => (hn h').elim⟩
  choose z hz using pick
  refine ⟨z,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε hε
    filter_upwards [near ε hε] with n hn
    obtain ⟨x,hx,hx'⟩ := hn
    rw [dist_comm,← (hz n ⟨x,hx⟩).2]
    exact lt_of_le_of_lt (infDist_le_dist_of_mem hx) ((dist_comm y x).trans_lt hx')
  · filter_upwards [near 1 zero_lt_one] with n hn
    obtain ⟨x,hx,_⟩ := hn
    exact (hz n ⟨x,hx⟩).1

end ArithmeticCriticalObstruction

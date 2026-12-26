import ScoreControl

noncomputable section
namespace AngleScore
open Real Filter Topology Set

variable {ι : Type*} {l : Filter ι} {a b u : ι → ℝ} {A B : ℝ}

set_option maxHeartbeats 700000 in
theorem speed_continuous (h : 0 < min A (A+B)) (v : ℝ) :
    ContinuousAt (fun x : ℝ × ℝ × ℝ => speed x.1 x.2.1 v x.2.2) (A,B,0) := by
  have g : edge A B v 0 ≠ 0 := by
    rw [edge,E_zero,mul_one,← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (h.trans_le (min_le_right _ _)).ne'
  unfold speed
  have m : Continuous (fun x : ℝ × ℝ × ℝ => (x.2.1:ℂ)*(E v x.2.2*Z v)) := by
    unfold E; fun_prop
  have d : Continuous (fun x : ℝ × ℝ × ℝ => edge x.1 x.2.1 v x.2.2) := by
    unfold edge E; fun_prop
  exact m.continuousAt.div d.continuousAt g

theorem quotient_limit (h : 0 < min A (A+B)) (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B))
    (hu : Tendsto u l (𝓝 0)) (hp : ∀ᶠ n in l, 0 < u n) (v : ℝ) :
    Tendsto (fun n => quotient (a n) (b n) (u n) v) l (𝓝 (((B/(A+B):ℝ):ℂ)*Z v)) := by
  rw [← speed_zero,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,d⟩ := Metric.continuousAt_iff.mp (speed_continuous h v) (ε/2) (half_pos hε)
  have g : Tendsto (fun n => |u n*v|) l (𝓝 0) := by simpa using (hu.mul_const v).abs
  have m := (ha.min (ha.add hb)).eventually_const_lt h
  filter_upwards [m,hp,Metric.tendsto_nhds.mp ha δ hδ,Metric.tendsto_nhds.mp hb δ hδ,
    hu.eventually_lt_const hδ,g.eventually_lt_const Real.pi_div_two_pos] with n hn p f k w z
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply quotient_control hn p z
  intro t ht
  have s : dist t 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt w
  have r := d (x := (a n,b n,t)) (by
    rw [Prod.dist_eq,Prod.dist_eq]
    exact max_lt f (max_lt k s))
  rw [dist_eq_norm] at r
  exact r.le

theorem uniform_bound (h : 0 < min A (A+B)) (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B))
    (hp : ∀ᶠ n in l, 0 < u n) {θ : ℝ} (hθ : θ < π/2) :
    ∃ K > 0, ∀ᶠ n in l, ∀ v : ℝ, |u n*v| ≤ θ →
      ‖quotient (a n) (b n) (u n) v‖ ≤ K*(1+|v|) := by
  have m := ha.min (ha.add hb)
  have f := hb.abs.div m h.ne'
  refine ⟨|B| / min A (A+B)+1,by positivity,?_⟩
  filter_upwards [m.eventually_const_lt h,hp,
    f.eventually_lt_const (lt_add_one _)] with n hn p d
  intro v hv
  exact (quotient_bound hn p (hv.trans_lt hθ)).trans
    (mul_le_mul_of_nonneg_right d.le (by positivity))

end AngleScore
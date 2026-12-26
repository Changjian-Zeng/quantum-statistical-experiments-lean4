import PatchBalance

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2200000
variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {n j : ℕ → ℕ} {x : ℝ} {f : ℝ → ℝ}


variable {m : J → ℕ} {A B : Chart J O} {r h ε c d : ℝ}

theorem weight_one (f : ℝ → ℝ) (n j : ℕ) :
    weight f n (j+1) / weight f n j = exp (-f (parameter n j)) := by
  rw [weight_next]
  simp [ahead]

omit [DecidableEq O] in
theorem Sample.close (s : Sample n j x) (hf : Continuous f)
    (ha : A.smooth) (p : Equilibrium f m A)
    (v : |d * exp (-f (position x)) - c| < ε * c) :
    ∀ᶠ k in atTop, CloseFlow (n k) m (weight f (n k)) (A.sample (n k)) c d ε (j k) := by
  have g : Tendsto (fun k => weight f (n k) (j k+1) / weight f (n k) (j k)) atTop
      (𝓝 (exp (-f (position x)))) := by
    simp only [weight_one]
    exact (hf.continuousAt.tendsto.comp s.here).neg.rexp
  have u := (((g.const_mul d).sub_const c).sub (s.flow_limit hf ha p)).abs
  rw [sub_zero] at u
  filter_upwards [u.eventually (gt_mem_nhds v)] with k hk
  have w := weight_pos f (n k) (j k)
  rw [CloseFlow,← mul_assoc,← div_lt_iff₀ w,← abs_of_pos w,← abs_div]
  simp only [abs_of_pos w,sub_div,mul_div_assoc,div_self w.ne',mul_one]
  exact hk

omit [DecidableEq O] in
theorem tilt_close (hf : Continuous f) (ha : A.smooth) (hb : B.smooth)
    (p : Equilibrium f m A) (q : Equilibrium (fun t => f t-h) m B)
    (hr : 0 < r) (he : 0 < ε) (hh : |exp h - 1| < ε) :
    ∀ᶠ n in atTop, ∀ k : Fin (n+1), ∃ c d : ℝ, 0 < c ∧ 0 ≤ d ∧ c*2 ≤ r ∧ d ≤ r ∧
      CloseFlow n m (weight f n) (A.sample n) c d ε k.val ∧
      CloseFlow n m (tilt (weight f n) h) (B.sample n) c d ε k.val := by
  apply uniform
  intro n j x s
  let u := exp (-f (position x))
  have hu : 0 < u := exp_pos _
  let d := r / (2 * (1+u))
  let c := d * u
  have hd : 0 < d := by unfold d; positivity
  have hc : 0 < c := mul_pos hd hu
  have a : c*2 ≤ r := by
    unfold c d
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  have b : d ≤ r := by
    unfold d
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have l : |d * exp (-f (position x)) - c| < ε * c := by
    change |c-c| < _
    rw [sub_self,abs_zero]
    exact mul_pos he hc
  have z : |d * exp (-(f (position x)-h)) - c| < ε * c := by
    rw [neg_sub,sub_eq_add_neg h,exp_add]
    have t : d * (exp h * exp (-f (position x))) - c = (exp h - 1)*c := by
      unfold c u
      ring
    rw [t,abs_mul,abs_of_pos hc]
    exact mul_lt_mul_of_pos_right hh hc
  filter_upwards [s.close hf ha p l,s.close (hf.sub continuous_const) hb q z] with k u v
  refine ⟨c,d,hc,hd.le,a,b,u,?_⟩
  have eq : tilt (weight f (n k)) h = weight (fun t => f t-h) (n k) :=
    funext fun i => (weight_twist f h (n k) i).symm
  rw [eq]
  exact v

end FlagSplice

import FrequencyIndex
noncomputable section
namespace SpectralPairs
open Filter Topology

theorem decay_factor {r x v : ℝ} (pr : 0 < r) (rx : r < x) (N k : ℕ) :
    Tendsto (fun j : ℕ => (r/x)^(j-N) / (v/(j:ℝ))^k + v/j) atTop (𝓝 0) := by
  have hx := pr.trans rx
  have h := tendsto_pow_const_mul_const_pow_of_lt_one k (div_pos pr hx).le
    ((div_lt_one hx).mpr rx)
  have l := h.div_const ((r/x)^N * v^k)
  have l' : Tendsto (fun j : ℕ => v/(j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := l.add l'
  rw [zero_div,zero_add] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop N] with j ge
  rw [pow_sub₀ _ (div_pos pr hx).ne' ge,div_pow v]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem other_power {x r t y : ℝ} {k l : ℕ} (px : 0 < x) (pr : 0 < r)
    (py : 0 < y) (pt : 0 < t) (lt : t ≤ 1) (n : ℕ)
    (h : y ≤ r ∨ (y = x ∧ k ≤ l)) (ne : (y,l) ≠ (x,k)) :
    y^n*t^l ≤ (x^n*t^k) * ((r/x)^n / t^k + t) := by
  have z : 0 ≤ (r/x)^n/t^k := by positivity
  rw [mul_add]
  rcases h with h | ⟨rfl,h⟩
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [div_pow, show x^n*t^k*(r^n / x^n / t^k) = r^n from by field_simp]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ pt.le lt) |>.trans
      (pow_le_pow_left₀ py.le h _)
  have v : k < l := h.lt_of_ne fun e => ne (by rw [e])
  apply le_add_of_nonneg_of_le (by positivity)
  rw [mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pt.le lt v) (by positivity)

theorem dominant_estimate {a : ℝ × ℕ → ℝ} (ha : Summable a)
    (hp : ∀ i, a i ≠ 0 → 0 < i.1) {x r t : ℝ} {k : ℕ}
    (px : 0 < x) (pr : 0 < r) (pt : 0 < t) (lt : t ≤ 1)
    (h : ∀ y l, a (y,l) ≠ 0 → (y ≤ r ∨ (y = x ∧ k ≤ l)))
    {n : ℕ} (hs : HasSum (fun i => a i * (i.1^n * t^i.2)) 0) :
    |a (x,k)| ≤ (∑' i, ‖a i‖) * ((r/x)^n / t^k + t) := by
  let f := fun i : ℝ × ℕ => a i * (i.1^n * t^i.2)
  let g := fun i => f i - if i = (x,k) then f (x,k) else 0
  let u := (r/x)^n / t^k + t
  have hg : HasSum g (-f (x,k)) := by
    simpa only [zero_sub] using hs.sub (hasSum_ite_eq (x,k) (f (x,k)))
  have le (i) : ‖g i‖ ≤ ‖a i‖ * ((x^n*t^k)*u) := by
    have nonneg : 0 ≤ ‖a i‖ * ((x^n*t^k)*u) := by unfold u; positivity
    by_cases e : i = (x,k)
    · simpa [g,e] using nonneg
    by_cases eq : a i = 0
    · simp [g,e,f,eq]
    have yi := hp i eq
    rw [show g i = a i * (i.1^n*t^i.2) by simp [g,e,f], norm_mul,Real.norm_eq_abs (i.1^n * _),
      abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (other_power px pr yi pt lt n (h i.1 i.2 eq) e)
      (norm_nonneg _)
  have b := (norm_tsum_le_tsum_norm hg.summable.norm).trans
    (hg.summable.norm.tsum_le_tsum le (ha.norm.mul_right _))
  rw [hg.tsum_eq,norm_neg,tsum_mul_right] at b
  change ‖a (x,k)*(x^n*t^k)‖ ≤ _ at b
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < x^n*t^k by positivity),
    mul_comm (x^n*t^k) u,← mul_assoc _ u (x^n*t^k)] at b
  exact le_of_mul_le_mul_right b (by positivity)

theorem grouped_vanish {S : Set ℝ} (hS : SparseAbove S)
    (p : ∀ x ∈ S, 0 < x) {a : ℝ × ℕ → ℝ} (ha : Summable a)
    (inc : ∀ i, a i ≠ 0 → i.1 ∈ S) (N : ℕ) {v : ℝ} (hv : 0 < v)
    (hz : ∀ᶠ j : ℕ in atTop, HasSum (fun i => a i * (i.1^(j-N) * (v/(j:ℝ))^i.2)) 0) :
    ∀ i, a i = 0 := by
  by_contra! bad
  obtain ⟨x,k,nz,px,r,pr,rx,order⟩ := greatest_base hS p inc bad
  have t : Tendsto (fun j : ℕ => v/(j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have l := (decay_factor (v := v) pr rx N k).const_mul (∑' i, ‖a i‖)
  rw [mul_zero] at l
  have q : |a (x,k)| ≤ 0 := by
    apply ge_of_tendsto l
    filter_upwards [hz,t.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with j h lt pos
    exact dominant_estimate ha (fun i hi => p _ (inc i hi)) px pr (by positivity) lt.le order h
  exact nz (abs_nonpos_iff.mp q)

end SpectralPairs



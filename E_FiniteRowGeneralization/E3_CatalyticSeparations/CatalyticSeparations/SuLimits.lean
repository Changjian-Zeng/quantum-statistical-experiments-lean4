import QuantumCommon.EdgeRegionScalar

/-! Scalar limits for the pair of rows used in the upper bound. -/
namespace CatSep
open QuantumCommon Filter Topology
open scoped ENNReal

local notation "nearPair" =>
  (fun (u s z : ℝ) => edgeSeg (1-u) (1-z*u) s + 2 * edgeSeg (u/2) (z*u/2) s)

private theorem seg_at_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (edgeSeg a b) (𝓝[>] 0) (𝓝 a) := by
  have hc : Continuous (edgeSeg a b) := by
    unfold edgeSeg
    simp only [ite_eq_left (And.intro ha hb)]
    fun_prop
  simpa [edgeSeg, ha, hb] using
    (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto

private theorem seg_right {x s y : ℝ} {f : ℝ → ℝ} (hx : 0 < x) (hs : 0 < s)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 y)) (hp : ∀ᶠ z in 𝓝[>] 0, 0 < f z) :
    Tendsto (fun z => edgeSeg x (f z) s) (𝓝[>] 0) (𝓝 (x * (y/x)^s)) := by
  apply (((hf.div_const x).rpow_const (Or.inr hs.le)).const_mul x).congr'
  filter_upwards [hp] with z hz
  rw [Real.rpow_def_of_pos (div_pos hz hx), mul_comm _ s, edgeSeg,
    ite_eq_left (And.intro hx hz)]

private theorem near_pair_limit {u s : ℝ} (hu : 0 < u) (hv : u < 1) (hs : 0 < s) :
    Tendsto (nearPair u s) (𝓝[>] 0) (𝓝 (edgeSeg (1-u) 1 s)) := by
  have h : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have h₁ : Tendsto (fun z => 1-z*u) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_mul, sub_zero] using (h.mul_const u).const_sub 1
  have h₂ : Tendsto (fun z => z*u/2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, zero_div] using (h.mul_const u).div_const 2
  have hx := sub_pos.mpr hv
  have e₁ := seg_right hx hs h₁ (h₁.eventually (lt_mem_nhds zero_lt_one))
  have e₂ := seg_right (half_pos hu) hs h₂ (by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with z hz
    exact half_pos (mul_pos hz.1 hu))
  have g := e₁.add (e₂.const_mul 2)
  rw [zero_div, Real.zero_rpow hs.ne', mul_zero, mul_zero, add_zero,
    Real.rpow_def_of_pos (div_pos zero_lt_one hx), mul_comm _ s] at g
  rw [show edgeSeg (1-u) 1 s = _ from ite_eq_left (And.intro hx zero_lt_one)]
  exact g

private theorem bound_limit {a b : ℝ} {A B : ℝ → ℝ} {R : ℝ≥0∞}
    (ha : 0 < a) (hb : 0 < b) (hc : b < 1)
    (hA : Tendsto A (𝓝[>] 0) (𝓝 a)) (hB : Tendsto B (𝓝[>] 0) (𝓝 b))
    (h : ∀ z ∈ Set.Ioo (0:ℝ) 1, 0 < A z → 0 < B z → B z < 1 →
      R ≤ ENNReal.ofReal (Real.log (A z) / Real.log (B z))) :
    R ≤ ENNReal.ofReal (Real.log a / Real.log b) := by
  apply ge_of_tendsto (ENNReal.tendsto_ofReal
    ((hA.log ha.ne').div (hB.log hb.ne') (Real.log_neg hb hc).ne))
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one),
    hA.eventually (lt_mem_nhds ha), hB.eventually (Ioo_mem_nhds hb hc)] with z hz hz' hz''
  exact h z hz hz' hz''.1 hz''.2

/-- First move the reset row back to the anchor, then approach the profile endpoint. -/
theorem pair_limit {k : ℕ} {u : ℝ} {R : ℝ≥0∞} (hu : 0 < u) (hv : u < 1)
    (h : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ z ∈ Set.Ioo (0:ℝ) 1,
      0 < edgeSeg ((1-u)^k) (1/2) s → 0 < nearPair u s z → nearPair u s z < 1 →
      R ≤ ENNReal.ofReal (Real.log (edgeSeg ((1-u)^k) (1/2) s) /
        Real.log (nearPair u s z))) :
    R ≤ k := by
  have hx := sub_pos.mpr hv
  have hy : 1-u < 1 := sub_lt_self _ hu
  have ha := pow_pos hx k
  have hq : ENNReal.ofReal (Real.log ((1-u)^k) / Real.log (1-u)) = k := by
    rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_neg hx hy).ne, ENNReal.ofReal_natCast]
  rw [← hq]
  apply bound_limit ha hx hy (seg_at_zero ha (by norm_num : (0:ℝ) < 1/2))
    (seg_at_zero hx zero_lt_one)
  intro s hs h₁ h₂ h₃
  exact bound_limit h₁ h₂ h₃ (A := fun _ => edgeSeg ((1-u)^k) (1/2) s)
    tendsto_const_nhds (near_pair_limit hu hv hs.1) (h s hs)

end CatSep

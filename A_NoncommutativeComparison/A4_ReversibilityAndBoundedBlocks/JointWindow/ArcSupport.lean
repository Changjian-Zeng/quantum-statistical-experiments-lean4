import TraceFamily

noncomputable section
namespace LieMemory
open Matrix Complex Filter Topology Set
open scoped ComplexConjugate Real Matrix.Norms.L2Operator

def arcSupport (K : Set ℝ) : Set ℂ :=
  (fun u : ℝ => stripCoordinate (1 + I * u)) '' K ∪
  (fun u : ℝ => stripCoordinate (-1 + I * u)) '' K

theorem arcSupport_compact {K : Set ℝ} (hk : IsCompact K) : IsCompact (arcSupport K) := by
  have hc (a : ℂ) (ha : |a.re| = 1) :
      Continuous (fun u : ℝ => stripCoordinate (a + I * u)) := by
    have h : Continuous (fun u : ℝ => a + I * u) := by fun_prop
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (stripCoordinate_edge_continuous (w := a + I * u) (by simpa using ha)).comp
      (f := fun x : ℝ => a + I * x) h.continuousAt
  exact (hk.image (hc 1 (by simp))).union (hk.image (hc (-1) (by simp)))

theorem arcSupport_re_ne {K : Set ℝ} {z : ℂ} (hz : z ∈ arcSupport K) : z.re ≠ 0 := by
  rcases hz with ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩
  · exact (strip_height u).1.ne'
  · exact (strip_height_left u).1.ne

theorem arcSupport_not_I (K : Set ℝ) : I ∉ arcSupport K :=
  fun h => arcSupport_re_ne h I_re

theorem arcSupport_not_neg_I (K : Set ℝ) : -I ∉ arcSupport K :=
  fun h => arcSupport_re_ne h (by simp)

theorem arcSupport_height {K : Set ℝ} {z : ℂ} (hz : z ∈ arcSupport K) :
    boundaryHeight z ∈ K := by
  rcases hz with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · rwa [(strip_height u).2]
  · rwa [(strip_height_left u).2]

theorem arcSupport_right_off {K : Set ℝ} {u : ℝ} (hu : u ∉ K) :
    stripCoordinate (1 + I * u) ∉ arcSupport K := by
  intro h
  apply hu
  simpa only [(strip_height u).2] using arcSupport_height h

theorem arcSupport_left_off {K : Set ℝ} {u : ℝ} (hu : u ∉ K) :
    stripCoordinate (-1 + I * u) ∉ arcSupport K := by
  intro h
  apply hu
  simpa only [(strip_height_left u).2] using arcSupport_height h

theorem arcSupport_of_height {K : Set ℝ} {z : ℂ} (hz : ‖z‖ = 1)
    (hr : z.re ≠ 0) (hk : boundaryHeight z ∈ K) : z ∈ arcSupport K := by
  let u := boundaryHeight z
  rcases lt_or_gt_of_ne hr with hn | hp
  · right
    refine ⟨u, hk, ?_⟩
    let w := stripCoordinate (-1 + I * u)
    have hw : w.re < 0 := (strip_height_left u).1
    have hm : ∀ v : ℂ, boundaryHeight (-conj v) = boundaryHeight v := by
      intro v
      simp [boundaryHeight]
    have e : -conj w = -conj z := by
      apply right_height_injective
      · rw [norm_neg, norm_conj, stripCoordinate_left]
      · rw [norm_neg, norm_conj, hz]
      · rw [neg_re, conj_re]
        exact neg_pos.mpr hw
      · rw [neg_re, conj_re]
        exact neg_pos.mpr hn
      · rw [hm, hm]
        exact (strip_height_left u).2
    exact (starRingEnd ℂ).injective (neg_injective e)
  · left
    exact ⟨u, hk, right_height_injective (stripCoordinate_right u) hz
      (strip_height u).1 hp (strip_height u).2⟩

theorem circleData_off {d : ℕ} {P : ℝ → Space d} {K : Set ℝ}
    (hp : ∀ u ∉ K, P u = 1) (t : BoundaryCircle) (ht : fourier 1 t ∉ arcSupport K) :
    circleData P t = 1 := by
  have hu (h : (fourier 1 t).re ≠ 0) : P (boundaryHeight (fourier 1 t)) = 1 :=
    hp _ fun hk => ht (arcSupport_of_height (circle_first_norm t) h hk)
  unfold circleData edgeField
  split
  · rename_i h
    exact hu h.ne'
  split
  · rename_i h
    rw [hu h.ne]
    simp
  · rfl

theorem strip_right_distance (u : ℝ) :
    ‖stripCoordinate (1 + I * u) - I‖ ^ 2 = 4 / (Real.exp (π * u) + 1) := by
  let w := stripCoordinate (1 + I * u)
  have he : (1 + w.im) / (1 - w.im) = Real.exp (π * u) := strip_height_ratio u
  have hn : 1 - w.im ≠ 0 := by
    intro h
    rw [h, div_zero] at he
    exact (Real.exp_pos _).ne he
  have hs := (div_eq_iff hn).mp he
  change ‖w - I‖ ^ 2 = _
  rw [← normSq_eq_norm_sq, normSq_sub, normSq_I, conj_I, mul_neg, neg_re, mul_I_re,
    neg_neg, normSq_eq_norm_sq, stripCoordinate_right, one_pow,
    eq_div_iff (by positivity)]
  nlinarith

theorem strip_right_atTop :
    Tendsto (fun u : ℝ => stripCoordinate (1 + I * u)) atTop (𝓝 I) := by
  have h : Tendsto (fun u : ℝ => Real.exp (π * u)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos Real.pi_pos).mpr tendsto_id)
  have h₁ : Tendsto (fun u : ℝ => Real.exp (π * u) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) h
  have h₂ : Tendsto (fun u : ℝ => ‖stripCoordinate (1 + I * u) - I‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [strip_right_distance]
    exact tendsto_const_nhds.div_atTop h₁
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h₂.sqrt

theorem strip_right_atBot :
    Tendsto (fun u : ℝ => stripCoordinate (1 + I * u)) atBot (𝓝 (-I)) := by
  have eq (u : ℝ) : conj (stripCoordinate (1 + I * ↑(-u))) = stripCoordinate (1 + I * u) := by
    have q : conj (4:ℂ) = 4 := by exact_mod_cast Complex.conj_ofReal 4
    rw [stripCoordinate, stripCoordinate, ← tan_conj, map_div₀, map_mul, map_add,
      map_mul, map_one, conj_I, conj_ofReal, conj_ofReal, q, ofReal_neg, neg_mul_neg]
  have ht := (continuous_conj.tendsto I).comp (strip_right_atTop.comp tendsto_neg_atBot_atTop)
  simpa only [Function.comp_def, eq, conj_I] using ht

end LieMemory

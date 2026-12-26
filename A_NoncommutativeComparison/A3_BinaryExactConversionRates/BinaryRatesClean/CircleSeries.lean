import ShearData

noncomputable section
namespace SphereCalculus
open SphereMoments CircleLimits Filter Topology Matrix
set_option maxHeartbeats 1200000

theorem series_square {u q : ℂ} {K ε : ℝ} (hu : ‖u‖ ≤ K)
    (small : ‖u - q‖ < min 1 (ε / (2*K+1))) :
    |‖q‖^2 - ‖u‖^2| < ε := by
  have k := (norm_nonneg u).trans hu
  have hk : 0 < 2*K+1 := by positivity
  obtain ⟨e1, e2⟩ := lt_min_iff.mp small
  have bound : ‖q‖ + ‖u‖ ≤ 2*K + 1 := by
    linarith [norm_le_norm_add_norm_sub u q]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg q) (norm_nonneg u))]
  have v : |‖q‖ - ‖u‖| ≤ ‖u - q‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le u q
  refine (mul_le_mul bound v (abs_nonneg _) hk.le).trans_lt ?_
  rw [mul_comm]
  exact (lt_div_iff₀ hk).mp e2

theorem circle_series (P : Polynomial ℂ) (h : P.eval 0 = 0) (ε : ℝ) (e : 0 < ε) :
    ∃ Q : Polynomial ℂ, Q.eval 0 = 1 ∧ ∀ w : Unit → ℂ, star w ⬝ᵥ w = 1 →
      |‖Q.eval (w ())‖ ^ 2 - Real.exp (2 * (P.eval (w ())).re)| < ε := by
  have cp : Continuous (fun w : Unit → ℂ => ‖P.eval (w ())‖) :=
    (P.continuous.comp (continuous_apply ())).norm
  obtain ⟨K, bound⟩ := unit_bound (F := fun w : Unit → ℂ => ‖P.eval (w ())‖)
    (fun _ _ => cp.continuousAt)
  let δ := min 1 (ε / (2*Real.exp K + 1))
  have hd : 0 < δ := by unfold δ; positivity
  have t : Tendsto (fun n : ℕ => K^n / (n.factorial : ℝ) * 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((NormedSpace.expSeries_div_hasSum_exp K).summable.tendsto_atTop_zero.mul_const (2 : ℝ))
  have large : ∀ᶠ n : ℕ in atTop, 2*K ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨n, hn, hK, hs⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (large.and (t.eventually (gt_mem_nhds hd)))).exists
  let Q : Polynomial ℂ := ∑ i ∈ Finset.range n, P^i * Polynomial.C ((i.factorial : ℂ)⁻¹)
  have evQ (x : ℂ) : Q.eval x = ∑ i ∈ Finset.range n, P.eval x ^ i / (i.factorial : ℂ) := by
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, div_eq_mul_inv]
  refine ⟨Q, ?_, ?_⟩
  · rw [evQ, h, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
    · simp
    · intro i _ hi
      rw [zero_pow hi, zero_div]
  intro w hw
  have a : ‖P.eval (w ())‖ ≤ K := by simpa using bound w hw
  have step : ‖P.eval (w ())‖ / (n.succ : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n.succ), Nat.cast_succ]
    linarith
  have he : ‖Complex.exp (P.eval (w ()))‖ ≤ Real.exp K := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans a)
  rw [two_mul, Real.exp_add, ← sq, ← Complex.norm_exp]
  apply series_square he
  rw [evQ]
  refine (Complex.exp_bound' step).trans_lt (lt_of_le_of_lt ?_ hs)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) a _) (Nat.cast_nonneg _))
    (by norm_num)

end SphereCalculus

#print axioms SphereCalculus.series_square
#print axioms SphereCalculus.circle_series

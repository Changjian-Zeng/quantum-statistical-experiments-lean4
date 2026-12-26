import LineFamilies

noncomputable section
namespace LieMemory
open MeasureTheory Metric

theorem dyadic_mass {s : BoundaryCircle} {h K e d : ℝ} {F P : BoundaryCircle → ℝ}
    (hh : 0 < h) (hk : 0 < K) (he : 0 < e)
    (hf : Integrable F circleLaw) (hf' : ∀ t, 0 ≤ F t)
    (hp : Integrable P circleLaw)
    (hb : ∀ t, P t ≤ K * h / (h + dist t s)^2 * F t)
    (hl : ∀ r : ℝ, 0 < r → r ≤ d →
      (∫ t in closedBall s r, F t ∂circleLaw) ≤ e * r)
    (n : ℕ) (hn : 2^n * h ≤ d) :
    (∫ t in closedBall s (2^n*h), P t ∂circleLaw) ≤ K * e * (5 - 4 / 2^n) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul] at hn
    rw [pow_zero, one_mul]
    calc
      _ ≤ ∫ t in closedBall s h, K * h / h^2 * F t ∂circleLaw := by
        apply integral_mono hp.integrableOn ((hf.const_mul _).integrableOn)
        intro t
        exact (hb t).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
          (by positivity) (by positivity) (pow_le_pow_left₀ hh.le
            (le_add_of_nonneg_right dist_nonneg) 2)) (hf' t))
      _ ≤ K * h / h^2 * (e * h) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hl h hh hn) (by positivity)
      _ = _ := by field_simp; ring
  | succ n ih =>
    let R := (2:ℝ)^n * h
    have hr : 0 < R := by unfold R; positivity
    have eq : 2^(n + 1) * h = 2 * R := by unfold R; rw [pow_succ]; ring
    rw [eq] at hn ⊢
    have hi := ih (show R ≤ d by linarith)
    let J := (closedBall s R).indicator P
    have hj : Integrable J circleLaw := hp.indicator measurableSet_closedBall
    have hs : closedBall s R ⊆ closedBall s (2 * R) :=
      closedBall_subset_closedBall (by linarith)
    calc
      _ ≤ ∫ t in closedBall s (2 * R), J t + K * h / R^2 * F t ∂circleLaw := by
        apply integral_mono hp.integrableOn (hj.add (hf.const_mul _)).integrableOn
        intro t
        change P t ≤ J t + K * h / R^2 * F t
        by_cases ht : t ∈ closedBall s R
        · rw [show J t = P t from Set.indicator_of_mem ht P]
          exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hf' t))
        · rw [show J t = 0 from Set.indicator_of_notMem ht P, zero_add]
          have hlr := lt_of_not_ge (mt mem_closedBall.mpr ht)
          exact (hb t).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
            (by positivity) (by positivity) (pow_le_pow_left₀ hr.le (by linarith) 2)) (hf' t))
      _ = (∫ t in closedBall s R, P t ∂circleLaw) +
          K * h / R^2 * ∫ t in closedBall s (2*R), F t ∂circleLaw := by
        rw [integral_add hj.integrableOn (hf.const_mul _).integrableOn, integral_const_mul]
        unfold J
        rw [integral_indicator measurableSet_closedBall, Measure.restrict_restrict_of_subset hs]
      _ ≤ K * e * (5 - 4 / 2^n) + K * h / R^2 * (e * (2*R)) :=
        add_le_add hi (mul_le_mul_of_nonneg_left (hl _ (by positivity) hn) (by positivity))
      _ = _ := by unfold R; rw [pow_succ]; field_simp; ring

theorem localized_mass {s : BoundaryCircle} {h K e d : ℝ} {F : BoundaryCircle → ℝ}
    (hh : 0 < h) (hk : 0 < K) (he : 0 < e) (hd : h ≤ d)
    (hf : Integrable F circleLaw) (hf' : ∀ t, 0 ≤ F t)
    (hl : ∀ r : ℝ, 0 < r → r ≤ d →
      (∫ t in closedBall s r, F t ∂circleLaw) ≤ e * r) :
    (∫ t, K * h / (h + dist t s)^2 * F t ∂circleLaw) ≤
      5 * K * e + K * h / (d/2)^2 * ∫ t, F t ∂circleLaw := by
  let g : C(BoundaryCircle, ℝ) :=
    ⟨fun t => K * h / (h + dist t s)^2, continuous_const.div (by fun_prop)
      (fun t => by positivity)⟩
  let P := fun t => K * h / (h + dist t s)^2 * F t
  have hp : Integrable P circleLaw :=
    hf.bdd_mul (f := fun t => g t) (c := ‖g‖) g.continuous.aestronglyMeasurable
      (ae_of_all _ g.norm_coe_le_norm)
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (x := d/h) (y := (2:ℝ))
    ((le_div_iff₀ hh).mpr (by simpa)) (by norm_num)
  have hn₁ := (le_div_iff₀ hh).mp hn
  have hn₂ := (div_lt_iff₀ hh).mp hn'
  rw [pow_succ] at hn₂
  have hd' := hh.trans_le hd
  let J := (closedBall s (2^n*h)).indicator P
  have hj : Integrable J circleLaw := hp.indicator measurableSet_closedBall
  calc
    _ ≤ ∫ t, J t + K * h / (d/2)^2 * F t ∂circleLaw := by
      apply integral_mono hp (hj.add (hf.const_mul _))
      intro t
      change P t ≤ J t + K * h / (d/2)^2 * F t
      by_cases ht : t ∈ closedBall s (2^n*h)
      · rw [show J t = P t from Set.indicator_of_mem ht P]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hf' t))
      · rw [show J t = 0 from Set.indicator_of_notMem ht P, zero_add]
        have hlr := lt_of_not_ge (mt mem_closedBall.mpr ht)
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
          (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)) (hf' t)
    _ ≤ _ := by
      rw [integral_add hj (hf.const_mul _), integral_const_mul]
      unfold J
      rw [integral_indicator measurableSet_closedBall]
      refine add_le_add ?_ le_rfl
      refine (dyadic_mass hh hk he hf hf' hp (fun t => le_rfl) hl n hn₁).trans ?_
      calc
        _ ≤ K * e * 5 := mul_le_mul_of_nonneg_left
          (sub_le_self _ (by positivity)) (by positivity)
        _ = _ := by ring

theorem localized_small {s : BoundaryCircle} {K : ℝ} {F : BoundaryCircle → ℝ}
    (hk : 0 < K) (hf : Integrable F circleLaw) (hf' : ∀ t, 0 ≤ F t)
    (hl : ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 < r → r ≤ d →
      (∫ t in closedBall s r, F t ∂circleLaw) ≤ e * r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ h : ℝ, 0 < h → h < r →
      (∫ t, K * h / (h + dist t s)^2 * F t ∂circleLaw) < ε := by
  obtain ⟨d, hd, hd'⟩ := hl (ε / (10*K)) (by positivity)
  have hi : 0 ≤ ∫ t, F t ∂circleLaw := integral_nonneg hf'
  let N := K / (d/2)^2 * ∫ t, F t ∂circleLaw
  have hn : 0 ≤ N := by unfold N; positivity
  refine ⟨min d (ε / (2*(N+1))), by positivity, fun h hh hhr => ?_⟩
  obtain ⟨hr, hr'⟩ := lt_min_iff.mp hhr
  refine lt_of_le_of_lt (localized_mass hh hk (by positivity) hr.le hf hf' hd') ?_
  have hs := (lt_div_iff₀ (by positivity : 0 < 2*(N+1))).mp hr'
  rw [show 5 * K * (ε / (10 * K)) = ε / 2 by field_simp; ring,
    show K * h / (d/2)^2 * (∫ t, F t ∂circleLaw) = h*N by unfold N; ring]
  linarith

end LieMemory

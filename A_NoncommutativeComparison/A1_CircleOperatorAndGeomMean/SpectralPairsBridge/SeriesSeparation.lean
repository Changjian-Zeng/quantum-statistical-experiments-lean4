import AtomicMoments
noncomputable section
namespace SpectralPairs
open Filter Topology

theorem flat_inverse {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    {q M : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ᶠ j : ℕ in atTop, |f (j : ℝ)⁻¹| ≤ M * q ^ j) : ∀ x, f x = 0 := by
  have lim : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  by_cases e : ∀ᶠ x in 𝓝 (0 : ℝ), f x = 0
  · have a : f = (fun _ => (0 : ℝ)) := hf.eq_of_eventuallyEq (fun _ _ => analyticAt_const) e
    exact fun x => congrFun a x
  obtain ⟨k,g,hg,hne,he⟩ :=
    (hf 0 (Set.mem_univ _)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr e
  have z : Tendsto (fun j : ℕ => |g (j : ℝ)⁻¹|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (g := fun j : ℕ => M * ((j : ℝ)^k * q^j))
    · filter_upwards [h, lim.eventually he, eventually_gt_atTop 0] with j hj ej pj
      have p : (0 : ℝ) < j := by exact_mod_cast pj
      simp only [sub_zero, smul_eq_mul] at ej
      rw [ej, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr p) _), inv_pow, inv_mul_le_iff₀ (pow_pos p _)] at hj
      exact hj.trans_eq (by ring)
    · simpa only [mul_zero] using (tendsto_pow_const_mul_const_pow_of_lt_one k hq hq').const_mul M
  exact False.elim (hne (abs_eq_zero.mp (tendsto_nhds_unique (hg.continuousAt.tendsto.comp lim).abs z)))

structure Expansion (D : ℕ → ℝ → ℝ) where
  start : ℕ
  q : ℕ → ℝ
  pos : ∀ k, 0 < q k
  dec : StrictAnti q
  coeff : ℕ → ℝ → ℝ
  analytic : ∀ k, AnalyticOnNhd ℝ (coeff k) Set.univ
  major : ℕ → ℝ
  finite : Summable major
  bound : ∀ k u, |u| ≤ 1 → |coeff k u| ≤ major k
  series : ∀ᶠ j in atTop, ∀ u : ℝ, |u| ≤ 1 →
    HasSum (fun k => coeff k u * q k ^ (j - start)) (D j u)

variable {D : ℕ → ℝ → ℝ}

theorem leading_term (E : Expansion D) (k j : ℕ) (u : ℝ) (hu : |u| ≤ 1)
    (vanish : ∀ i < k, E.coeff i u = 0)
    (hs : HasSum (fun i => E.coeff i u * E.q i ^ j) 0) :
    |E.coeff k u| ≤ (∑' i, E.major i) * (E.q (k+1) / E.q k)^j := by
  let f := fun i => E.coeff i u * E.q i ^ j
  let g := fun i => f i - if i = k then f k else 0
  have hg : HasSum g (-f k) := by
    simpa only [zero_sub] using hs.sub (hasSum_ite_eq k (f k))
  have le (i) : ‖g i‖ ≤ E.major i * E.q (k+1) ^ j := by
    have p := (abs_nonneg _).trans (E.bound i u hu)
    have a := mul_nonneg p (pow_nonneg (E.pos (k+1)).le j)
    rcases lt_trichotomy i k with t|t|t
    · simpa [g, f, t.ne, vanish i t] using a
    · subst i
      simpa [g] using a
    · simp only [g, ite_eq_right t.ne', sub_zero, f, Real.norm_eq_abs, abs_mul,
        abs_of_pos (pow_pos (E.pos i) j)]
      exact mul_le_mul (E.bound i u hu)
        (pow_le_pow_left₀ (E.pos i).le (E.dec.antitone t) _) (pow_nonneg (E.pos i).le _) p
  have est := (norm_tsum_le_tsum_norm hg.summable.norm).trans
    (hg.summable.norm.tsum_le_tsum le (E.finite.mul_right _))
  rw [hg.tsum_eq, norm_neg, Real.norm_eq_abs, tsum_mul_right] at est
  unfold f at est
  rw [abs_mul, abs_of_pos (pow_pos (E.pos k) j)] at est
  rwa [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos (E.pos k) j)]

theorem separate (E : Expansion D) (h : ∀ᶠ j : ℕ in atTop, D j (j : ℝ)⁻¹ = 0) :
    ∀ᶠ j in atTop, ∀ u : ℝ, |u| ≤ 1 → D j u = 0 := by
  have vanish (k : ℕ) : ∀ u, E.coeff k u = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      let r := E.q (k+1) / E.q k
      apply flat_inverse (E.analytic k) (M := (∑' i, E.major i) / r ^ E.start)
        (div_nonneg (E.pos (k+1)).le (E.pos k).le)
        ((div_lt_one (E.pos k)).mpr (E.dec (Nat.lt_succ_self k)))
      filter_upwards [E.series, h, eventually_ge_atTop 1, eventually_ge_atTop E.start] with j hj zero pj sj
      have p : (1 : ℝ) ≤ j := by exact_mod_cast pj
      have hu : |(j : ℝ)⁻¹| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ p
      have a := leading_term E k (j-E.start) _ hu (fun i hi => ih i hi _) (zero ▸ hj _ hu)
      have rn : r ≠ 0 := (div_pos (E.pos (k+1)) (E.pos k)).ne'
      refine a.trans_eq ?_
      change _ * r^(j-E.start) = _ / r^E.start * r^j
      rw [pow_sub₀ _ rn sj, div_mul_eq_mul_div, mul_div_assoc, div_eq_mul_inv]
  filter_upwards [E.series] with j hj u hu
  simpa only [vanish, zero_mul, tsum_zero] using (hj u hu).tsum_eq.symm

end SpectralPairs

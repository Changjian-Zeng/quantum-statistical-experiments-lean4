import SpectralReturn.WindowLimit

noncomputable section
namespace SpectralReturn
open LatticeReturn AuxiliaryRadius Real Filter Topology Set
set_option maxHeartbeats 1200000

theorem strict_curve {u v q a z B : ℝ} (hq : 0 < q) (hu : 0 < u) (hv : u < v)
    (hz : |z| ≤ a) (h : B < exponent (q^2 * u) (q^2 * v) a) :
    curve v (-z/q) < exp (-B) * curve u (-z/q) := by
  have vp := hu.trans hv
  have he : exponent (q^2 * u) (q^2 * v) a ≤ exponent (q^2 * u) (q^2 * v) z := by
    have hsub : 0 ≤ 1/(q^2 * u) - 1/(q^2 * v) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hv.le (sq_nonneg _)))
    have hp : z^2 ≤ a^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
    unfold exponent
    linarith [mul_le_mul_of_nonneg_left hp hsub]
  have g : exponent (q^2 * u) (q^2 * v) z =
      (-log u / 2 - (-z/q)^2 / (2*u)) - (-log v / 2 - (-z/q)^2 / (2*v)) := by
    rw [exponent, log_mul (by positivity) vp.ne', log_mul (by positivity) hu.ne']
    field_simp
    ring
  rw [curve, curve, ← exp_add, exp_lt_exp]
  linarith

theorem window_positive {C D : Step} {q J a : ℝ} (hq : 0 < q) (d : ℕ) (_ha : 0 < a)
    (hu : C.variance 0 < D.variance 0)
    (h : (d:ℝ)*J < exponent (q^2 * C.variance 0) (q^2 * D.variance 0) a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x| ≤ a * √(n:ℝ) →
      c ≤ gap C D q J d n x := by
  by_contra bad
  push Not at bad
  have pick (k : ℕ) : ∃ n : ℕ, k < n ∧ ∃ x : ℝ, |x| ≤ a * √(n:ℝ) ∧
      gap C D q J d n x < 1 / ((k:ℝ)+1) := by
    have b := bad (1 / ((k:ℝ)+1)) (by positivity)
    exact ((eventually_gt_atTop k).and_frequently b).exists
  choose N hN x hx lo using pick
  have hn : Tendsto N atTop atTop := tendsto_atTop_mono (fun k => (hN k).le) tendsto_id
  have lim : Tendsto (fun k : ℕ => 1 / ((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have bound (k : ℕ) : x k/√(N k:ℝ) ∈ Icc (-a) a := by
    have hp := (Nat.zero_le k).trans_lt (hN k)
    apply abs_le.mp
    rw [abs_div, abs_of_nonneg (sqrt_nonneg _), div_le_iff₀ (by positivity)]
    exact hx k
  obtain ⟨z,hz,φ,hφ,hzφ⟩ := isCompact_Icc.tendsto_subseq bound
  have phase (k : ℕ) : gridPhase q (x (φ k)) ∈ Icc (-(q/2)) (q/2) :=
    abs_le.mp (grid_phase_bound hq _)
  obtain ⟨r,hr,σ,hσ,hrσ⟩ := isCompact_Icc.tendsto_subseq phase
  have top := hφ.tendsto_atTop.comp hσ.tendsto_atTop
  have pos := mul_pos (sub_pos.mpr (strict_curve hq (C.variance_pos 0) hu (abs_le.mpr hz) h))
    (div_pos (grid_weight_pos hq (abs_le.mpr hr)) (by positivity : 0 < √(2*π)))
  have gl := gap_limit (N:=N ∘ (φ ∘ σ)) (x:=x ∘ (φ ∘ σ)) C D hq J d (hn.comp top)
    (hzφ.comp hσ.tendsto_atTop) hrσ
  exact pos.not_ge (le_of_tendsto_of_tendsto' gl (lim.comp top) fun n => (lo _).le)

theorem window {C D : Step} {q J a : ℝ} (hq : 0 < q) (d : ℕ) (ha : 0 < a)
    (hu : C.variance 0 < D.variance 0)
    (h : (d:ℝ)*J < exponent (q^2 * C.variance 0) (q^2 * D.variance 0) a) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      -M ≤ gap C D q J d n x ∧ (|x| ≤ a * √(n:ℝ) → c ≤ gap C D q J d n x) := by
  obtain ⟨c,hc,p⟩ := window_positive hq d ha hu h
  obtain ⟨M,hM,b⟩ := gap_lower C D hq J d
  refine ⟨c,M,hc,hM,?_⟩
  filter_upwards [p,b] with n hp hb
  exact fun x => ⟨hb x,hp x⟩

end SpectralReturn

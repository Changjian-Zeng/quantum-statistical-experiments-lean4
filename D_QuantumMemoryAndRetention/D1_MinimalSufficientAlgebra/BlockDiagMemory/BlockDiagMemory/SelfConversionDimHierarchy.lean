import BlockDiagMemory.BlockDiagCoveringRate

/-!
# Self-Conversion Quantum Dimension and Message-Complexity Hierarchy

This module establishes the three-tier (`s = 0, 1, 2`) quantum dimension `D(1 - ε)` and
classical message-count `K_d(1 - ε)` scaling laws for asymptotic self-conversion of a
disjoint-support non-orthogonal binary quantum experiment `X`:

1. **V-Shaped Convex Penalty `ℓ_1`-Lower Bound and Gradient-Image Covering Forcing**:
   * For all `w = (u, v) ∈ (0, 1)^2` and `p, z ∈ ℝ^2`,
     `∑_{ℓ=1}^2 [(p_ℓ - z_ℓ)_+ - w_ℓ (p_ℓ - z_ℓ)] ≥ min(u, v, 1 - u, 1 - v) ‖p - z‖_1`.
   * Whenever `U_X(∇g(w)) = g(w) - w · ∇g(w)` and `g(w) ≤ M_g` on `W_0 ⊆ [δ, 1 - δ]^2` (`δ > 0`),
     every valid edge set at rate `r = 1 - ε` (`ε ∈ (0, 1)`) must cover `∇g(W_0)` within
     `ℓ_1`-radius `(M_g / δ) ε`.
   * Dual `ℓ_1`-net strict-margin sufficiency: any non-negative `ℓ_1`-net of radius `ε γ / 4`
     (`γ = g_X(0, 0) > 0`) for a generating set of `U_X` achieves uniform strict positive margin
     `ε γ / 2 > 0` at rate `r = 1 - ε`.
2. **Tier `s = 2` (2D Box in Gradient Image) Lower and Upper Bounds**:
   * `|E| ≥ c_2 ε^{-2}`, `K_d(1 - ε) ≥ 4 c_2 / (d^2 ε^2)`, and `D(1 - ε) ≥ 2 √c_2 ε^{-1}`;
   * 2D axis-step `ε γ / 8` grid packing into `⌊d / 2⌋ × ⌊d / 2⌋` blocks achieving
     `K_d ≤ C_2 max(1, (d ε)^{-2})` and single-block `D ≤ C_2' ε^{-1}` with strict margin `ε γ / 2`.
3. **Tier `s = 1` (1D Interval Projection / Monotone Arcs) Lower and Upper Bounds**:
   * `K_d · d ≥ c_1 ε^{-1}`, `K_d(1 - ε) ≥ c_1 / (d ε)`, and `D(1 - ε) ≥ c_1 ε^{-1}`;
   * Bounded-variation monotone-arc `ℓ_1`-net construction and `⌊d / 2⌋`-edges-per-block packing
     achieving `K_d ≤ C_1 max(1, (d ε)^{-1})` and `D ≤ C_1' ε^{-1}` with strict margin `ε γ / 2`.
4. **Tier `s = 0` (`O(1)` Constant Complexity) and Explicit Matrix Realizations (`s = 0, 1, 2`)**:
   * Singleton gradient generator covered by `K = 1, D = 2` (`O(1)`) for all `ε ∈ (0, 1)`;
   * Three genuine disjoint-support non-orthogonal `BinaryExperiment` realizations on `Matrix`:
     `tier0PureExperiment` (`Fin 2`, `s = 0`), `tier1PureMixedExperiment` (`Fin 3`, `s = 1`),
     and `tier2SwappedProductExperiment` (`Fin 3 × Fin 3`, `s = 2`), with machine-checked
     closed-form spectral functions and verified gradient-image geometry.
-/

noncomputable section

namespace BlockDiagMemory

open Matrix BigOperators ComplexConjugate
open scoped MatrixOrder ComplexOrder Kronecker

/-! ## 1. `ℓ_1` Distance, Uniform Block-Covering Configurations, and V-Shaped Forcing -/

private lemma finset_inf'_le_of_mem {α β : Type*} [SemilatticeInf α]
    (s : Finset β) (hs : s.Nonempty) (f : β → α) {x : β} (hx : x ∈ s) :
    s.inf' hs f ≤ f x := by
  have hp : hs = ⟨x, hx⟩ := Subsingleton.elim _ _
  rw [hp]
  exact Finset.inf'_le f hx

/-- Planar `ℓ_1` distance `‖p - z‖_1 = |p_1 - z_1| + |p_2 - z_2|`. -/
def l1Dist2 (p z : ℝ × ℝ) : ℝ :=
  |p.1 - z.1| + |p.2 - z.2|

lemma l1Dist2_nonneg (p z : ℝ × ℝ) : 0 ≤ l1Dist2 p z :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma l1Dist2_self (p : ℝ × ℝ) : l1Dist2 p p = 0 := by
  simp [l1Dist2]

lemma l1Dist2_comm (p z : ℝ × ℝ) : l1Dist2 p z = l1Dist2 z p := by
  simp only [l1Dist2, abs_sub_comm]

lemma l1Dist2_triangle (p q z : ℝ × ℝ) : l1Dist2 p z ≤ l1Dist2 p q + l1Dist2 q z := by
  unfold l1Dist2
  have h1 : |p.1 - z.1| ≤ |p.1 - q.1| + |q.1 - z.1| := abs_sub_le p.1 q.1 z.1
  have h2 : |p.2 - z.2| ≤ |p.2 - q.2| + |q.2 - z.2| := abs_sub_le p.2 q.2 z.2
  linarith

/-- Distance of `w = (u, v)` to the boundary of `[0, 1]^2`: `min(u, v, 1 - u, 1 - v)`. -/
def interiorMargin (w : ℝ × ℝ) : ℝ :=
  min (min w.1 w.2) (min (1 - w.1) (1 - w.2))

lemma interiorMargin_ge_of_mem_box {w : ℝ × ℝ} {δ : ℝ}
    (hw1 : w.1 ∈ Set.Icc δ (1 - δ)) (hw2 : w.2 ∈ Set.Icc δ (1 - δ)) :
    δ ≤ interiorMargin w := by
  unfold interiorMargin
  refine le_min (le_min hw1.1 hw2.1) (le_min ?_ ?_) <;> linarith [hw1.2, hw2.2]

/-- A bipartite covering configuration over `K` blocks each of quantum dimension `d`:
on every block `ℓ ∈ Fin K`, `|I ℓ| + |J ℓ| ≤ d`, and costs `a ℓ i, b ℓ j` are non-negative. -/
structure UniformBlockCoveringConfig (K d : ℕ) where
  I : Fin K → Finset (Fin d)
  J : Fin K → Finset (Fin d)
  card_add_le : ∀ ℓ : Fin K, (I ℓ).card + (J ℓ).card ≤ d
  a : Fin K → Fin d → ℝ
  b : Fin K → Fin d → ℝ
  a_nonneg : ∀ ℓ i, 0 ≤ a ℓ i
  b_nonneg : ∀ ℓ j, 0 ≤ b ℓ j

namespace UniformBlockCoveringConfig

/-- Active cross-side same-block edge set `E = Σ_{ℓ ∈ Fin K} (I ℓ × J ℓ)`. -/
def edges {K d : ℕ} (cfg : UniformBlockCoveringConfig K d) :
    Finset (Σ _ℓ : Fin K, Fin d × Fin d) :=
  Finset.univ.sigma (fun ℓ => cfg.I ℓ ×ˢ cfg.J ℓ)

/-- Cost pair `(a_{ℓ, i}, b_{ℓ, j}) ∈ ℝ_{\ge 0}^2` of an active edge `e = ⟨ℓ, (i, j)⟩`. -/
def edgePoint {K d : ℕ} (cfg : UniformBlockCoveringConfig K d)
    (e : Σ _ℓ : Fin K, Fin d × Fin d) : ℝ × ℝ :=
  (cfg.a e.1 e.2.1, cfg.b e.1 e.2.2)

lemma edgePoint_nonneg {K d : ℕ} (cfg : UniformBlockCoveringConfig K d)
    (e : Σ _ℓ : Fin K, Fin d × Fin d) :
    0 ≤ (cfg.edgePoint e).1 ∧ 0 ≤ (cfg.edgePoint e).2 :=
  ⟨cfg.a_nonneg e.1 e.2.1, cfg.b_nonneg e.1 e.2.2⟩

lemma card_edges_le {K d : ℕ} (cfg : UniformBlockCoveringConfig K d) :
    cfg.edges.card ≤ K * (d ^ 2 / 4) := by
  unfold edges
  rw [Finset.card_sigma]
  calc ∑ ℓ : Fin K, (cfg.I ℓ ×ˢ cfg.J ℓ).card
      = ∑ ℓ : Fin K, (cfg.I ℓ).card * (cfg.J ℓ).card := by
        refine Finset.sum_congr rfl fun ℓ _ => Finset.card_product _ _
    _ ≤ ∑ _ℓ : Fin K, d ^ 2 / 4 :=
        Finset.sum_le_sum fun ℓ _ => nat_mul_le_sq_div_four (cfg.card_add_le ℓ)
    _ = K * (d ^ 2 / 4) := by simp [Finset.sum_const]

/-- Valid self-covering at rate `r` for envelope `uX`. -/
def ValidSelfCover {K d : ℕ} (cfg : UniformBlockCoveringConfig K d)
    (uX : ℝ → ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ hE : cfg.edges.Nonempty,
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      uX x y ≥ cfg.edges.inf' hE
        (fun e => edgePenaltyKernel uX (cfg.edgePoint e).1 (cfg.edgePoint e).2 r x y)

/-- Uniform strict-margin self-covering at rate `r` with margin `μ > 0`. -/
def StrictSelfCover {K d : ℕ} (cfg : UniformBlockCoveringConfig K d)
    (uX : ℝ → ℝ → ℝ) (r μ : ℝ) : Prop :=
  0 < μ ∧
  ∃ hE : cfg.edges.Nonempty,
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      uX x y ≥ cfg.edges.inf' hE
        (fun e => edgePenaltyKernel uX (cfg.edgePoint e).1 (cfg.edgePoint e).2 r x y) + μ

lemma StrictSelfCover.validSelfCover {K d : ℕ} {cfg : UniformBlockCoveringConfig K d}
    {uX : ℝ → ℝ → ℝ} {r μ : ℝ} (h : cfg.StrictSelfCover uX r μ) :
    cfg.ValidSelfCover uX r := by
  rcases h with ⟨hμ, hE, hcov⟩
  refine ⟨hE, fun x y hx hy => ?_⟩
  have := hcov x y hx hy
  linarith

end UniformBlockCoveringConfig

/-- One-dimensional V-shaped convex penalty inequality:
`(t)_+ - u t ≥ min(u, 1 - u) |t|` for all `u ∈ [0, 1]` and `t ∈ ℝ`. -/
lemma v_shaped_scalar_lower_bound {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    posPart t - u * t ≥ min u (1 - u) * |t| := by
  by_cases ht : 0 ≤ t
  · rw [posPart_eq_self_of_nonneg ht, abs_of_nonneg ht]
    have hle : min u (1 - u) ≤ 1 - u := min_le_right u (1 - u)
    nlinarith
  · have ht_neg : t < 0 := not_le.mp ht
    rw [posPart_eq_zero_of_nonpos (le_of_lt ht_neg), abs_of_neg ht_neg]
    have hle : min u (1 - u) ≤ u := min_le_left u (1 - u)
    nlinarith [_hu.1, _hu.2]

/-- **Two-Dimensional V-Shaped Convex Penalty `ℓ_1`-Lower Bound**:
For all `w = (u, v) ∈ (0, 1)^2` and all `p, z ∈ ℝ^2`,
`∑_{ℓ=1}^2 [(p_ℓ - z_ℓ)_+ - w_ℓ (p_ℓ - z_ℓ)] ≥ min(u, v, 1 - u, 1 - v) ‖p - z‖_1`. -/
theorem v_shaped_l1_lower_bound {w : ℝ × ℝ}
    (hu : w.1 ∈ Set.Ioo (0 : ℝ) 1) (hv : w.2 ∈ Set.Ioo (0 : ℝ) 1) (p z : ℝ × ℝ) :
    (posPart (p.1 - z.1) - w.1 * (p.1 - z.1)) +
      (posPart (p.2 - z.2) - w.2 * (p.2 - z.2)) ≥
      interiorMargin w * l1Dist2 p z := by
  have h1 := v_shaped_scalar_lower_bound ⟨le_of_lt hu.1, le_of_lt hu.2⟩ (p.1 - z.1)
  have h2 := v_shaped_scalar_lower_bound ⟨le_of_lt hv.1, le_of_lt hv.2⟩ (p.2 - z.2)
  have hm1 : interiorMargin w ≤ min w.1 (1 - w.1) := by
    unfold interiorMargin
    exact le_min (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_left _ _))
  have hm2 : interiorMargin w ≤ min w.2 (1 - w.2) := by
    unfold interiorMargin
    exact le_min (le_trans (min_le_left _ _) (min_le_right _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))
  have hp1 := mul_le_mul_of_nonneg_right hm1 (abs_nonneg (p.1 - z.1))
  have hp2 := mul_le_mul_of_nonneg_right hm2 (abs_nonneg (p.2 - z.2))
  unfold l1Dist2
  linarith

/-- **Gradient-Image `ℓ_1`-Covering Forcing Theorem**:
Suppose `g : ℝ × ℝ → ℝ` is bounded above on `[0, 1]^2`, `uX = jointExponentEnvelope g`,
and on a subset `W₀ ⊆ [δ, 1 - δ]^2` (`δ > 0`) a gradient map `grad : ℝ × ℝ → ℝ × ℝ` satisfies
`0 ≤ (grad w).1`, `0 ≤ (grad w).2`, `uX (grad w).1 (grad w).2 = g w - w.1 * (grad w).1 - w.2 * (grad w).2`,
and `g w ≤ M_g`. Then any finite nonempty edge family `{p e}_{e ∈ E}` valid for self-covering
at rate `r = 1 - ε` (`ε ∈ (0, 1)`) must cover `grad(W₀)` within `ℓ_1`-radius `(M_g / δ) ε`. -/
theorem gradient_image_l1_covering_forced {ι : Type*}
    {g : ℝ × ℝ → ℝ}
    (hg_bdd : ∃ M : ℝ, ∀ w : ℝ × ℝ, w.1 ∈ Set.Icc 0 1 → w.2 ∈ Set.Icc 0 1 → g w ≤ M)
    {W₀ : Set (ℝ × ℝ)} {grad : ℝ × ℝ → ℝ × ℝ} {δ M_g : ℝ}
    (hδ : 0 < δ)
    (hW₀_sub : ∀ w ∈ W₀, w.1 ∈ Set.Icc δ (1 - δ) ∧ w.2 ∈ Set.Icc δ (1 - δ))
    (hgrad_nn : ∀ w ∈ W₀, 0 ≤ (grad w).1 ∧ 0 ≤ (grad w).2)
    (hgrad_env : ∀ w ∈ W₀,
      jointExponentEnvelope g (grad w).1 (grad w).2 =
        g w - w.1 * (grad w).1 - w.2 * (grad w).2)
    (hg_le : ∀ w ∈ W₀, g w ≤ M_g)
    (E : Finset ι) (hE : E.Nonempty) (p : ι → ℝ × ℝ)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hcov : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      jointExponentEnvelope g x y ≥
        E.inf' hE (fun e =>
          edgePenaltyKernel (jointExponentEnvelope g) (p e).1 (p e).2 (1 - ε) x y)) :
    ∀ w ∈ W₀, ∃ e ∈ E, l1Dist2 (p e) (grad w) ≤ (M_g / δ) * ε := by
  intro w hw
  have hw_box := hW₀_sub w hw
  have hδ_le_half : δ ≤ 1 / 2 := by linarith [hw_box.1.1, hw_box.1.2]
  have hw1_Ioo : w.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hδ hw_box.1.1, by linarith [hw_box.1.2]⟩
  have hw2_Ioo : w.2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hδ hw_box.2.1, by linarith [hw_box.2.2]⟩
  have hw1_Icc : w.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hw1_Ioo.1, le_of_lt hw1_Ioo.2⟩
  have hw2_Icc : w.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hw2_Ioo.1, le_of_lt hw2_Ioo.2⟩
  let z := grad w
  have hz_nn := hgrad_nn w hw
  have hr_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  obtain ⟨e₀, he₀, he₀_eq⟩ := Finset.exists_mem_eq_inf' hE
    (fun e => edgePenaltyKernel (jointExponentEnvelope g) (p e).1 (p e).2 (1 - ε) z.1 z.2)
  have h_at_z := hcov z.1 z.2 hz_nn.1 hz_nn.2
  rw [he₀_eq, hgrad_env w hw] at h_at_z
  unfold edgePenaltyKernel at h_at_z
  have hdual := le_jointExponentEnvelope_of_mem hg_bdd hw1_Icc hw2_Icc
    ((p e₀).1 / (1 - ε)) ((p e₀).2 / (1 - ε))
  have hmul_dual := mul_le_mul_of_nonneg_left hdual (le_of_lt hr_pos)
  have hsimp_dual : (1 - ε) * (g w - w.1 * ((p e₀).1 / (1 - ε)) - w.2 * ((p e₀).2 / (1 - ε))) =
      (1 - ε) * g w - w.1 * (p e₀).1 - w.2 * (p e₀).2 := by
    field_simp [hr_pos.ne']
  rw [hsimp_dual] at hmul_dual
  have hv_ub : (posPart ((p e₀).1 - z.1) - w.1 * ((p e₀).1 - z.1)) +
      (posPart ((p e₀).2 - z.2) - w.2 * ((p e₀).2 - z.2)) ≤ ε * M_g := by
    have hgw := hg_le w hw
    have hε_gw : ε * g w ≤ ε * M_g := mul_le_mul_of_nonneg_left hgw (le_of_lt hε.1)
    linarith
  have hv_lb := v_shaped_l1_lower_bound hw1_Ioo hw2_Ioo (p e₀) z
  have hmargin : δ ≤ interiorMargin w := interiorMargin_ge_of_mem_box hw_box.1 hw_box.2
  have hδ_dist : δ * l1Dist2 (p e₀) z ≤ ε * M_g :=
    le_trans (mul_le_mul_of_nonneg_right hmargin (l1Dist2_nonneg (p e₀) z))
      (le_trans hv_lb hv_ub)
  refine ⟨e₀, he₀, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  dsimp only [z] at hδ_dist
  linarith

/-! ## 2. Universal Dual-Envelope Lipschitz/Scaling Bounds and `ℓ_1`-Net Sufficiency -/

/-- `1`-Lipschitz continuity of `jointExponentEnvelope g` with respect to `l1Dist2`. -/
lemma jointExponentEnvelope_lipschitz_l1 {g : ℝ × ℝ → ℝ}
    (hg_bdd : ∃ M : ℝ, ∀ w : ℝ × ℝ, w.1 ∈ Set.Icc 0 1 → w.2 ∈ Set.Icc 0 1 → g w ≤ M)
    (p z : ℝ × ℝ) :
    jointExponentEnvelope g p.1 p.2 ≤ jointExponentEnvelope g z.1 z.2 + l1Dist2 p z := by
  rw [jointExponentEnvelope_le_iff hg_bdd]
  intro w hw1 hw2
  have hmem := le_jointExponentEnvelope_of_mem hg_bdd hw1 hw2 z.1 z.2
  have h1 : w.1 * (z.1 - p.1) ≤ |p.1 - z.1| := by
    calc w.1 * (z.1 - p.1) ≤ w.1 * |z.1 - p.1| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hw1.1
      _ ≤ 1 * |z.1 - p.1| := mul_le_mul_of_nonneg_right hw1.2 (abs_nonneg _)
      _ = |p.1 - z.1| := by rw [one_mul, abs_sub_comm]
  have h2 : w.2 * (z.2 - p.2) ≤ |p.2 - z.2| := by
    calc w.2 * (z.2 - p.2) ≤ w.2 * |z.2 - p.2| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hw2.1
      _ ≤ 1 * |z.2 - p.2| := mul_le_mul_of_nonneg_right hw2.2 (abs_nonneg _)
      _ = |p.2 - z.2| := by rw [one_mul, abs_sub_comm]
  unfold l1Dist2
  linarith

/-- Universal rate-contraction envelope inequality for non-negative costs `p_1, p_2 ≥ 0`
and `ε ∈ (0, 1)` (`r = 1 - ε`):
`(1 - ε) * U(p_1 / (1 - ε), p_2 / (1 - ε)) ≤ U(p_1, p_2) - ε * g(0, 0)`. -/
lemma jointExponentEnvelope_rate_contraction_le {g : ℝ × ℝ → ℝ}
    (hg_bdd : ∃ M : ℝ, ∀ w : ℝ × ℝ, w.1 ∈ Set.Icc 0 1 → w.2 ∈ Set.Icc 0 1 → g w ≤ M)
    {p₁ p₂ ε : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - ε) * jointExponentEnvelope g (p₁ / (1 - ε)) (p₂ / (1 - ε)) ≤
      jointExponentEnvelope g p₁ p₂ - ε * g (0, 0) := by
  have hr_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  rw [mul_comm (1 - ε), ← le_div_iff₀ hr_pos, jointExponentEnvelope_le_iff hg_bdd]
  intro w hw1 hw2
  rw [le_div_iff₀ hr_pos]
  have hmul_eq : (g w - w.1 * (p₁ / (1 - ε)) - w.2 * (p₂ / (1 - ε))) * (1 - ε) =
      (1 - ε) * g w - w.1 * p₁ - w.2 * p₂ := by
    field_simp [hr_pos.ne']
  rw [hmul_eq]
  by_cases hgw : g (0, 0) ≤ g w
  · have hmem := le_jointExponentEnvelope_of_mem hg_bdd hw1 hw2 p₁ p₂
    have hε_le : ε * g (0, 0) ≤ ε * g w := mul_le_mul_of_nonneg_left hgw (le_of_lt hε.1)
    linarith
  · have hgw_le : g w ≤ g (0, 0) := le_of_not_ge hgw
    have h1 : (1 - ε) * g w ≤ g (0, 0) - ε * g (0, 0) := by
      have := mul_le_mul_of_nonneg_left hgw_le (le_of_lt hr_pos)
      linarith
    have hwp1 : 0 ≤ w.1 * p₁ := mul_nonneg hw1.1 hp₁
    have hwp2 : 0 ≤ w.2 * p₂ := mul_nonneg hw2.1 hp₂
    have hg0_le := jointExponentEnvelope_ge_at_zero hg_bdd p₁ p₂
    linarith

/-- A set `Z_set ⊆ ℝ^2` generates the envelope `uX` on a target rectangle `[0, B₀] × [0, B₁]`
if every `(x, y) ∈ [0, B₀] × [0, B₁]` satisfies `uX x y ≥ uX z_1 z_2 + (z_1 - x)_+ + (z_2 - y)_+`
for some `z ∈ Z_set`. -/
def GeneratesEnvelopeOnBox (uX : ℝ → ℝ → ℝ) (B₀ B₁ : ℝ) (Z_set : Set (ℝ × ℝ)) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) B₀, ∀ y ∈ Set.Icc (0 : ℝ) B₁,
    ∃ z ∈ Z_set, uX x y ≥ uX z.1 z.2 + posPart (z.1 - x) + posPart (z.2 - y)

/-- Every envelope `uX` is tautologically generated on `[0, B₀] × [0, B₁]` by the full box
`[0, B₀] × [0, B₁]` itself (taking `z = (x, y)`). -/
lemma generatesEnvelopeOnBox_full_box (uX : ℝ → ℝ → ℝ) (B₀ B₁ : ℝ) :
    GeneratesEnvelopeOnBox uX B₀ B₁ (Set.Icc (0 : ℝ) B₀ ×ˢ Set.Icc (0 : ℝ) B₁) := by
  intro x hx y hy
  refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
  simp [posPart_eq_zero_of_nonpos]

/-- **`ℓ_1`-Net Strict-Margin Self-Covering Sufficiency Lemma**:
For any disjoint-support non-orthogonal experiment `X` (`γ = g_X(0, 0) > 0`), if `Z_set`
generates `experimentEnvelope X` on `[0, H_{X_0}] × [0, H_{X_1}]` and a `UniformBlockCoveringConfig`
`cfg` covers `Z_set` within `ℓ_1`-radius `ε γ / 4` at rate `1 - ε` (`ε ∈ (0, 1)`), then `cfg`
achieves `StrictSelfCover (experimentEnvelope X) (1 - ε) (ε * γ / 2)` across all `x, y ≥ 0`. -/
theorem l1_net_strict_self_cover {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX_disj : X.DisjointSupport) (hX_non : X.NonOrthogonal)
    {Z_set : Set (ℝ × ℝ)}
    (hgen : GeneratesEnvelopeOnBox (experimentEnvelope X)
      (minPosNegLog X.state0 X.h0.1) (minPosNegLog X.state1 X.h1.1) Z_set)
    {K d : ℕ} (cfg : UniformBlockCoveringConfig K d)
    (hE : cfg.edges.Nonempty)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hnet : ∀ z ∈ Z_set, ∃ e ∈ cfg.edges,
      l1Dist2 (cfg.edgePoint e) z ≤ ε * experimentSpectralFn X (0, 0) / 4) :
    cfg.StrictSelfCover (experimentEnvelope X) (1 - ε)
      (ε * experimentSpectralFn X (0, 0) / 2) := by
  let γ := experimentSpectralFn X (0, 0)
  have hγ_pos : 0 < γ := experimentSpectralFn_zero_pos hX_disj hX_non
  have hmargin_pos : 0 < ε * γ / 2 := div_pos (mul_pos hε.1 hγ_pos) two_pos
  refine ⟨hmargin_pos, hE, ?_⟩
  -- First prove strict covering on `[0, H_{X_0}] × [0, H_{X_1}]`, then extend by clamping!
  let HX0 := minPosNegLog X.state0 X.h0.1
  let HX1 := minPosNegLog X.state1 X.h1.1
  have hHX0_nn : 0 ≤ HX0 := minPosNegLog_nonneg_of_state X.h0
  have hHX1_nn : 0 ≤ HX1 := minPosNegLog_nonneg_of_state X.h1
  have hbox : ∀ x ∈ Set.Icc (0 : ℝ) HX0, ∀ y ∈ Set.Icc (0 : ℝ) HX1,
      experimentEnvelope X x y ≥
        cfg.edges.inf' hE (fun e =>
          edgePenaltyKernel (experimentEnvelope X)
            (cfg.edgePoint e).1 (cfg.edgePoint e).2 (1 - ε) x y) +
        ε * γ / 2 := by
    intro x hx y hy
    obtain ⟨z, hz_mem, hz_gen⟩ := hgen x hx y hy
    obtain ⟨e₀, he₀_mem, he₀_dist⟩ := hnet z hz_mem
    obtain ⟨M_inf, hM_inf_eq⟩ : ∃ M_inf : ℝ,
        M_inf = cfg.edges.inf' hE (fun e =>
          edgePenaltyKernel (experimentEnvelope X)
            (cfg.edgePoint e).1 (cfg.edgePoint e).2 (1 - ε) x y) := ⟨_, rfl⟩
    rw [← hM_inf_eq]
    have hinf_le : M_inf ≤ edgePenaltyKernel (experimentEnvelope X)
        (cfg.edgePoint e₀).1 (cfg.edgePoint e₀).2 (1 - ε) x y := by
      rw [hM_inf_eq]
      exact finset_inf'_le_of_mem _ hE _ he₀_mem
    have hp_nn := cfg.edgePoint_nonneg e₀
    have hrate := jointExponentEnvelope_rate_contraction_le (experimentSpectralFn_bddAbove hX_non)
      hp_nn.1 hp_nn.2 hε
    change (1 - ε) * experimentEnvelope X
        ((cfg.edgePoint e₀).1 / (1 - ε)) ((cfg.edgePoint e₀).2 / (1 - ε)) ≤
      experimentEnvelope X (cfg.edgePoint e₀).1 (cfg.edgePoint e₀).2 - ε * γ at hrate
    have hlip := jointExponentEnvelope_lipschitz_l1 (experimentSpectralFn_bddAbove hX_non)
      (cfg.edgePoint e₀) z
    change experimentEnvelope X (cfg.edgePoint e₀).1 (cfg.edgePoint e₀).2 ≤
      experimentEnvelope X z.1 z.2 + l1Dist2 (cfg.edgePoint e₀) z at hlip
    have hpos1 := posPart_sub_le_add_abs (cfg.edgePoint e₀).1 z.1 x
    have hpos2 := posPart_sub_le_add_abs (cfg.edgePoint e₀).2 z.2 y
    unfold edgePenaltyKernel at hinf_le
    unfold l1Dist2 at hlip he₀_dist
    linarith
  intro x y hx hy
  have hx' : min x HX0 ∈ Set.Icc (0 : ℝ) HX0 := ⟨le_min hx hHX0_nn, min_le_right x HX0⟩
  have hy' : min y HX1 ∈ Set.Icc (0 : ℝ) HX1 := ⟨le_min hy hHX1_nn, min_le_right y HX1⟩
  have h_clamped := hbox (min x HX0) hx' (min y HX1) hy'
  rw [experimentEnvelope_min_trunc_eq hX_non x y] at h_clamped
  obtain ⟨e₁, he₁_mem, he₁_eq⟩ := Finset.exists_mem_eq_inf' hE
    (fun e => edgePenaltyKernel (experimentEnvelope X)
      (cfg.edgePoint e).1 (cfg.edgePoint e).2 (1 - ε) (min x HX0) (min y HX1))
  rw [he₁_eq] at h_clamped
  obtain ⟨M_xy, hM_xy⟩ : ∃ M_xy : ℝ,
      M_xy = cfg.edges.inf' hE (fun e =>
        edgePenaltyKernel (experimentEnvelope X)
          (cfg.edgePoint e).1 (cfg.edgePoint e).2 (1 - ε) x y) := ⟨_, rfl⟩
  rw [← hM_xy]
  have h1 : M_xy ≤ edgePenaltyKernel (experimentEnvelope X)
      (cfg.edgePoint e₁).1 (cfg.edgePoint e₁).2 (1 - ε) x y := by
    rw [hM_xy]
    exact finset_inf'_le_of_mem _ hE _ he₁_mem
  have h2 := edgePenaltyKernel_le_min_trunc (experimentEnvelope X)
    (cfg.edgePoint e₁).1 (cfg.edgePoint e₁).2 (1 - ε) x y HX0 HX1
  linarith

/-! ## 3. Tier `s = 2` (2D Box Gradient Image) Lower and Upper Scaling Laws -/

/-- **Tier `s = 2` Lower Bound Theorem**:
If `grad(W₀)` (`W₀ ⊆ [δ, 1 - δ]^2`, `δ > 0`, `g_X ≤ M_g`, `M_g > 0`) contains a 2D axis-aligned
square `[x₀, x₀ + η] × [y₀, y₀ + η]` of side `η > 0`, then there exists an explicit constant
`c₂ = min 1 ((η * δ / (6 * M_g))^2) > 0` depending only on `(η, δ, M_g)` such that for EVERY
`ε ∈ (0, 1)`, `K ≥ 1`, `d ≥ 1`, and ANY `cfg : UniformBlockCoveringConfig K d` achieving
`cfg.ValidSelfCover (experimentEnvelope X) (1 - ε)`:
1. `(cfg.edges.card : ℝ) ≥ c₂ / ε ^ 2`;
2. `(K : ℝ) ≥ 4 * c₂ / ((d : ℝ) ^ 2 * ε ^ 2)`;
3. When `K = 1` (zero classical message overhead), `(d : ℝ) ≥ 2 * Real.sqrt c₂ / ε`. -/
theorem s2_box_covering_lower_bound {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX_non : X.NonOrthogonal)
    {W₀ : Set (ℝ × ℝ)} {grad : ℝ × ℝ → ℝ × ℝ} {δ M_g x₀ y₀ η : ℝ}
    (hδ : 0 < δ) (hMg : 0 < M_g) (hη : 0 < η)
    (hW₀_sub : ∀ w ∈ W₀, w.1 ∈ Set.Icc δ (1 - δ) ∧ w.2 ∈ Set.Icc δ (1 - δ))
    (hgrad_nn : ∀ w ∈ W₀, 0 ≤ (grad w).1 ∧ 0 ≤ (grad w).2)
    (hgrad_env : ∀ w ∈ W₀,
      experimentEnvelope X (grad w).1 (grad w).2 =
        experimentSpectralFn X w - w.1 * (grad w).1 - w.2 * (grad w).2)
    (hg_le : ∀ w ∈ W₀, experimentSpectralFn X w ≤ M_g)
    (hbox_sub : Set.Icc x₀ (x₀ + η) ×ˢ Set.Icc y₀ (y₀ + η) ⊆ grad '' W₀) :
    let c₂ := min (1 : ℝ) ((η * δ / (6 * M_g)) ^ 2)
    0 < c₂ ∧
    ∀ {K d : ℕ} (_hd : 1 ≤ d) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
      (cfg : UniformBlockCoveringConfig K d),
      cfg.ValidSelfCover (experimentEnvelope X) (1 - ε) →
      (cfg.edges.card : ℝ) ≥ c₂ / ε ^ 2 ∧
      (K : ℝ) ≥ 4 * c₂ / ((d : ℝ) ^ 2 * ε ^ 2) ∧
      (K = 1 → (d : ℝ) ≥ 2 * Real.sqrt c₂ / ε) := by
  intro c₂
  have hc₀_pos : 0 < η * δ / (6 * M_g) :=
    div_pos (mul_pos hη hδ) (mul_pos (by norm_num : (0 : ℝ) < 6) hMg)
  have hc₂_pos : 0 < c₂ := lt_min zero_lt_one (sq_pos_of_pos hc₀_pos)
  refine ⟨hc₂_pos, ?_⟩
  intro K d hd ε hε cfg ⟨hE, hcov⟩
  have hforced := gradient_image_l1_covering_forced (experimentSpectralFn_bddAbove hX_non)
    hδ hW₀_sub hgrad_nn hgrad_env hg_le cfg.edges hE cfg.edgePoint hε hcov
  let R_rad := (M_g / δ) * ε
  have hR_pos : 0 < R_rad := mul_pos (div_pos hMg hδ) hε.1
  have hedges_ge : (cfg.edges.card : ℝ) ≥ c₂ / ε ^ 2 := by
    by_cases hsmall : η ≤ 3 * R_rad
    · have h1 : 1 ≤ (cfg.edges.card : ℝ) := by
        exact_mod_cast Finset.Nonempty.card_pos hE
      have hε_lb : η * δ / (6 * M_g) ≤ ε := by
        have h3 : η * δ ≤ 3 * M_g * ε := by
          have := mul_le_mul_of_nonneg_right hsmall (le_of_lt hδ)
          have hcancel : 3 * ((M_g / δ) * ε) * δ = 3 * M_g * ε := by
            field_simp [hδ.ne']
          dsimp only [R_rad] at this
          linarith
        rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 6) hMg)]
        nlinarith [hMg, hε.1]
      have hdiv_le1 : c₂ / ε ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hε.1)]
        exact le_trans (min_le_right _ _) (pow_le_pow_left₀ (le_of_lt hc₀_pos) hε_lb 2)
      exact le_trans hdiv_le1 h1
    · have hbig : 3 * R_rad < η := not_le.mp hsmall
      let N : ℕ := Nat.floor (η / (3 * R_rad)) + 1
      let gridPt : Fin N × Fin N → ℝ × ℝ := fun ij =>
        (x₀ + (ij.1.1 : ℝ) * (3 * R_rad), y₀ + (ij.2.1 : ℝ) * (3 * R_rad))
      have hgrid_in : ∀ ij : Fin N × Fin N, gridPt ij ∈ grad '' W₀ := by
        intro ⟨i, j⟩
        apply hbox_sub
        have hi_le : (i.1 : ℝ) * (3 * R_rad) ≤ η := by
          have hi_nat : i.1 ≤ Nat.floor (η / (3 * R_rad)) := Nat.lt_succ_iff.mp i.2
          have hi_cast : (i.1 : ℝ) ≤ (Nat.floor (η / (3 * R_rad)) : ℝ) := by exact_mod_cast hi_nat
          calc (i.1 : ℝ) * (3 * R_rad)
              ≤ (Nat.floor (η / (3 * R_rad)) : ℝ) * (3 * R_rad) :=
                mul_le_mul_of_nonneg_right hi_cast (by linarith)
            _ ≤ (η / (3 * R_rad)) * (3 * R_rad) :=
                mul_le_mul_of_nonneg_right
                  (Nat.floor_le (div_nonneg (le_of_lt hη) (by linarith))) (by linarith)
            _ = η := div_mul_cancel₀ η (by linarith)
        have hj_le : (j.1 : ℝ) * (3 * R_rad) ≤ η := by
          have hj_nat : j.1 ≤ Nat.floor (η / (3 * R_rad)) := Nat.lt_succ_iff.mp j.2
          have hj_cast : (j.1 : ℝ) ≤ (Nat.floor (η / (3 * R_rad)) : ℝ) := by exact_mod_cast hj_nat
          calc (j.1 : ℝ) * (3 * R_rad)
              ≤ (Nat.floor (η / (3 * R_rad)) : ℝ) * (3 * R_rad) :=
                mul_le_mul_of_nonneg_right hj_cast (by linarith)
            _ ≤ (η / (3 * R_rad)) * (3 * R_rad) :=
                mul_le_mul_of_nonneg_right
                  (Nat.floor_le (div_nonneg (le_of_lt hη) (by linarith))) (by linarith)
            _ = η := div_mul_cancel₀ η (by linarith)
        have hi_nn : 0 ≤ (i.1 : ℝ) * (3 * R_rad) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        have hj_nn : 0 ≤ (j.1 : ℝ) * (3 * R_rad) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        exact ⟨⟨by dsimp [gridPt]; linarith, by dsimp [gridPt]; linarith⟩,
               ⟨by dsimp [gridPt]; linarith, by dsimp [gridPt]; linarith⟩⟩
      have hex_edge : ∀ ij : Fin N × Fin N, ∃ e : cfg.edges,
          l1Dist2 (cfg.edgePoint e.1) (gridPt ij) ≤ R_rad := by
        intro ij
        rcases hgrid_in ij with ⟨w, hw_mem, hw_eq⟩
        obtain ⟨e, he_mem, he_dist⟩ := hforced w hw_mem
        rw [hw_eq] at he_dist
        exact ⟨⟨e, he_mem⟩, he_dist⟩
      choose f hf using hex_edge
      have hf_inj : Function.Injective f := by
        intro ij₁ ij₂ hEq
        by_contra hne
        have htri : l1Dist2 (gridPt ij₁) (gridPt ij₂) ≤ 2 * R_rad := by
          have h1 := hf ij₁
          have h2 := hf ij₂
          rw [← hEq] at h2
          rw [l1Dist2_comm] at h1
          have ht := l1Dist2_triangle (gridPt ij₁) (cfg.edgePoint (f ij₁).1) (gridPt ij₂)
          linarith
        have hdist_eq : l1Dist2 (gridPt ij₁) (gridPt ij₂) =
            (|(ij₁.1.1 : ℝ) - (ij₂.1.1 : ℝ)| + |(ij₁.2.1 : ℝ) - (ij₂.2.1 : ℝ)|) * (3 * R_rad) := by
          unfold l1Dist2 gridPt
          dsimp only
          have hsub1 : (x₀ + (ij₁.1.1 : ℝ) * (3 * R_rad)) - (x₀ + (ij₂.1.1 : ℝ) * (3 * R_rad)) =
              ((ij₁.1.1 : ℝ) - (ij₂.1.1 : ℝ)) * (3 * R_rad) := by ring
          have hsub2 : (y₀ + (ij₁.2.1 : ℝ) * (3 * R_rad)) - (y₀ + (ij₂.2.1 : ℝ) * (3 * R_rad)) =
              ((ij₁.2.1 : ℝ) - (ij₂.2.1 : ℝ)) * (3 * R_rad) := by ring
          rw [hsub1, hsub2, abs_mul _ (3 * R_rad), abs_mul _ (3 * R_rad),
            abs_of_pos (by linarith : 0 < 3 * R_rad), add_mul]
        have hint_ge1 : (1 : ℝ) ≤ |(ij₁.1.1 : ℝ) - (ij₂.1.1 : ℝ)| +
            |(ij₁.2.1 : ℝ) - (ij₂.2.1 : ℝ)| := by
          by_cases hfst : ij₁.1 = ij₂.1
          · have hsnd : ij₁.2 ≠ ij₂.2 := fun hs => hne (Prod.ext hfst hs)
            have hsnd_val : ij₁.2.1 ≠ ij₂.2.1 := fun hv => hsnd (Fin.ext hv)
            have hge1_nat : 1 ≤ (ij₁.2.1 : ℤ) - (ij₂.2.1 : ℤ) ∨
                1 ≤ (ij₂.2.1 : ℤ) - (ij₁.2.1 : ℤ) := by omega
            have habs : (1 : ℝ) ≤ |(ij₁.2.1 : ℝ) - (ij₂.2.1 : ℝ)| := by
              rcases hge1_nat with h1 | h2
              · have h1' : (1 : ℝ) ≤ (ij₁.2.1 : ℝ) - (ij₂.2.1 : ℝ) := by exact_mod_cast h1
                exact le_trans h1' (le_abs_self _)
              · have h2' : (1 : ℝ) ≤ (ij₂.2.1 : ℝ) - (ij₁.2.1 : ℝ) := by exact_mod_cast h2
                rw [abs_sub_comm]; exact le_trans h2' (le_abs_self _)
            linarith [abs_nonneg ((ij₁.1.1 : ℝ) - (ij₂.1.1 : ℝ))]
          · have hfst_val : ij₁.1.1 ≠ ij₂.1.1 := fun hv => hfst (Fin.ext hv)
            have hge1_nat : 1 ≤ (ij₁.1.1 : ℤ) - (ij₂.1.1 : ℤ) ∨
                1 ≤ (ij₂.1.1 : ℤ) - (ij₁.1.1 : ℤ) := by omega
            have habs : (1 : ℝ) ≤ |(ij₁.1.1 : ℝ) - (ij₂.1.1 : ℝ)| := by
              rcases hge1_nat with h1 | h2
              · have h1' : (1 : ℝ) ≤ (ij₁.1.1 : ℝ) - (ij₂.1.1 : ℝ) := by exact_mod_cast h1
                exact le_trans h1' (le_abs_self _)
              · have h2' : (1 : ℝ) ≤ (ij₂.1.1 : ℝ) - (ij₁.1.1 : ℝ) := by exact_mod_cast h2
                rw [abs_sub_comm]; exact le_trans h2' (le_abs_self _)
            linarith [abs_nonneg ((ij₁.2.1 : ℝ) - (ij₂.2.1 : ℝ))]
        rw [hdist_eq] at htri
        have h3R : 3 * R_rad ≤
            (|(ij₁.1.1 : ℝ) - (ij₂.1.1 : ℝ)| + |(ij₁.2.1 : ℝ) - (ij₂.2.1 : ℝ)|) * (3 * R_rad) := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hint_ge1 (by linarith : 0 ≤ 3 * R_rad)
        linarith
      have hcard_le := Fintype.card_le_of_injective f hf_inj
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hcard_le
      have hN_gt : η / (3 * R_rad) ≤ (N : ℝ) := by
        dsimp only [N]
        push_cast
        exact le_of_lt (Nat.lt_floor_add_one _)
      have hN_lb : (η * δ / (6 * M_g)) / ε ≤ (N : ℝ) := by
        have hEq : η / (3 * R_rad) = (η * δ / (3 * M_g)) / ε := by
          dsimp only [R_rad]; field_simp [hδ.ne', hMg.ne', hε.1.ne']
        have hhalf : (η * δ / (6 * M_g)) / ε ≤ (η * δ / (3 * M_g)) / ε := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hε.1)
          have hnum : 0 ≤ η * δ := mul_nonneg (le_of_lt hη) (le_of_lt hδ)
          rw [div_le_div_iff₀ (mul_pos (by norm_num) hMg) (mul_pos (by norm_num) hMg)]
          nlinarith
        exact le_trans hhalf (hEq ▸ hN_gt)
      have hsq : c₂ / ε ^ 2 ≤ (N : ℝ) ^ 2 := by
        calc c₂ / ε ^ 2 ≤ ((η * δ / (6 * M_g)) ^ 2) / ε ^ 2 :=
              div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg ε)
          _ = ((η * δ / (6 * M_g)) / ε) ^ 2 := (div_pow _ _ 2).symm
          _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (div_nonneg (le_of_lt hc₀_pos) (le_of_lt hε.1)) hN_lb 2
      have hcard_cast : (N : ℝ) ^ 2 ≤ (cfg.edges.card : ℝ) := by
        have : N * N ≤ cfg.edges.card := hcard_le
        have hcast : ((N * N : ℕ) : ℝ) ≤ (cfg.edges.card : ℝ) := by exact_mod_cast this
        simpa only [Nat.cast_mul, sq] using hcast
      exact le_trans hsq hcard_cast
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hEd_ub : (cfg.edges.card : ℝ) ≤ (K : ℝ) * ((d : ℝ) ^ 2 / 4) := by
    have hnat := cfg.card_edges_le
    have hcast : (cfg.edges.card : ℝ) ≤ ((K : ℝ) * (((d ^ 2 / 4 : ℕ) : ℝ))) := by
      exact_mod_cast hnat
    have hdiv_le : ((d ^ 2 / 4 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      have : (d ^ 2 / 4) * 4 ≤ d ^ 2 := Nat.div_mul_le_self _ 4
      exact_mod_cast this
    exact le_trans hcast (mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg K))
  have hK_ge : (K : ℝ) ≥ 4 * c₂ / ((d : ℝ) ^ 2 * ε ^ 2) := by
    have hcomb := le_trans hedges_ge hEd_ub
    rw [ge_iff_le, div_le_iff₀ (mul_pos (sq_pos_of_pos hd_pos) (sq_pos_of_pos hε.1))]
    have hmul := mul_le_mul_of_nonneg_right hcomb (mul_nonneg (le_of_lt ( by norm_num : (0 : ℝ) < 4 )) (sq_nonneg ε))
    have hLHS : (c₂ / ε ^ 2) * (4 * ε ^ 2) = 4 * c₂ := by field_simp [hε.1.ne']
    have hRHS : ((K : ℝ) * ((d : ℝ) ^ 2 / 4)) * (4 * ε ^ 2) =
        (K : ℝ) * ((d : ℝ) ^ 2 * ε ^ 2) := by ring
    linarith
  refine ⟨hedges_ge, hK_ge, ?_⟩
  intro hK1
  subst hK1
  simp only [Nat.cast_one, one_mul] at hEd_ub
  have hd_sq : (2 * Real.sqrt c₂ / ε) ^ 2 ≤ (d : ℝ) ^ 2 := by
    have hcomb := le_trans hedges_ge hEd_ub
    rw [div_le_div_iff₀ (sq_pos_of_pos hε.1) (by norm_num : (0 : ℝ) < 4)] at hcomb
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hc₂_pos), div_le_iff₀ (sq_pos_of_pos hε.1)]
    linarith
  nlinarith [Real.sqrt_nonneg c₂, hε.1, hd_pos]

/-- Helper inequality `d ≤ 3 * (d / 2)` for all integers `d ≥ 2`. -/
private lemma le_three_mul_half {d : ℕ} (hd : 2 ≤ d) : d ≤ 3 * (d / 2) := by
  omega

/-- **Tier `s = 2` Upper Bound (2D Grid Block-Packing Theorem)**:
For any disjoint-support non-orthogonal experiment `X`, there exist explicit constants
`C₂ > 0` and `C₂' > 0` depending only on `X` such that:
1. For EVERY `d ≥ 2` and EVERY `ε ∈ (0, 1)`, there exists a valid `UniformBlockCoveringConfig K d`
   with `1 ≤ K`, `(K : ℝ) ≤ C₂ * max 1 (((d : ℝ) * ε)⁻¹ ^ 2)`, and uniform strict positive margin
   `StrictSelfCover (experimentEnvelope X) (1 - ε) (ε * g_X(0, 0) / 2)`;
2. For EVERY `ε ∈ (0, 1)`, there exists a single-block (`K = 1`) quantum dimension `D ≥ 2`
   with `(D : ℝ) ≤ C₂' / ε` and a valid `UniformBlockCoveringConfig 1 D` achieving
   `StrictSelfCover (experimentEnvelope X) (1 - ε) (ε * g_X(0, 0) / 2)`. -/
theorem s2_grid_packing_upper_bound {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX_disj : X.DisjointSupport) (hX_non : X.NonOrthogonal) :
    ∃ (C₂ C₂' : ℝ), 0 < C₂ ∧ 0 < C₂' ∧
      (∀ {d : ℕ} (_hd : 2 ≤ d) {ε : ℝ} (_hε : ε ∈ Set.Ioo (0 : ℝ) 1),
        ∃ (K : ℕ) (cfg : UniformBlockCoveringConfig K d),
          1 ≤ K ∧
          (K : ℝ) ≤ C₂ * max 1 (((d : ℝ) * ε)⁻¹ ^ 2) ∧
          cfg.StrictSelfCover (experimentEnvelope X) (1 - ε)
            (ε * experimentSpectralFn X (0, 0) / 2)) ∧
      (∀ {ε : ℝ} (_hε : ε ∈ Set.Ioo (0 : ℝ) 1),
        ∃ (D : ℕ) (cfg : UniformBlockCoveringConfig 1 D),
          2 ≤ D ∧
          (D : ℝ) ≤ C₂' / ε ∧
          cfg.StrictSelfCover (experimentEnvelope X) (1 - ε)
            (ε * experimentSpectralFn X (0, 0) / 2)) := by
  let γ := experimentSpectralFn X (0, 0)
  have hγ_pos : 0 < γ := experimentSpectralFn_zero_pos hX_disj hX_non
  let HX0 := minPosNegLog X.state0 X.h0.1
  let HX1 := minPosNegLog X.state1 X.h1.1
  have hHX0_nn : 0 ≤ HX0 := minPosNegLog_nonneg_of_state X.h0
  have hHX1_nn : 0 ≤ HX1 := minPosNegLog_nonneg_of_state X.h1
  let C₂ := (1 + 24 * HX0 / γ) * (1 + 24 * HX1 / γ)
  let C₂' := 2 + 8 * (HX0 + HX1) / γ
  have hC₂_pos : 0 < C₂ := mul_pos
    (by positivity)
    (by positivity)
  have hC₂'_pos : 0 < C₂' := by positivity
  refine ⟨C₂, C₂', hC₂_pos, hC₂'_pos, ?_, ?_⟩
  · -- Part 1: Multi-block `d`-dimensional grid packing:
    intro d hd ε hε
    let step := ε * γ / 8
    have hstep_pos : 0 < step := div_pos (mul_pos hε.1 hγ_pos) (by norm_num)
    let qx : ℕ := Nat.floor (HX0 / step)
    let qy : ℕ := Nat.floor (HX1 / step)
    let Nx : ℕ := qx + 1
    let Ny : ℕ := qy + 1
    let m : ℕ := d / 2
    have hm_pos : 1 ≤ m := by dsimp only [m]; omega
    have h2m_le : m + m ≤ d := by dsimp only [m]; omega
    let Kx : ℕ := qx / m + 1
    let Ky : ℕ := qy / m + 1
    let K : ℕ := Kx * Ky
    have hK_ge1 : 1 ≤ K := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    let eK : Fin K ≃ Fin Kx × Fin Ky := finProdFinEquiv.symm
    let cfg : UniformBlockCoveringConfig K d :=
      { I := fun ℓ => Finset.univ.filter
          (fun r : Fin d => r.1 < m ∧ (eK ℓ).1.1 * m + r.1 < Nx)
        J := fun ℓ => Finset.univ.filter
          (fun s : Fin d => s.1 < m ∧ (eK ℓ).2.1 * m + s.1 < Ny)
        card_add_le := by
          intro ℓ
          have hsub_m : (Finset.univ.filter (fun r : Fin d => r.1 < m)).card ≤ m := by
            let f : { r : Fin d // r.1 < m } → Fin m := fun r => ⟨r.1.1, r.2⟩
            have hf_inj : Function.Injective f := fun r₁ r₂ h =>
              Subtype.ext (Fin.ext (congr_arg (fun x : Fin m => x.1) h))
            have h1 := Fintype.card_le_of_injective f hf_inj
            rwa [Fintype.card_of_subtype (Finset.univ.filter (fun r : Fin d => r.1 < m))
              (fun _ => Finset.mem_filter_univ _), Fintype.card_fin] at h1
          have hI_le : (Finset.univ.filter
              (fun r : Fin d => r.1 < m ∧ (eK ℓ).1.1 * m + r.1 < Nx)).card ≤ m :=
            le_trans (Finset.card_le_card fun r hr =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.1⟩) hsub_m
          have hJ_le : (Finset.univ.filter
              (fun s : Fin d => s.1 < m ∧ (eK ℓ).2.1 * m + s.1 < Ny)).card ≤ m :=
            le_trans (Finset.card_le_card fun s hs =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ s, (Finset.mem_filter.mp hs).2.1⟩) hsub_m
          exact le_trans (add_le_add hI_le hJ_le) h2m_le
        a := fun ℓ r => (((eK ℓ).1.1 * m + r.1 : ℕ) : ℝ) * step
        b := fun ℓ s => (((eK ℓ).2.1 * m + s.1 : ℕ) : ℝ) * step
        a_nonneg := fun _ _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt hstep_pos)
        b_nonneg := fun _ _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt hstep_pos) }
    -- Show every `(ix, iy)` with `ix < Nx, iy < Ny` appears as an active edge of `cfg`:
    have hgrid_mem : ∀ (ix iy : ℕ), ix < Nx → iy < Ny →
        ∃ e ∈ cfg.edges,
          cfg.edgePoint e = ((ix : ℝ) * step, (iy : ℝ) * step) := by
      intro ix iy hix hiy
      have hm_gt0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm_pos
      have hbx : ix / m < Kx := by
        dsimp only [Kx, Nx] at hix ⊢
        have : ix ≤ qx := Nat.lt_succ_iff.mp hix
        exact Nat.lt_succ_of_le (Nat.div_le_div_right this)
      have hby : iy / m < Ky := by
        dsimp only [Ky, Ny] at hiy ⊢
        have : iy ≤ qy := Nat.lt_succ_iff.mp hiy
        exact Nat.lt_succ_of_le (Nat.div_le_div_right this)
      let ℓ : Fin K := eK.symm (⟨ix / m, hbx⟩, ⟨iy / m, hby⟩)
      have heK_ℓ : eK ℓ = (⟨ix / m, hbx⟩, ⟨iy / m, hby⟩) := eK.apply_symm_apply _
      have hrx_lt_m : ix % m < m := Nat.mod_lt ix hm_gt0
      have hry_lt_m : iy % m < m := Nat.mod_lt iy hm_gt0
      let rx : Fin d := ⟨ix % m, lt_of_lt_of_le hrx_lt_m (by omega)⟩
      let ry : Fin d := ⟨iy % m, lt_of_lt_of_le hry_lt_m (by omega)⟩
      have hdiv_x : (ix / m) * m + ix % m = ix := by
        rw [mul_comm]; exact Nat.div_add_mod ix m
      have hdiv_y : (iy / m) * m + iy % m = iy := by
        rw [mul_comm]; exact Nat.div_add_mod iy m
      have hrx_mem : rx ∈ cfg.I ℓ := by
        dsimp only [cfg]; rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hrx_lt_m, ?_⟩
        rw [heK_ℓ]; dsimp only [rx]; rwa [hdiv_x]
      have hry_mem : ry ∈ cfg.J ℓ := by
        dsimp only [cfg]; rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hry_lt_m, ?_⟩
        rw [heK_ℓ]; dsimp only [ry]; rwa [hdiv_y]
      refine ⟨⟨ℓ, (rx, ry)⟩, ?_, ?_⟩
      · unfold UniformBlockCoveringConfig.edges
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ ℓ, Finset.mem_product.mpr ⟨hrx_mem, hry_mem⟩⟩
      · unfold UniformBlockCoveringConfig.edgePoint
        dsimp only [cfg, rx, ry]
        rw [heK_ℓ]
        dsimp only
        rw [hdiv_x, hdiv_y]
    obtain ⟨e₀₀, he₀₀_mem, _⟩ := hgrid_mem 0 0 (Nat.succ_pos qx) (Nat.succ_pos qy)
    have hE : cfg.edges.Nonempty := ⟨e₀₀, he₀₀_mem⟩
    -- Bound `(K : ℝ) ≤ C₂ * max 1 (((d : ℝ) * ε)⁻¹ ^ 2)`:
    have hK_ub : (K : ℝ) ≤ C₂ * max 1 (((d : ℝ) * ε)⁻¹ ^ 2) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd_le_3m : (d : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast le_three_mul_half hd
      let t := max (1 : ℝ) (((d : ℝ) * ε)⁻¹)
      have ht_ge1 : 1 ≤ t := le_max_left _ _
      have ht_ge_inv : ((d : ℝ) * ε)⁻¹ ≤ t := le_max_right _ _
      have hKx_le : (Kx : ℝ) ≤ (1 + 24 * HX0 / γ) * t := by
        have h1 : (Kx : ℝ) ≤ 1 + (qx : ℝ) / (m : ℝ) := by
          dsimp only [Kx]; push_cast
          have hdiv : ((qx / m : ℕ) : ℝ) ≤ (qx : ℝ) / (m : ℝ) := by
            rw [le_div_iff₀ hm_rpos]
            exact_mod_cast Nat.div_mul_le_self qx m
          linarith
        have hqx_le : (qx : ℝ) ≤ HX0 / step :=
          Nat.floor_le (div_nonneg hHX0_nn (le_of_lt hstep_pos))
        have h2 : (qx : ℝ) / (m : ℝ) ≤ (24 * HX0 / γ) * ((d : ℝ) * ε)⁻¹ := by
          calc (qx : ℝ) / (m : ℝ) ≤ (HX0 / step) / (m : ℝ) :=
                div_le_div_of_nonneg_right hqx_le (le_of_lt hm_rpos)
            _ = (8 * HX0 / γ) / ((m : ℝ) * ε) := by
                dsimp only [step]; field_simp [hε.1.ne', hγ_pos.ne', hm_rpos.ne']
            _ ≤ (8 * HX0 / γ) / (((d : ℝ) / 3) * ε) := by
                apply div_le_div_of_nonneg_left (by positivity)
                  (mul_pos (div_pos hd_pos (by norm_num)) hε.1)
                exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hε.1)
            _ = (24 * HX0 / γ) * ((d : ℝ) * ε)⁻¹ := by
                rw [← div_eq_mul_inv]; field_simp [hd_pos.ne', hε.1.ne', hγ_pos.ne']; ring
        have h3 : (24 * HX0 / γ) * ((d : ℝ) * ε)⁻¹ ≤ (24 * HX0 / γ) * t :=
          mul_le_mul_of_nonneg_left ht_ge_inv (by positivity)
        have h4 : (1 : ℝ) ≤ 1 * t := by simpa using ht_ge1
        linarith
      have hKy_le : (Ky : ℝ) ≤ (1 + 24 * HX1 / γ) * t := by
        have h1 : (Ky : ℝ) ≤ 1 + (qy : ℝ) / (m : ℝ) := by
          dsimp only [Ky]; push_cast
          have hdiv : ((qy / m : ℕ) : ℝ) ≤ (qy : ℝ) / (m : ℝ) := by
            rw [le_div_iff₀ hm_rpos]
            exact_mod_cast Nat.div_mul_le_self qy m
          linarith
        have hqy_le : (qy : ℝ) ≤ HX1 / step :=
          Nat.floor_le (div_nonneg hHX1_nn (le_of_lt hstep_pos))
        have h2 : (qy : ℝ) / (m : ℝ) ≤ (24 * HX1 / γ) * ((d : ℝ) * ε)⁻¹ := by
          calc (qy : ℝ) / (m : ℝ) ≤ (HX1 / step) / (m : ℝ) :=
                div_le_div_of_nonneg_right hqy_le (le_of_lt hm_rpos)
            _ = (8 * HX1 / γ) / ((m : ℝ) * ε) := by
                dsimp only [step]; field_simp [hε.1.ne', hγ_pos.ne', hm_rpos.ne']
            _ ≤ (8 * HX1 / γ) / (((d : ℝ) / 3) * ε) := by
                apply div_le_div_of_nonneg_left (by positivity)
                  (mul_pos (div_pos hd_pos (by norm_num)) hε.1)
                exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hε.1)
            _ = (24 * HX1 / γ) * ((d : ℝ) * ε)⁻¹ := by
                rw [← div_eq_mul_inv]; field_simp [hd_pos.ne', hε.1.ne', hγ_pos.ne']; ring
        have h3 : (24 * HX1 / γ) * ((d : ℝ) * ε)⁻¹ ≤ (24 * HX1 / γ) * t :=
          mul_le_mul_of_nonneg_left ht_ge_inv (by positivity)
        have h4 : (1 : ℝ) ≤ 1 * t := by simpa using ht_ge1
        linarith
      have htsq : t ^ 2 = max 1 (((d : ℝ) * ε)⁻¹ ^ 2) := by
        dsimp only [t]
        rcases le_total (1 : ℝ) (((d : ℝ) * ε)⁻¹) with h | h
        · rw [max_eq_right h, max_eq_right (by nlinarith)]
        · have hnn : 0 ≤ ((d : ℝ) * ε)⁻¹ := inv_nonneg.mpr (mul_nonneg (le_of_lt hd_pos) (le_of_lt hε.1))
          rw [max_eq_left h, one_pow, max_eq_left (by nlinarith)]
      calc (K : ℝ) = (Kx : ℝ) * (Ky : ℝ) := by dsimp only [K]; push_cast; rfl
        _ ≤ ((1 + 24 * HX0 / γ) * t) * ((1 + 24 * HX1 / γ) * t) :=
            mul_le_mul hKx_le hKy_le (Nat.cast_nonneg Ky) (by positivity)
        _ = C₂ * t ^ 2 := by dsimp only [C₂]; ring
        _ = C₂ * max 1 (((d : ℝ) * ε)⁻¹ ^ 2) := by rw [htsq]
    -- Show `cfg` is an `ε * γ / 4`-net for `[0, HX0] × [0, HX1]`:
    have hnet : ∀ z ∈ Set.Icc (0 : ℝ) HX0 ×ˢ Set.Icc (0 : ℝ) HX1,
        ∃ e ∈ cfg.edges, l1Dist2 (cfg.edgePoint e) z ≤ ε * γ / 4 := by
      rintro ⟨zx, zy⟩ ⟨hzx, hzy⟩
      let ix := Nat.floor (zx / step)
      let iy := Nat.floor (zy / step)
      have hix_lt : ix < Nx :=
        Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hzx.2 (le_of_lt hstep_pos)))
      have hiy_lt : iy < Ny :=
        Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hzy.2 (le_of_lt hstep_pos)))
      obtain ⟨e, he_mem, he_pt⟩ := hgrid_mem ix iy hix_lt hiy_lt
      refine ⟨e, he_mem, ?_⟩
      rw [he_pt]
      unfold l1Dist2
      dsimp only
      have hx_lo : (ix : ℝ) * step ≤ zx := by
        have := Nat.floor_le (div_nonneg hzx.1 (le_of_lt hstep_pos))
        exact (le_div_iff₀ hstep_pos).mp this
      have hx_hi : zx ≤ ((ix : ℝ) + 1) * step := by
        have := le_of_lt (Nat.lt_floor_add_one (zx / step))
        exact (div_le_iff₀ hstep_pos).mp this
      have hy_lo : (iy : ℝ) * step ≤ zy := by
        have := Nat.floor_le (div_nonneg hzy.1 (le_of_lt hstep_pos))
        exact (le_div_iff₀ hstep_pos).mp this
      have hy_hi : zy ≤ ((iy : ℝ) + 1) * step := by
        have := le_of_lt (Nat.lt_floor_add_one (zy / step))
        exact (div_le_iff₀ hstep_pos).mp this
      have habs_x : |(ix : ℝ) * step - zx| ≤ step :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have habs_y : |(iy : ℝ) * step - zy| ≤ step :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      dsimp only [step] at habs_x habs_y
      linarith
    refine ⟨K, cfg, hK_ge1, hK_ub,
      l1_net_strict_self_cover hX_disj hX_non
        (generatesEnvelopeOnBox_full_box (experimentEnvelope X) HX0 HX1) cfg hE hε hnet⟩
  · -- Part 2: Single-block (`K = 1`) quantum dimension `D = Nx + Ny ≤ C₂' / ε`:
    intro ε hε
    let step := ε * γ / 8
    have hstep_pos : 0 < step := div_pos (mul_pos hε.1 hγ_pos) (by norm_num)
    let Nx : ℕ := Nat.floor (HX0 / step) + 1
    let Ny : ℕ := Nat.floor (HX1 / step) + 1
    let D : ℕ := Nx + Ny
    have hD_ge2 : 2 ≤ D := by dsimp only [D, Nx, Ny]; omega
    let cfg : UniformBlockCoveringConfig 1 D :=
      { I := fun _ => Finset.univ.filter (fun r : Fin D => r.1 < Nx)
        J := fun _ => Finset.univ.filter (fun s : Fin D => s.1 < Ny)
        card_add_le := by
          intro _
          have hsub : ∀ n₀ : ℕ, n₀ ≤ D →
              (Finset.univ.filter (fun r : Fin D => r.1 < n₀)).card ≤ n₀ := by
            intro n₀ _
            let f : { r : Fin D // r.1 < n₀ } → Fin n₀ := fun r => ⟨r.1.1, r.2⟩
            have hf_inj : Function.Injective f := fun r₁ r₂ h =>
              Subtype.ext (Fin.ext (congr_arg (fun x : Fin n₀ => x.1) h))
            have h1 := Fintype.card_le_of_injective f hf_inj
            rwa [Fintype.card_of_subtype (Finset.univ.filter (fun r : Fin D => r.1 < n₀))
              (fun _ => Finset.mem_filter_univ _), Fintype.card_fin] at h1
          exact add_le_add (hsub Nx (by dsimp [D]; omega)) (hsub Ny (by dsimp [D]; omega))
        a := fun _ r => (r.1 : ℝ) * step
        b := fun _ s => (s.1 : ℝ) * step
        a_nonneg := fun _ _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt hstep_pos)
        b_nonneg := fun _ _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt hstep_pos) }
    have hgrid_mem : ∀ (ix iy : ℕ), ix < Nx → iy < Ny →
        ∃ e ∈ cfg.edges, cfg.edgePoint e = ((ix : ℝ) * step, (iy : ℝ) * step) := by
      intro ix iy hix hiy
      let rx : Fin D := ⟨ix, by dsimp [D]; omega⟩
      let ry : Fin D := ⟨iy, by dsimp [D]; omega⟩
      refine ⟨⟨0, (rx, ry)⟩, ?_, rfl⟩
      unfold UniformBlockCoveringConfig.edges
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ 0, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · dsimp only [cfg, rx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix⟩
      · dsimp only [cfg, ry]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiy⟩
    obtain ⟨e₀₀, he₀₀_mem, _⟩ := hgrid_mem 0 0 (Nat.succ_pos _) (Nat.succ_pos _)
    have hE : cfg.edges.Nonempty := ⟨e₀₀, he₀₀_mem⟩
    have hD_ub : (D : ℝ) ≤ C₂' / ε := by
      have hNx : (Nx : ℝ) ≤ HX0 / step + 1 := by
        dsimp only [Nx]; push_cast
        linarith [Nat.floor_le (div_nonneg hHX0_nn (le_of_lt hstep_pos))]
      have hNy : (Ny : ℝ) ≤ HX1 / step + 1 := by
        dsimp only [Ny]; push_cast
        linarith [Nat.floor_le (div_nonneg hHX1_nn (le_of_lt hstep_pos))]
      have h2_le : (2 : ℝ) ≤ 2 / ε := by
        rw [le_div_iff₀ hε.1]; linarith [hε.2]
      have hsum_step : HX0 / step + HX1 / step = (8 * (HX0 + HX1) / γ) / ε := by
        dsimp only [step]; field_simp [hε.1.ne', hγ_pos.ne']
      calc (D : ℝ) = (Nx : ℝ) + (Ny : ℝ) := by dsimp only [D]; push_cast; rfl
        _ ≤ (HX0 / step + HX1 / step) + 2 := by linarith
        _ ≤ (8 * (HX0 + HX1) / γ) / ε + 2 / ε := by rw [hsum_step]; linarith
        _ = C₂' / ε := by dsimp only [C₂']; ring
    have hnet : ∀ z ∈ Set.Icc (0 : ℝ) HX0 ×ˢ Set.Icc (0 : ℝ) HX1,
        ∃ e ∈ cfg.edges, l1Dist2 (cfg.edgePoint e) z ≤ ε * γ / 4 := by
      rintro ⟨zx, zy⟩ ⟨hzx, hzy⟩
      let ix := Nat.floor (zx / step)
      let iy := Nat.floor (zy / step)
      have hix_lt : ix < Nx :=
        Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hzx.2 (le_of_lt hstep_pos)))
      have hiy_lt : iy < Ny :=
        Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hzy.2 (le_of_lt hstep_pos)))
      obtain ⟨e, he_mem, he_pt⟩ := hgrid_mem ix iy hix_lt hiy_lt
      refine ⟨e, he_mem, ?_⟩
      rw [he_pt]
      unfold l1Dist2
      dsimp only
      have hx_lo : (ix : ℝ) * step ≤ zx :=
        (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg hzx.1 (le_of_lt hstep_pos)))
      have hx_hi : zx ≤ ((ix : ℝ) + 1) * step :=
        (div_le_iff₀ hstep_pos).mp (le_of_lt (Nat.lt_floor_add_one (zx / step)))
      have hy_lo : (iy : ℝ) * step ≤ zy :=
        (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg hzy.1 (le_of_lt hstep_pos)))
      have hy_hi : zy ≤ ((iy : ℝ) + 1) * step :=
        (div_le_iff₀ hstep_pos).mp (le_of_lt (Nat.lt_floor_add_one (zy / step)))
      have habs_x : |(ix : ℝ) * step - zx| ≤ step :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have habs_y : |(iy : ℝ) * step - zy| ≤ step :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      dsimp only [step] at habs_x habs_y
      linarith
    refine ⟨D, cfg, hD_ge2, hD_ub,
      l1_net_strict_self_cover hX_disj hX_non
        (generatesEnvelopeOnBox_full_box (experimentEnvelope X) HX0 HX1) cfg hE hε hnet⟩

/-! ## 4. Tier `s = 1` (1D Interval Projection / Bounded-Variation Monotone Arcs) -/

/-- **Tier `s = 1` Lower Bound Theorem**:
If either coordinate of `grad(W₀)` (`W₀ ⊆ [δ, 1 - δ]^2`, `δ > 0`, `g_X ≤ M_g`, `M_g > 0`)
covers an interval `[t₀, t₀ + η]` of length `η > 0`, then for `c₁ = min 1 (η * δ / (6 * M_g)) > 0`
and EVERY `ε ∈ (0, 1)`, `K ≥ 1`, `d ≥ 1`, and ANY `cfg : UniformBlockCoveringConfig K d` achieving
`cfg.ValidSelfCover (experimentEnvelope X) (1 - ε)`:
1. `(K * d : ℝ) ≥ c₁ / ε`;
2. `(K : ℝ) ≥ c₁ / ((d : ℝ) * ε)`;
3. When `K = 1`, `(d : ℝ) ≥ c₁ / ε`. -/
theorem s1_interval_projection_lower_bound {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX_non : X.NonOrthogonal)
    {W₀ : Set (ℝ × ℝ)} {grad : ℝ × ℝ → ℝ × ℝ} {δ M_g t₀ η : ℝ}
    (hδ : 0 < δ) (hMg : 0 < M_g) (hη : 0 < η)
    (hW₀_sub : ∀ w ∈ W₀, w.1 ∈ Set.Icc δ (1 - δ) ∧ w.2 ∈ Set.Icc δ (1 - δ))
    (hgrad_nn : ∀ w ∈ W₀, 0 ≤ (grad w).1 ∧ 0 ≤ (grad w).2)
    (hgrad_env : ∀ w ∈ W₀,
      experimentEnvelope X (grad w).1 (grad w).2 =
        experimentSpectralFn X w - w.1 * (grad w).1 - w.2 * (grad w).2)
    (hg_le : ∀ w ∈ W₀, experimentSpectralFn X w ≤ M_g)
    (hproj_cov : (∀ t ∈ Set.Icc t₀ (t₀ + η), ∃ w ∈ W₀, (grad w).1 = t) ∨
                 (∀ t ∈ Set.Icc t₀ (t₀ + η), ∃ w ∈ W₀, (grad w).2 = t)) :
    let c₁ := min (1 : ℝ) (η * δ / (6 * M_g))
    0 < c₁ ∧
    ∀ {K d : ℕ} (_hd : 1 ≤ d) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
      (cfg : UniformBlockCoveringConfig K d),
      cfg.ValidSelfCover (experimentEnvelope X) (1 - ε) →
      ((K * d : ℕ) : ℝ) ≥ c₁ / ε ∧
      (K : ℝ) ≥ c₁ / ((d : ℝ) * ε) ∧
      (K = 1 → (d : ℝ) ≥ c₁ / ε) := by
  intro c₁
  have hc₀_pos : 0 < η * δ / (6 * M_g) :=
    div_pos (mul_pos hη hδ) (mul_pos (by norm_num : (0 : ℝ) < 6) hMg)
  have hc₁_pos : 0 < c₁ := lt_min zero_lt_one hc₀_pos
  refine ⟨hc₁_pos, ?_⟩
  intro K d hd ε hε cfg ⟨hE, hcov⟩
  have hforced := gradient_image_l1_covering_forced (experimentSpectralFn_bddAbove hX_non)
    hδ hW₀_sub hgrad_nn hgrad_env hg_le cfg.edges hE cfg.edgePoint hε hcov
  let R_rad := (M_g / δ) * ε
  have hR_pos : 0 < R_rad := mul_pos (div_pos hMg hδ) hε.1
  have hKd_pos_nat : 1 ≤ K * d := by
    obtain ⟨⟨ℓ₀, _⟩, _⟩ := hE
    exact Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) ℓ₀.2) (lt_of_lt_of_le Nat.zero_lt_one hd)
  -- Unified 1D coordinate bound for any vertex-coordinate map `coord : Fin K × Fin d → ℝ`:
  have hcoord_bound : ∀ (coord : Fin K × Fin d → ℝ),
      (∀ t ∈ Set.Icc t₀ (t₀ + η), ∃ p : Fin K × Fin d, |coord p - t| ≤ R_rad) →
      ((K * d : ℕ) : ℝ) ≥ c₁ / ε := by
    intro coord hcov1D
    by_cases hsmall : η ≤ 3 * R_rad
    · have h1 : (1 : ℝ) ≤ ((K * d : ℕ) : ℝ) := by exact_mod_cast hKd_pos_nat
      have hε_lb : η * δ / (6 * M_g) ≤ ε := by
        have h3 : η * δ ≤ 3 * M_g * ε := by
          have := mul_le_mul_of_nonneg_right hsmall (le_of_lt hδ)
          have hcancel : 3 * ((M_g / δ) * ε) * δ = 3 * M_g * ε := by
            field_simp [hδ.ne']
          dsimp only [R_rad] at this
          linarith
        rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 6) hMg)]
        nlinarith [hMg, hε.1]
      have hdiv_le1 : c₁ / ε ≤ 1 := by
        rw [div_le_one hε.1]
        exact le_trans (min_le_right _ _) hε_lb
      exact le_trans hdiv_le1 h1
    · have hbig : 3 * R_rad < η := not_le.mp hsmall
      let N : ℕ := Nat.floor (η / (3 * R_rad)) + 1
      let pt1D : Fin N → ℝ := fun k => t₀ + (k.1 : ℝ) * (3 * R_rad)
      have hpt_in : ∀ k : Fin N, pt1D k ∈ Set.Icc t₀ (t₀ + η) := by
        intro k
        have hk_nat : k.1 ≤ Nat.floor (η / (3 * R_rad)) := Nat.lt_succ_iff.mp k.2
        have hk_cast : (k.1 : ℝ) ≤ (Nat.floor (η / (3 * R_rad)) : ℝ) := by exact_mod_cast hk_nat
        have hk_le : (k.1 : ℝ) * (3 * R_rad) ≤ η := by
          calc (k.1 : ℝ) * (3 * R_rad)
              ≤ (Nat.floor (η / (3 * R_rad)) : ℝ) * (3 * R_rad) :=
                mul_le_mul_of_nonneg_right hk_cast (by linarith)
            _ ≤ (η / (3 * R_rad)) * (3 * R_rad) :=
                mul_le_mul_of_nonneg_right
                  (Nat.floor_le (div_nonneg (le_of_lt hη) (by linarith))) (by linarith)
            _ = η := div_mul_cancel₀ η (by linarith)
        have hk_nn : 0 ≤ (k.1 : ℝ) * (3 * R_rad) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        exact ⟨by dsimp [pt1D]; linarith, by dsimp [pt1D]; linarith⟩
      choose f hf using fun k : Fin N => hcov1D (pt1D k) (hpt_in k)
      have hf_inj : Function.Injective f := by
        intro k₁ k₂ hEq
        by_contra hne
        have htri : |pt1D k₁ - pt1D k₂| ≤ 2 * R_rad := by
          have h1 := hf k₁
          have h2 := hf k₂
          rw [← hEq] at h2
          rw [abs_sub_comm] at h1
          have ht := abs_sub_le (pt1D k₁) (coord (f k₁)) (pt1D k₂)
          linarith
        have hdiff : |pt1D k₁ - pt1D k₂| = |(k₁.1 : ℝ) - (k₂.1 : ℝ)| * (3 * R_rad) := by
          dsimp only [pt1D]
          have hsub : (t₀ + (k₁.1 : ℝ) * (3 * R_rad)) - (t₀ + (k₂.1 : ℝ) * (3 * R_rad)) =
              ((k₁.1 : ℝ) - (k₂.1 : ℝ)) * (3 * R_rad) := by ring
          rw [hsub, abs_mul, abs_of_pos (by linarith : 0 < 3 * R_rad)]
        have hk_val : k₁.1 ≠ k₂.1 := fun hv => hne (Fin.ext hv)
        have hge1_nat : 1 ≤ (k₁.1 : ℤ) - (k₂.1 : ℤ) ∨ 1 ≤ (k₂.1 : ℤ) - (k₁.1 : ℤ) := by omega
        have habs : (1 : ℝ) ≤ |(k₁.1 : ℝ) - (k₂.1 : ℝ)| := by
          rcases hge1_nat with h1 | h2
          · have h1' : (1 : ℝ) ≤ (k₁.1 : ℝ) - (k₂.1 : ℝ) := by exact_mod_cast h1
            exact le_trans h1' (le_abs_self _)
          · have h2' : (1 : ℝ) ≤ (k₂.1 : ℝ) - (k₁.1 : ℝ) := by exact_mod_cast h2
            rw [abs_sub_comm]; exact le_trans h2' (le_abs_self _)
        rw [hdiff] at htri
        have h3R : 3 * R_rad ≤ |(k₁.1 : ℝ) - (k₂.1 : ℝ)| * (3 * R_rad) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right habs (by linarith : 0 ≤ 3 * R_rad)
        linarith
      have hcard := Fintype.card_le_of_injective f hf_inj
      simp only [Fintype.card_prod, Fintype.card_fin] at hcard
      have hN_gt : η / (3 * R_rad) ≤ (N : ℝ) := by
        dsimp only [N]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
      have hN_lb : c₁ / ε ≤ (N : ℝ) := by
        have hEq : η / (3 * R_rad) = (η * δ / (3 * M_g)) / ε := by
          dsimp only [R_rad]; field_simp [hδ.ne', hMg.ne', hε.1.ne']
        have h1 : c₁ / ε ≤ (η * δ / (6 * M_g)) / ε :=
          div_le_div_of_nonneg_right (min_le_right _ _) (le_of_lt hε.1)
        have h2 : (η * δ / (6 * M_g)) / ε ≤ (η * δ / (3 * M_g)) / ε := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hε.1)
          rw [div_le_div_iff₀ (mul_pos (by norm_num) hMg) (mul_pos (by norm_num) hMg)]
          nlinarith [mul_pos hη hδ]
        exact le_trans h1 (le_trans h2 (hEq ▸ hN_gt))
      have hcast : (N : ℝ) ≤ ((K * d : ℕ) : ℝ) := by exact_mod_cast hcard
      exact le_trans hN_lb hcast
  have hKd_ge : ((K * d : ℕ) : ℝ) ≥ c₁ / ε := by
    rcases hproj_cov with h1 | h2
    · refine hcoord_bound (fun p => cfg.a p.1 p.2) fun t ht => ?_
      obtain ⟨w, hw_mem, hw_eq⟩ := h1 t ht
      obtain ⟨e, _, he_dist⟩ := hforced w hw_mem
      refine ⟨(e.1, e.2.1), ?_⟩
      unfold l1Dist2 UniformBlockCoveringConfig.edgePoint at he_dist
      rw [hw_eq] at he_dist
      linarith [abs_nonneg (cfg.b e.1 e.2.2 - (grad w).2)]
    · refine hcoord_bound (fun p => cfg.b p.1 p.2) fun t ht => ?_
      obtain ⟨w, hw_mem, hw_eq⟩ := h2 t ht
      obtain ⟨e, _, he_dist⟩ := hforced w hw_mem
      refine ⟨(e.1, e.2.2), ?_⟩
      unfold l1Dist2 UniformBlockCoveringConfig.edgePoint at he_dist
      rw [hw_eq] at he_dist
      linarith [abs_nonneg (cfg.a e.1 e.2.1 - (grad w).1)]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hK_ge : (K : ℝ) ≥ c₁ / ((d : ℝ) * ε) := by
    rw [ge_iff_le, div_le_iff₀ (mul_pos hd_pos hε.1)]
    have hmul := mul_le_mul_of_nonneg_right hKd_ge (le_of_lt hε.1)
    have hLHS : (c₁ / ε) * ε = c₁ := div_mul_cancel₀ c₁ hε.1.ne'
    push_cast at hmul
    linarith
  refine ⟨hKd_ge, hK_ge, ?_⟩
  intro hK1
  subst hK1
  simpa using hKd_ge

/-- A non-negative planar monotone arc `arc : ℝ → ℝ × ℝ` on `[0, 1]` whose two coordinates are
each continuous and monotone (either nondecreasing or nonincreasing) on `[0, 1]`. -/
structure PlanarMonotoneArc where
  arc : ℝ → ℝ × ℝ
  cont : ContinuousOn arc (Set.Icc 0 1)
  nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (arc t).1 ∧ 0 ≤ (arc t).2
  mono1 : MonotoneOn (fun t => (arc t).1) (Set.Icc 0 1) ∨
          AntitoneOn (fun t => (arc t).1) (Set.Icc 0 1)
  mono2 : MonotoneOn (fun t => (arc t).2) (Set.Icc 0 1) ∨
          AntitoneOn (fun t => (arc t).2) (Set.Icc 0 1)

namespace PlanarMonotoneArc

/-- Total `ℓ_1`-variation `|x(1) - x(0)| + |y(1) - y(0)|` of a planar monotone arc. -/
def variation (γ_arc : PlanarMonotoneArc) : ℝ :=
  l1Dist2 (γ_arc.arc 1) (γ_arc.arc 0)

lemma variation_nonneg (γ_arc : PlanarMonotoneArc) : 0 ≤ γ_arc.variation :=
  l1Dist2_nonneg _ _

/-- Arc-length parameterization distance `φ(t) = l1Dist2 (arc t) (arc 0)` satisfies
`l1Dist2 (arc t) (arc s) = |φ(t) - φ(s)|` for all `s, t ∈ [0, 1]`. -/
lemma l1Dist2_eq_abs_sub_dist_zero (γ_arc : PlanarMonotoneArc)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    l1Dist2 (γ_arc.arc t) (γ_arc.arc s) =
      |l1Dist2 (γ_arc.arc t) (γ_arc.arc 0) - l1Dist2 (γ_arc.arc s) (γ_arc.arc 0)| := by
  have h1D : ∀ (f : ℝ → ℝ),
      (MonotoneOn f (Set.Icc 0 1) ∨ AntitoneOn f (Set.Icc 0 1)) →
      ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
        |f b - f a| = |f b - f 0| - |f a - f 0| := by
    intro f hmono a b ha hb hab
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
    rcases hmono with hm | ha_anti
    · have h0a := hm h0 ha ha.1
      have hab' := hm ha hb hab
      rw [abs_of_nonneg (sub_nonneg.mpr hab'), abs_of_nonneg (sub_nonneg.mpr (le_trans h0a hab')),
        abs_of_nonneg (sub_nonneg.mpr h0a)]
      ring
    · have h0a := ha_anti h0 ha ha.1
      have hab' := ha_anti ha hb hab
      rw [abs_of_nonpos (sub_nonpos.mpr hab'), abs_of_nonpos (sub_nonpos.mpr (le_trans hab' h0a)),
        abs_of_nonpos (sub_nonpos.mpr h0a)]
      ring
  rcases le_total s t with hst | hts
  · have hx := h1D (fun u => (γ_arc.arc u).1) γ_arc.mono1 hs ht hst
    have hy := h1D (fun u => (γ_arc.arc u).2) γ_arc.mono2 hs ht hst
    unfold l1Dist2
    have hdiff_nn : 0 ≤ (|(γ_arc.arc t).1 - (γ_arc.arc 0).1| + |(γ_arc.arc t).2 - (γ_arc.arc 0).2|) -
        (|(γ_arc.arc s).1 - (γ_arc.arc 0).1| + |(γ_arc.arc s).2 - (γ_arc.arc 0).2|) := by
      linarith [abs_nonneg ((γ_arc.arc t).1 - (γ_arc.arc s).1),
        abs_nonneg ((γ_arc.arc t).2 - (γ_arc.arc s).2)]
    rw [abs_of_nonneg hdiff_nn, hx, hy]
    ring
  · have hx := h1D (fun u => (γ_arc.arc u).1) γ_arc.mono1 ht hs hts
    have hy := h1D (fun u => (γ_arc.arc u).2) γ_arc.mono2 ht hs hts
    rw [l1Dist2_comm (γ_arc.arc t) (γ_arc.arc s), abs_sub_comm]
    unfold l1Dist2
    have hdiff_nn : 0 ≤ (|(γ_arc.arc s).1 - (γ_arc.arc 0).1| + |(γ_arc.arc s).2 - (γ_arc.arc 0).2|) -
        (|(γ_arc.arc t).1 - (γ_arc.arc 0).1| + |(γ_arc.arc t).2 - (γ_arc.arc 0).2|) := by
      linarith [abs_nonneg ((γ_arc.arc s).1 - (γ_arc.arc t).1),
        abs_nonneg ((γ_arc.arc s).2 - (γ_arc.arc t).2)]
    rw [abs_of_nonneg hdiff_nn, hx, hy]
    ring

/-- Construction of an `ℓ_1`-net of radius `r_net > 0` and cardinality `⌊variation / r_net⌋ + 1`
for any `PlanarMonotoneArc`. -/
lemma exists_l1_net (γ_arc : PlanarMonotoneArc) {r_net : ℝ} (hr : 0 < r_net) :
    let N := Nat.floor (γ_arc.variation / r_net) + 1
    ∃ pts : Fin N → ℝ × ℝ,
      (∀ k : Fin N, 0 ≤ (pts k).1 ∧ 0 ≤ (pts k).2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : Fin N, l1Dist2 (pts k) (γ_arc.arc t) ≤ r_net) := by
  intro N
  let φ : ℝ → ℝ := fun t => l1Dist2 (γ_arc.arc t) (γ_arc.arc 0)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
    unfold φ l1Dist2
    exact ((continuous_fst.comp_continuousOn γ_arc.cont).sub continuousOn_const).abs.add
      (((continuous_snd.comp_continuousOn γ_arc.cont).sub continuousOn_const).abs)
  have hφ0 : φ 0 = 0 := l1Dist2_self _
  have hφ1 : φ 1 = γ_arc.variation := rfl
  have hφ_range : ∀ k : Fin N, ∃ t_k ∈ Set.Icc (0 : ℝ) 1,
      φ t_k = min ((k.1 : ℝ) * r_net) γ_arc.variation := by
    intro k
    have hv_mem : min ((k.1 : ℝ) * r_net) γ_arc.variation ∈ Set.Icc (φ 0) (φ 1) := by
      rw [hφ0, hφ1]
      exact ⟨le_min (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hr)) γ_arc.variation_nonneg,
        min_le_right _ _⟩
    exact intermediate_value_Icc zero_le_one hφ_cont hv_mem
  choose t_pt ht_mem ht_val using hφ_range
  refine ⟨fun k => γ_arc.arc (t_pt k), fun k => γ_arc.nonneg (t_pt k) (ht_mem k), ?_⟩
  intro t ht
  have hφt_nn : 0 ≤ φ t := l1Dist2_nonneg _ _
  have hφt_le : φ t ≤ γ_arc.variation := by
    have h := γ_arc.l1Dist2_eq_abs_sub_dist_zero ht ⟨zero_le_one, le_refl 1⟩
    have h2 : l1Dist2 (γ_arc.arc 1) (γ_arc.arc t) ≥ 0 := l1Dist2_nonneg _ _
    -- Even more directly: `0 ≤ t ≤ 1` implies `φ t ≤ φ 1`:
    have h01 := γ_arc.l1Dist2_eq_abs_sub_dist_zero ht ⟨zero_le_one, le_refl 1⟩
    -- Notice `φ 1 = φ t + l1Dist2 (arc 1) (arc t)`:
    by_contra hgt
    have hpos_diff : 0 < φ t - φ 1 := sub_pos.mpr (not_le.mp hgt)
    -- Evaluate at `0 ≤ t ≤ 1`:
    have h1D_le : ∀ (f : ℝ → ℝ),
        (MonotoneOn f (Set.Icc 0 1) ∨ AntitoneOn f (Set.Icc 0 1)) →
        |f t - f 0| ≤ |f 1 - f 0| := by
      intro f hm
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
      have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
      rcases hm with hmon | hant
      · rw [abs_of_nonneg (sub_nonneg.mpr (hmon h0 ht ht.1)),
            abs_of_nonneg (sub_nonneg.mpr (hmon h0 h1 zero_le_one))]
        linarith [hmon ht h1 ht.2]
      · rw [abs_of_nonpos (sub_nonpos.mpr (hant h0 ht ht.1)),
            abs_of_nonpos (sub_nonpos.mpr (hant h0 h1 zero_le_one))]
        linarith [hant ht h1 ht.2]
    have hx := h1D_le (fun u => (γ_arc.arc u).1) γ_arc.mono1
    have hy := h1D_le (fun u => (γ_arc.arc u).2) γ_arc.mono2
    unfold φ l1Dist2 at hpos_diff
    linarith
  let k₀ : ℕ := Nat.floor (φ t / r_net)
  have hk₀_lt : k₀ < N :=
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hφt_le (le_of_lt hr)))
  refine ⟨⟨k₀, hk₀_lt⟩, ?_⟩
  rw [γ_arc.l1Dist2_eq_abs_sub_dist_zero ht (ht_mem ⟨k₀, hk₀_lt⟩)]
  change |φ (t_pt ⟨k₀, hk₀_lt⟩) - φ t| ≤ r_net
  rw [ht_val ⟨k₀, hk₀_lt⟩]
  have hk₀_lo : (k₀ : ℝ) * r_net ≤ φ t :=
    (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hφt_nn (le_of_lt hr)))
  have hk₀_hi : φ t ≤ ((k₀ : ℝ) + 1) * r_net :=
    (div_le_iff₀ hr).mp (le_of_lt (Nat.lt_floor_add_one (φ t / r_net)))
  have hmin_eq : min ((k₀ : ℝ) * r_net) γ_arc.variation = (k₀ : ℝ) * r_net :=
    min_eq_left (le_trans hk₀_lo hφt_le)
  rw [hmin_eq]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end PlanarMonotoneArc

/-- **Tier `s = 1` Upper Bound (Bounded-Variation Monotone-Arc Packing Theorem)**:
Suppose `experimentEnvelope X` (`X` disjoint-support, non-orthogonal) is generated on
`[0, H_{X_0}] × [0, H_{X_1}]` by the union of `M ≥ 1` planar monotone arcs `arcs : Fin M → PlanarMonotoneArc`
each of total `ℓ_1`-variation at most `V ≥ 0`. Then there exist explicit constants
`C₁ > 0` and `C₁' > 0` depending only on `(X, M, V)` such that:
1. For EVERY `d ≥ 2` and EVERY `ε ∈ (0, 1)`, there exists `K ≥ 1` and `cfg : UniformBlockCoveringConfig K d`
   with `(K : ℝ) ≤ C₁ * max 1 (((d : ℝ) * ε)⁻¹)` and
   `cfg.StrictSelfCover (experimentEnvelope X) (1 - ε) (ε * g_X(0, 0) / 2)`;
2. For EVERY `ε ∈ (0, 1)`, there exists a single-block (`K = 1`) quantum dimension `D ≥ 2`
   with `(D : ℝ) ≤ C₁' / ε` and `cfg : UniformBlockCoveringConfig 1 D` achieving
   `cfg.StrictSelfCover (experimentEnvelope X) (1 - ε) (ε * g_X(0, 0) / 2)`. -/
theorem s1_monotone_arc_packing_upper_bound {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX_disj : X.DisjointSupport) (hX_non : X.NonOrthogonal)
    {M : ℕ} (hM : 1 ≤ M) (arcs : Fin M → PlanarMonotoneArc)
    {V : ℝ} (hV_nn : 0 ≤ V) (hV_ub : ∀ a : Fin M, (arcs a).variation ≤ V)
    (hgen : GeneratesEnvelopeOnBox (experimentEnvelope X)
      (minPosNegLog X.state0 X.h0.1) (minPosNegLog X.state1 X.h1.1)
      (⋃ a : Fin M, (arcs a).arc '' Set.Icc (0 : ℝ) 1)) :
    ∃ (C₁ C₁' : ℝ), 0 < C₁ ∧ 0 < C₁' ∧
      (∀ {d : ℕ} (_hd : 2 ≤ d) {ε : ℝ} (_hε : ε ∈ Set.Ioo (0 : ℝ) 1),
        ∃ (K : ℕ) (cfg : UniformBlockCoveringConfig K d),
          1 ≤ K ∧
          (K : ℝ) ≤ C₁ * max 1 (((d : ℝ) * ε)⁻¹) ∧
          cfg.StrictSelfCover (experimentEnvelope X) (1 - ε)
            (ε * experimentSpectralFn X (0, 0) / 2)) ∧
      (∀ {ε : ℝ} (_hε : ε ∈ Set.Ioo (0 : ℝ) 1),
        ∃ (D : ℕ) (cfg : UniformBlockCoveringConfig 1 D),
          2 ≤ D ∧
          (D : ℝ) ≤ C₁' / ε ∧
          cfg.StrictSelfCover (experimentEnvelope X) (1 - ε)
            (ε * experimentSpectralFn X (0, 0) / 2)) := by
  let γ := experimentSpectralFn X (0, 0)
  have hγ_pos : 0 < γ := experimentSpectralFn_zero_pos hX_disj hX_non
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM)
  let C₁ := 1 + 3 * (M : ℝ) * (1 + 4 * V / γ)
  let C₁' := 2 * (M : ℝ) * (1 + 4 * V / γ)
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₁'_pos : 0 < C₁' := by positivity
  refine ⟨C₁, C₁', hC₁_pos, hC₁'_pos, ?_, ?_⟩
  · -- Part 1: Pack `⌊d / 2⌋` edges per `d`-dimensional block:
    intro d hd ε hε
    let r_net := ε * γ / 4
    have hr_pos : 0 < r_net := div_pos (mul_pos hε.1 hγ_pos) (by norm_num)
    let N_arc : ℕ := Nat.floor (V / r_net) + 1
    have hnet_each : ∀ a : Fin M, ∃ pts : Fin N_arc → ℝ × ℝ,
        (∀ k : Fin N_arc, 0 ≤ (pts k).1 ∧ 0 ≤ (pts k).2) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : Fin N_arc, l1Dist2 (pts k) ((arcs a).arc t) ≤ r_net) := by
      intro a
      obtain ⟨pts₀, hnn₀, hcov₀⟩ := (arcs a).exists_l1_net hr_pos
      let Na := Nat.floor ((arcs a).variation / r_net) + 1
      have hNa_le : Na ≤ N_arc :=
        Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right (hV_ub a) (le_of_lt hr_pos)))
      have hNa_pos : 0 < Na := Nat.succ_pos _
      let extPts : Fin N_arc → ℝ × ℝ := fun k =>
        if h : k.1 < Na then pts₀ ⟨k.1, h⟩ else pts₀ ⟨0, hNa_pos⟩
      refine ⟨extPts, fun k => ?_, fun t ht => ?_⟩
      · dsimp only [extPts]; split_ifs with h
        · exact hnn₀ ⟨k.1, h⟩
        · exact hnn₀ ⟨0, hNa_pos⟩
      · obtain ⟨k₀, hk₀⟩ := hcov₀ t ht
        let k' : Fin N_arc := ⟨k₀.1, lt_of_lt_of_le k₀.2 hNa_le⟩
        refine ⟨k', ?_⟩
        have hEq : extPts k' = pts₀ k₀ := by
          dsimp only [extPts, k']; rw [dif_pos k₀.2]
        rwa [hEq]
    choose pts_arc hpts_nn hpts_cov using hnet_each
    let S : ℕ := M * N_arc
    have hS_pos : 1 ≤ S := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one hM) (Nat.succ_pos _)
    let eS : Fin S ≃ Fin M × Fin N_arc := finProdFinEquiv.symm
    let allPts : Fin S → ℝ × ℝ := fun s => pts_arc (eS s).1 (eS s).2
    let m : ℕ := d / 2
    have hm_pos : 1 ≤ m := by dsimp only [m]; omega
    have h2m_le : m + m ≤ d := by dsimp only [m]; omega
    let K : ℕ := (S - 1) / m + 1
    have hK_ge1 : 1 ≤ K := Nat.succ_pos _
    let cfg : UniformBlockCoveringConfig K d :=
      { I := fun ℓ => Finset.univ.filter (fun r : Fin d => r.1 < m ∧ ℓ.1 * m + r.1 < S)
        J := fun ℓ => Finset.univ.filter (fun r : Fin d => r.1 < m ∧ ℓ.1 * m + r.1 < S)
        card_add_le := by
          intro ℓ
          have hsub_m : (Finset.univ.filter (fun r : Fin d => r.1 < m)).card ≤ m := by
            let f : { r : Fin d // r.1 < m } → Fin m := fun r => ⟨r.1.1, r.2⟩
            have hf_inj : Function.Injective f := fun r₁ r₂ h =>
              Subtype.ext (Fin.ext (congr_arg (fun x : Fin m => x.1) h))
            have h1 := Fintype.card_le_of_injective f hf_inj
            rwa [Fintype.card_of_subtype (Finset.univ.filter (fun r : Fin d => r.1 < m))
              (fun _ => Finset.mem_filter_univ _), Fintype.card_fin] at h1
          have hI_le : (Finset.univ.filter
              (fun r : Fin d => r.1 < m ∧ ℓ.1 * m + r.1 < S)).card ≤ m :=
            le_trans (Finset.card_le_card fun r hr =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.1⟩) hsub_m
          exact le_trans (add_le_add hI_le hI_le) h2m_le
        a := fun ℓ r => if h : ℓ.1 * m + r.1 < S then (allPts ⟨ℓ.1 * m + r.1, h⟩).1 else 0
        b := fun ℓ r => if h : ℓ.1 * m + r.1 < S then (allPts ⟨ℓ.1 * m + r.1, h⟩).2 else 0
        a_nonneg := by
          intro ℓ r; split_ifs with h
          · exact (hpts_nn _ _).1
          · exact le_refl 0
        b_nonneg := by
          intro ℓ r; split_ifs with h
          · exact (hpts_nn _ _).2
          · exact le_refl 0 }
    have hpt_mem : ∀ idx_s : Fin S, ∃ e ∈ cfg.edges, cfg.edgePoint e = allPts idx_s := by
      intro idx_s
      have hm_gt0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm_pos
      have hℓ_lt : idx_s.1 / m < K := by
        dsimp only [K]
        have : idx_s.1 ≤ S - 1 := by omega
        exact Nat.lt_succ_of_le (Nat.div_le_div_right this)
      let ℓ : Fin K := ⟨idx_s.1 / m, hℓ_lt⟩
      have hr_lt_m : idx_s.1 % m < m := Nat.mod_lt idx_s.1 hm_gt0
      let r : Fin d := ⟨idx_s.1 % m, lt_of_lt_of_le hr_lt_m (by omega)⟩
      have hdiv : ℓ.1 * m + r.1 = idx_s.1 := by
        dsimp only [ℓ, r]; rw [mul_comm]; exact Nat.div_add_mod idx_s.1 m
      have hr_mem : r ∈ cfg.I ℓ := by
        dsimp only [cfg]; rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hr_lt_m, ?_⟩
        rw [hdiv]; exact idx_s.2
      refine ⟨⟨ℓ, (r, r)⟩, ?_, ?_⟩
      · unfold UniformBlockCoveringConfig.edges
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ ℓ, Finset.mem_product.mpr ⟨hr_mem, hr_mem⟩⟩
      · unfold UniformBlockCoveringConfig.edgePoint
        dsimp only [cfg]
        have hlt : ℓ.1 * m + r.1 < S := by rw [hdiv]; exact idx_s.2
        rw [dif_pos hlt, dif_pos hlt]
        have hfin : (⟨ℓ.1 * m + r.1, hlt⟩ : Fin S) = idx_s := Fin.ext hdiv
        rw [hfin]
    obtain ⟨e₀, he₀_mem, _⟩ := hpt_mem ⟨0, lt_of_lt_of_le Nat.zero_lt_one hS_pos⟩
    have hE : cfg.edges.Nonempty := ⟨e₀, he₀_mem⟩
    have hK_ub : (K : ℝ) ≤ C₁ * max 1 (((d : ℝ) * ε)⁻¹) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd_le_3m : (d : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast le_three_mul_half hd
      let t := max (1 : ℝ) (((d : ℝ) * ε)⁻¹)
      have ht_ge1 : 1 ≤ t := le_max_left _ _
      have ht_ge_inv : ((d : ℝ) * ε)⁻¹ ≤ t := le_max_right _ _
      have hS_ub : (S : ℝ) ≤ (M : ℝ) * (1 + 4 * V / γ) / ε := by
        have hN : (N_arc : ℝ) ≤ V / r_net + 1 := by
          dsimp only [N_arc]; push_cast
          linarith [Nat.floor_le (div_nonneg hV_nn (le_of_lt hr_pos))]
        have h1_le : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε.1]; linarith [hε.2]
        have hVr : V / r_net = (4 * V / γ) / ε := by
          dsimp only [r_net]; field_simp [hε.1.ne', hγ_pos.ne']
        have hN' : (N_arc : ℝ) ≤ (1 + 4 * V / γ) / ε := by
          rw [hVr] at hN
          have : (4 * V / γ) / ε + 1 / ε = (1 + 4 * V / γ) / ε := by ring
          linarith
        calc (S : ℝ) = (M : ℝ) * (N_arc : ℝ) := by dsimp only [S]; push_cast; rfl
          _ ≤ (M : ℝ) * ((1 + 4 * V / γ) / ε) := mul_le_mul_of_nonneg_left hN' (le_of_lt hM_pos)
          _ = (M : ℝ) * (1 + 4 * V / γ) / ε := (mul_div_assoc _ _ _).symm
      have hK_step : (K : ℝ) ≤ 1 + (S : ℝ) / (m : ℝ) := by
        dsimp only [K]; push_cast
        have hdiv : (((S - 1) / m : ℕ) : ℝ) ≤ ((S - 1 : ℕ) : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hm_rpos]
          exact_mod_cast Nat.div_mul_le_self (S - 1) m
        have hS1 : ((S - 1 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast Nat.sub_le S 1
        linarith [div_le_div_of_nonneg_right hS1 (le_of_lt hm_rpos)]
      have hSm : (S : ℝ) / (m : ℝ) ≤ 3 * (M : ℝ) * (1 + 4 * V / γ) * ((d : ℝ) * ε)⁻¹ := by
        calc (S : ℝ) / (m : ℝ) ≤ ((M : ℝ) * (1 + 4 * V / γ) / ε) / (m : ℝ) :=
              div_le_div_of_nonneg_right hS_ub (le_of_lt hm_rpos)
          _ = ((M : ℝ) * (1 + 4 * V / γ)) / ((m : ℝ) * ε) := by
              rw [div_div, mul_comm ε (m : ℝ)]
          _ ≤ ((M : ℝ) * (1 + 4 * V / γ)) / (((d : ℝ) / 3) * ε) := by
              apply div_le_div_of_nonneg_left (by positivity)
                (mul_pos (div_pos hd_pos (by norm_num)) hε.1)
              exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hε.1)
          _ = 3 * (M : ℝ) * (1 + 4 * V / γ) * ((d : ℝ) * ε)⁻¹ := by
              rw [← div_eq_mul_inv]; field_simp [hd_pos.ne', hε.1.ne']
      have h3 : 3 * (M : ℝ) * (1 + 4 * V / γ) * ((d : ℝ) * ε)⁻¹ ≤
          3 * (M : ℝ) * (1 + 4 * V / γ) * t :=
        mul_le_mul_of_nonneg_left ht_ge_inv (by positivity)
      have h4 : (1 : ℝ) ≤ 1 * t := by simpa using ht_ge1
      calc (K : ℝ) ≤ 1 + 3 * (M : ℝ) * (1 + 4 * V / γ) * t := by linarith
        _ ≤ 1 * t + 3 * (M : ℝ) * (1 + 4 * V / γ) * t := by linarith
        _ = C₁ * t := by dsimp only [C₁]; ring
    have hnet : ∀ z ∈ (⋃ a : Fin M, (arcs a).arc '' Set.Icc (0 : ℝ) 1),
        ∃ e ∈ cfg.edges, l1Dist2 (cfg.edgePoint e) z ≤ ε * γ / 4 := by
      intro z hz
      rcases Set.mem_iUnion.mp hz with ⟨a, t, ht_mem, rfl⟩
      obtain ⟨k, hk_dist⟩ := hpts_cov a t ht_mem
      let s_idx : Fin S := eS.symm (a, k)
      obtain ⟨e, he_mem, he_pt⟩ := hpt_mem s_idx
      refine ⟨e, he_mem, ?_⟩
      have hall : allPts s_idx = pts_arc a k := by
        dsimp only [allPts, s_idx]; rw [eS.apply_symm_apply]
      rwa [he_pt, hall]
    refine ⟨K, cfg, hK_ge1, hK_ub,
      l1_net_strict_self_cover hX_disj hX_non hgen cfg hE hε hnet⟩
  · -- Part 2: Single-block (`K = 1`) quantum dimension `D = 2 * S ≤ C₁' / ε`:
    intro ε hε
    let r_net := ε * γ / 4
    have hr_pos : 0 < r_net := div_pos (mul_pos hε.1 hγ_pos) (by norm_num)
    let N_arc : ℕ := Nat.floor (V / r_net) + 1
    have hnet_each : ∀ a : Fin M, ∃ pts : Fin N_arc → ℝ × ℝ,
        (∀ k : Fin N_arc, 0 ≤ (pts k).1 ∧ 0 ≤ (pts k).2) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : Fin N_arc, l1Dist2 (pts k) ((arcs a).arc t) ≤ r_net) := by
      intro a
      obtain ⟨pts₀, hnn₀, hcov₀⟩ := (arcs a).exists_l1_net hr_pos
      let Na := Nat.floor ((arcs a).variation / r_net) + 1
      have hNa_le : Na ≤ N_arc :=
        Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right (hV_ub a) (le_of_lt hr_pos)))
      have hNa_pos : 0 < Na := Nat.succ_pos _
      let extPts : Fin N_arc → ℝ × ℝ := fun k =>
        if h : k.1 < Na then pts₀ ⟨k.1, h⟩ else pts₀ ⟨0, hNa_pos⟩
      refine ⟨extPts, fun k => ?_, fun t ht => ?_⟩
      · dsimp only [extPts]; split_ifs with h
        · exact hnn₀ ⟨k.1, h⟩
        · exact hnn₀ ⟨0, hNa_pos⟩
      · obtain ⟨k₀, hk₀⟩ := hcov₀ t ht
        let k' : Fin N_arc := ⟨k₀.1, lt_of_lt_of_le k₀.2 hNa_le⟩
        refine ⟨k', ?_⟩
        have hEq : extPts k' = pts₀ k₀ := by
          dsimp only [extPts, k']; rw [dif_pos k₀.2]
        rwa [hEq]
    choose pts_arc hpts_nn hpts_cov using hnet_each
    let S : ℕ := M * N_arc
    have hS_pos : 1 ≤ S := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one hM) (Nat.succ_pos _)
    let eS : Fin S ≃ Fin M × Fin N_arc := finProdFinEquiv.symm
    let allPts : Fin S → ℝ × ℝ := fun s => pts_arc (eS s).1 (eS s).2
    let D : ℕ := S + S
    have hD_ge2 : 2 ≤ D := by dsimp only [D]; omega
    let cfg : UniformBlockCoveringConfig 1 D :=
      { I := fun _ => Finset.univ.filter (fun r : Fin D => r.1 < S)
        J := fun _ => Finset.univ.filter (fun r : Fin D => r.1 < S)
        card_add_le := by
          intro _
          have hsub : (Finset.univ.filter (fun r : Fin D => r.1 < S)).card ≤ S := by
            let f : { r : Fin D // r.1 < S } → Fin S := fun r => ⟨r.1.1, r.2⟩
            have hf_inj : Function.Injective f := fun r₁ r₂ h =>
              Subtype.ext (Fin.ext (congr_arg (fun x : Fin S => x.1) h))
            have h1 := Fintype.card_le_of_injective f hf_inj
            rwa [Fintype.card_of_subtype (Finset.univ.filter (fun r : Fin D => r.1 < S))
              (fun _ => Finset.mem_filter_univ _), Fintype.card_fin] at h1
          exact add_le_add hsub hsub
        a := fun _ r => if h : r.1 < S then (allPts ⟨r.1, h⟩).1 else 0
        b := fun _ r => if h : r.1 < S then (allPts ⟨r.1, h⟩).2 else 0
        a_nonneg := by
          intro _ r; split_ifs with h
          · exact (hpts_nn _ _).1
          · exact le_refl 0
        b_nonneg := by
          intro _ r; split_ifs with h
          · exact (hpts_nn _ _).2
          · exact le_refl 0 }
    have hpt_mem : ∀ idx_s : Fin S, ∃ e ∈ cfg.edges, cfg.edgePoint e = allPts idx_s := by
      intro idx_s
      let r : Fin D := ⟨idx_s.1, by dsimp [D]; omega⟩
      have hr_mem : r ∈ cfg.I 0 := by
        dsimp only [cfg, r]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx_s.2⟩
      refine ⟨⟨0, (r, r)⟩, ?_, ?_⟩
      · unfold UniformBlockCoveringConfig.edges
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ 0, Finset.mem_product.mpr ⟨hr_mem, hr_mem⟩⟩
      · unfold UniformBlockCoveringConfig.edgePoint
        dsimp only [cfg, r]
        rw [dif_pos idx_s.2, dif_pos idx_s.2]
    obtain ⟨e₀, he₀_mem, _⟩ := hpt_mem ⟨0, lt_of_lt_of_le Nat.zero_lt_one hS_pos⟩
    have hE : cfg.edges.Nonempty := ⟨e₀, he₀_mem⟩
    have hD_ub : (D : ℝ) ≤ C₁' / ε := by
      have hN : (N_arc : ℝ) ≤ (1 + 4 * V / γ) / ε := by
        have h1 : (N_arc : ℝ) ≤ V / r_net + 1 := by
          dsimp only [N_arc]; push_cast
          linarith [Nat.floor_le (div_nonneg hV_nn (le_of_lt hr_pos))]
        have h1_le : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε.1]; linarith [hε.2]
        have hVr : V / r_net = (4 * V / γ) / ε := by
          dsimp only [r_net]; field_simp [hε.1.ne', hγ_pos.ne']
        rw [hVr] at h1
        have : (4 * V / γ) / ε + 1 / ε = (1 + 4 * V / γ) / ε := by ring
        linarith
      calc (D : ℝ) = 2 * (M : ℝ) * (N_arc : ℝ) := by dsimp only [D, S]; push_cast; ring
        _ ≤ 2 * (M : ℝ) * ((1 + 4 * V / γ) / ε) :=
            mul_le_mul_of_nonneg_left hN (by positivity)
        _ = C₁' / ε := by dsimp only [C₁']; ring
    have hnet : ∀ z ∈ (⋃ a : Fin M, (arcs a).arc '' Set.Icc (0 : ℝ) 1),
        ∃ e ∈ cfg.edges, l1Dist2 (cfg.edgePoint e) z ≤ ε * γ / 4 := by
      intro z hz
      rcases Set.mem_iUnion.mp hz with ⟨a, t, ht_mem, rfl⟩
      obtain ⟨k, hk_dist⟩ := hpts_cov a t ht_mem
      let s_idx : Fin S := eS.symm (a, k)
      obtain ⟨e, he_mem, he_pt⟩ := hpt_mem s_idx
      refine ⟨e, he_mem, ?_⟩
      have hall : allPts s_idx = pts_arc a k := by
        dsimp only [allPts, s_idx]; rw [eS.apply_symm_apply]
      rwa [he_pt, hall]
    refine ⟨D, cfg, hD_ge2, hD_ub,
      l1_net_strict_self_cover hX_disj hX_non hgen cfg hE hε hnet⟩

/-! ## 5. Tier `s = 0` (`O(1)` Constant Complexity) and Explicit Matrix Realizations -/

/-- **Tier `s = 0` Constant-Complexity Theorem**:
If `experimentEnvelope X` (`X` disjoint-support, non-orthogonal) is generated on
`[0, H_{X_0}] × [0, H_{X_1}]` by a single non-negative gradient point `{z₀}` (`z₀.1, z₀.2 ≥ 0`),
then `K = 1` block of dimension `d ≥ 2` (`D = 2`, `O(1)` resources independent of `ε`!) with a
single active edge achieves `StrictSelfCover (experimentEnvelope X) (1 - ε) (ε * g_X(0, 0) / 2)`
for EVERY `ε ∈ (0, 1)`. -/
theorem s0_singleton_constant_complexity {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX_disj : X.DisjointSupport) (hX_non : X.NonOrthogonal)
    {z₀ : ℝ × ℝ} (hz₀_nn : 0 ≤ z₀.1 ∧ 0 ≤ z₀.2)
    (hgen : GeneratesEnvelopeOnBox (experimentEnvelope X)
      (minPosNegLog X.state0 X.h0.1) (minPosNegLog X.state1 X.h1.1) {z₀})
    {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ cfg : UniformBlockCoveringConfig 1 d,
      cfg.edges.card = 1 ∧
      cfg.StrictSelfCover (experimentEnvelope X) (1 - ε)
        (ε * experimentSpectralFn X (0, 0) / 2) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let cfg : UniformBlockCoveringConfig 1 d :=
    { I := fun _ => {i₀}
      J := fun _ => {i₀}
      card_add_le := fun _ => by simp [hd]
      a := fun _ _ => z₀.1
      b := fun _ _ => z₀.2
      a_nonneg := fun _ _ => hz₀_nn.1
      b_nonneg := fun _ _ => hz₀_nn.2 }
  have he_mem : (⟨0, (i₀, i₀)⟩ : Σ _ℓ : Fin 1, Fin d × Fin d) ∈ cfg.edges := by
    unfold UniformBlockCoveringConfig.edges
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ 0,
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self i₀, Finset.mem_singleton_self i₀⟩⟩
  have hE : cfg.edges.Nonempty := ⟨⟨0, (i₀, i₀)⟩, he_mem⟩
  have hcard1 : cfg.edges.card = 1 := by
    unfold UniformBlockCoveringConfig.edges
    simp [cfg]
  have hnet : ∀ z ∈ ({z₀} : Set (ℝ × ℝ)),
      ∃ e ∈ cfg.edges, l1Dist2 (cfg.edgePoint e) z ≤ ε * experimentSpectralFn X (0, 0) / 4 := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    refine ⟨⟨0, (i₀, i₀)⟩, he_mem, ?_⟩
    have hpt : cfg.edgePoint ⟨0, (i₀, i₀)⟩ = z₀ := Prod.ext rfl rfl
    rw [hpt, l1Dist2_self]
    have hγ := experimentSpectralFn_zero_pos hX_disj hX_non
    exact div_nonneg (mul_nonneg (le_of_lt hε.1) (le_of_lt hγ)) (by norm_num)
  exact ⟨cfg, hcard1, l1_net_strict_self_cover hX_disj hX_non hgen cfg hE hε hnet⟩

/-! ### Reusable Rank-One Spectral Diagonalization Helper for Matrix Realizations -/

/-- Extending any unit vector `v : idx → ℂ` (`star v ⬝ᵥ v = 1`) to a unitary matrix `U` whose
`i₀`-th column is `v`, yielding `vecProj v = U * diagonal (if · = i₀ then 1 else 0) * Uᴴ`. -/
private lemma exists_unitary_diag_vecProj {idx : Type*} [Fintype idx] [DecidableEq idx]
    (i₀ : idx) {v : idx → ℂ} (hv : star v ⬝ᵥ v = 1) :
    ∃ U ∈ Matrix.unitaryGroup idx ℂ,
      vecProj v = U * diagonal (fun i : idx => if i = i₀ then (1 : ℂ) else 0) * Uᴴ := by
  let toE := (WithLp.equiv 2 (idx → ℂ)).symm
  let vE : EuclideanSpace ℂ idx := toE v
  have hvE_norm : inner ℂ vE vE = (1 : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact hv
  let S : Submodule ℂ (EuclideanSpace ℂ idx) := Submodule.span ℂ {vE}
  have hvE_ne : vE ≠ 0 := by
    intro h0; simp [h0] at hvE_norm
  have hS_dim : Module.finrank ℂ S = 1 := finrank_span_singleton hvE_ne
  have hPerp_dim : Module.finrank ℂ (Sᗮ : Submodule ℂ (EuclideanSpace ℂ idx)) + 1 =
      Fintype.card idx := by
    have hsum := S.finrank_add_finrank_orthogonal
    have htot : Module.finrank ℂ (EuclideanSpace ℂ idx) = Fintype.card idx :=
      finrank_euclideanSpace
    omega
  let ComplIdx := { i : idx // i ≠ i₀ }
  have hCompl_card : Fintype.card ComplIdx =
      Module.finrank ℂ (Sᗮ : Submodule ℂ (EuclideanSpace ℂ idx)) := by
    have hc : Fintype.card ComplIdx + 1 = Fintype.card idx := by
      simp only [ComplIdx, ne_eq, Fintype.card_subtype_compl]
      have hpos : 1 ≤ Fintype.card idx := Fintype.card_pos_iff.mpr ⟨i₀⟩
      have h1 : Fintype.card { x : idx // x = i₀ } = 1 := Fintype.card_unique
      omega
    omega
  let ePerp : ComplIdx ≃ Fin (Module.finrank ℂ (Sᗮ : Submodule ℂ (EuclideanSpace ℂ idx))) :=
    Fintype.equivOfCardEq (hCompl_card.trans (Fintype.card_fin _).symm)
  let bPerp := stdOrthonormalBasis ℂ (Sᗮ : Submodule ℂ (EuclideanSpace ℂ idx))
  let cols : idx → EuclideanSpace ℂ idx := fun i =>
    if h : i = i₀ then vE else (bPerp (ePerp ⟨i, h⟩)).1
  have hcols_ortho : Orthonormal ℂ cols := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · have hij : i = j := hi.trans hj.symm
      simp only [cols, hi, hj, ↓reduceDIte, ↓reduceIte]
      exact hvE_norm
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [if_neg hij]
      simp only [cols, hi, hj, ↓reduceDIte]
      have hmemS : vE ∈ S := Submodule.subset_span (Set.mem_singleton vE)
      exact Submodule.inner_right_of_mem_orthogonal hmemS (bPerp (ePerp ⟨j, hj⟩)).2
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      rw [if_neg hij]
      simp only [cols, hi, hj, ↓reduceDIte]
      have hmemS : vE ∈ S := Submodule.subset_span (Set.mem_singleton vE)
      rw [← inner_conj_symm,
        Submodule.inner_right_of_mem_orthogonal hmemS (bPerp (ePerp ⟨i, hi⟩)).2, map_zero]
    · simp only [cols, hi, hj, ↓reduceDIte]
      have h := orthonormal_iff_ite.mp bPerp.orthonormal (ePerp ⟨i, hi⟩) (ePerp ⟨j, hj⟩)
      change inner ℂ (bPerp (ePerp ⟨i, hi⟩)) (bPerp (ePerp ⟨j, hj⟩)) = if i = j then 1 else 0
      rw [h]
      have hinj : (ePerp ⟨i, hi⟩ = ePerp ⟨j, hj⟩) ↔ i = j := by
        rw [Equiv.apply_eq_iff_eq, Subtype.ext_iff]
      by_cases hij : i = j <;> simp [hinj, hij]
  let U : Matrix idx idx ℂ := Matrix.of fun r c => (cols c).ofLp r
  have hU_star_U : Uᴴ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply]
    have h := orthonormal_iff_ite.mp hcols_ortho i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h
  refine ⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU_star_U, ?_⟩
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, U, Matrix.of_apply]
  rw [Finset.sum_eq_single i₀]
  · simp [cols, vE, toE, vecProj_apply]
  · intro k _ hk; simp [hk]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))

private lemma psdRpow_vecProj {idx : Type*} [Fintype idx] [DecidableEq idx] [Nonempty idx]
    {v : idx → ℂ} (hv : star v ⬝ᵥ v = 1) (w : ℝ) :
    psdRpow (vecProj v) (vecProj_posSemidef v) w = vecProj v := by
  let i₀ : idx := Classical.arbitrary idx
  obtain ⟨U, hU_mem, hspec⟩ := exists_unitary_diag_vecProj i₀ hv
  have hspec_real : vecProj v =
      U * diagonal (fun i : idx => ((if i = i₀ then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ := by
    rw [hspec]; congr 2; ext i j; by_cases hij : i = j <;> simp [hij]; split_ifs <;> simp
  unfold psdRpow
  rw [hermitian_cfc_eq_of_unitary_diag (vecProj_isHermitian v) hU_mem _ hspec_real]
  rw [hspec]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
    by_cases hi : i = i₀ <;> simp [hi]
  · simp [hij]

private lemma supportProj_vecProj {idx : Type*} [Fintype idx] [DecidableEq idx] [Nonempty idx]
    {v : idx → ℂ} (hv : star v ⬝ᵥ v = 1) :
    supportProj (vecProj v) (vecProj_posSemidef v) = vecProj v := by
  rw [← psdRpow_zero_eq_supportProj, psdRpow_vecProj hv]

private lemma opNormSq_and_schattenSum_of_mul_conjTranspose_eq_vecProj
    {idx : Type*} [Fintype idx] [DecidableEq idx] [Nonempty idx]
    (M : Matrix idx idx ℂ) {v : idx → ℂ} (hv : star v ⬝ᵥ v = 1) {c : ℝ} (hc : 0 ≤ c)
    (hMM : M * Mᴴ = (c : ℂ) • vecProj v) :
    opNormSq M = c ∧ ∀ r : ℝ, 0 < r → schattenSum M r = (Real.sqrt c) ^ r := by
  let i₀ : idx := Classical.arbitrary idx
  obtain ⟨U, hU_mem, hspec_v⟩ := exists_unitary_diag_vecProj i₀ hv
  have hMM' : (Mᴴ)ᴴ * Mᴴ =
      U * diagonal (fun i : idx => ((if i = i₀ then c else 0 : ℝ) : ℂ)) * Uᴴ := by
    rw [Matrix.conjTranspose_conjTranspose, hMM, hspec_v, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      by_cases hi : i = i₀ <;> simp [hi]
    · simp [hij]
  let hPSD := Matrix.posSemidef_conjTranspose_mul_self Mᴴ
  constructor
  · rw [← opNormSq_conjTranspose]
    unfold opNormSq
    rw [dif_pos Finset.univ_nonempty]
    have hsup := hermitian_sup_eigenvalues_eq hPSD.isHermitian hU_mem
      (fun i : idx => if i = i₀ then c else 0) hMM' id
    simp only [id_eq] at hsup
    rw [hsup]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      by_cases hi : i = i₀
      · simp [hi]
      · simp [hi, hc]
    · calc c = (fun i : idx => if i = i₀ then c else 0) i₀ := by simp
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : idx => if i = i₀ then c else 0) :=
          Finset.le_sup' (fun i : idx => if i = i₀ then c else 0) (Finset.mem_univ i₀)
  · intro r hr
    rw [← schattenSum_conjTranspose]
    unfold schattenSum singularValues
    have hsum := hermitian_sum_eigenvalues_eq hPSD.isHermitian hU_mem
      (fun i : idx => if i = i₀ then c else 0) hMM' (fun t => (Real.sqrt t) ^ r)
    rw [hsum, Finset.sum_eq_single i₀]
    · simp
    · intro k _ hk; simp [hk, Real.zero_rpow hr.ne']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))

private lemma psdRpow_diagonal_nonneg {idx : Type*} [Fintype idx] [DecidableEq idx]
    (d : idx → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hPSD : (diagonal (fun i => (d i : ℂ))).PosSemidef) (w : ℝ) :
    psdRpow (diagonal (fun i => (d i : ℂ))) hPSD w =
      diagonal (fun i => ((if 0 < d i then (d i) ^ w else 0 : ℝ) : ℂ)) := by
  have h1_unit : (1 : Matrix idx idx ℂ) ∈ Matrix.unitaryGroup idx ℂ :=
    Submonoid.one_mem _
  have hspec : diagonal (fun i => (d i : ℂ)) =
      (1 : Matrix idx idx ℂ) * diagonal (fun i => (d i : ℂ)) * (1 : Matrix idx idx ℂ)ᴴ := by
    simp
  unfold psdRpow
  rw [hermitian_cfc_eq_of_unitary_diag hPSD.isHermitian h1_unit d hspec]
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-! ### Explicit Realization 1 (`s = 0`): Non-Orthogonal Pure-State Pair on `Fin 2` -/

/-- Pure state vector `|0⟩ = (1, 0)` on `Fin 2`. -/
def tier0Vec0 : Fin 2 → ℂ := ![1, 0]

/-- Pure state vector `|+⟩ = (1/√2, 1/√2)` on `Fin 2`. -/
def tier0VecPlus : Fin 2 → ℂ :=
  ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]

lemma tier0Vec0_norm : star tier0Vec0 ⬝ᵥ tier0Vec0 = 1 := by
  simp [tier0Vec0, Fin.sum_univ_two, dotProduct]

lemma tier0VecPlus_norm : star tier0VecPlus ⬝ᵥ tier0VecPlus = 1 := by
  simp only [tier0VecPlus, Fin.sum_univ_two, dotProduct, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, RCLike.star_def, Complex.conj_ofReal]
  norm_cast
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- Explicit `s = 0` binary quantum experiment `(|0⟩⟨0|, |+⟩⟨+|)` on `Fin 2`. -/
def tier0PureExperiment : BinaryExperiment (Fin 2) where
  state0 := vecProj tier0Vec0
  state1 := vecProj tier0VecPlus
  h0 := vecProj_isQuantumState (by
    have h := congr_arg Complex.re tier0Vec0_norm
    rw [star_dotProduct_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.one_re] at h
    exact h)
  h1 := vecProj_isQuantumState (by
    have h := congr_arg Complex.re tier0VecPlus_norm
    rw [star_dotProduct_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.one_re] at h
    exact h)

/-- **Tier `s = 0` Explicit Matrix Realization Theorem**:
`tier0PureExperiment` has disjoint supports, is non-orthogonal, has constant spectral function
`g(u, v) = log 2` across `[0, 1]^2` (constant zero gradient `∇g ≡ (0, 0)`), and its envelope
`U(x, y) = log 2` on `x, y ≥ 0` is generated by the singleton `{(0, 0)}`. -/
theorem tier0PureExperiment_properties :
    tier0PureExperiment.DisjointSupport ∧
    tier0PureExperiment.NonOrthogonal ∧
    (∀ w : ℝ × ℝ, w.1 ∈ Set.Icc (0 : ℝ) 1 → w.2 ∈ Set.Icc (0 : ℝ) 1 →
      experimentSpectralFn tier0PureExperiment w = Real.log 2) ∧
    GeneratesEnvelopeOnBox (experimentEnvelope tier0PureExperiment)
      (minPosNegLog tier0PureExperiment.state0 tier0PureExperiment.h0.1)
      (minPosNegLog tier0PureExperiment.state1 tier0PureExperiment.h1.1)
      {(0, 0)} := by
  have hdisj : tier0PureExperiment.DisjointSupport := by
    rw [BinaryExperiment.DisjointSupport, Submodule.eq_bot_iff]
    intro x ⟨⟨w0, hw0⟩, ⟨w1, hw1⟩⟩
    change vecProj tier0Vec0 *ᵥ w0 = x at hw0
    change vecProj tier0VecPlus *ᵥ w1 = x at hw1
    have hx1_zero : x 1 = 0 := by
      rw [← hw0]; simp [Matrix.mulVec, dotProduct, vecProj_apply, tier0Vec0, Fin.sum_univ_two]
    have hx0_eq_x1 : x 0 = x 1 := by
      rw [← hw1]; simp [Matrix.mulVec, dotProduct, vecProj_apply, tier0VecPlus, Fin.sum_univ_two]
    ext i; fin_cases i <;> simp [hx0_eq_x1, hx1_zero]
  have hnon : tier0PureExperiment.NonOrthogonal := by
    rw [BinaryExperiment.NonOrthogonal]
    have htr : (tier0PureExperiment.state0 * tier0PureExperiment.state1).trace =
        ((1 / 2 : ℝ) : ℂ) := by
      simp only [tier0PureExperiment, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecProj_apply,
        tier0Vec0, tier0VecPlus, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.star_def, Complex.conj_ofReal, map_one, map_zero, mul_one, mul_zero,
        zero_mul, add_zero]
      norm_cast
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [htr]; push_cast; norm_num
  have hg_const : ∀ w : ℝ × ℝ, w.1 ∈ Set.Icc (0 : ℝ) 1 → w.2 ∈ Set.Icc (0 : ℝ) 1 →
      experimentSpectralFn tier0PureExperiment w = Real.log 2 := by
    intro w hw1 hw2
    have hMM : (vecProj tier0Vec0 * vecProj tier0VecPlus) *
        (vecProj tier0Vec0 * vecProj tier0VecPlus)ᴴ =
        ((1 / 2 : ℝ) : ℂ) • vecProj tier0Vec0 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        vecProj_apply, tier0Vec0, tier0VecPlus, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.star_def, Complex.conj_ofReal, map_one, map_zero]
      have hsq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = (1 / 2 : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_one, map_zero, mul_one, one_mul, mul_zero, zero_mul, add_zero]
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.conj_ofReal]
      exact congr_arg Complex.ofReal (by rw [hsq]; ring)
    obtain ⟨hop, hsch⟩ := opNormSq_and_schattenSum_of_mul_conjTranspose_eq_vecProj
      (vecProj tier0Vec0 * vecProj tier0VecPlus) tier0Vec0_norm (by norm_num) hMM
    unfold experimentSpectralFn tier0PureExperiment
    dsimp only
    rw [supportProj_vecProj tier0Vec0_norm, supportProj_vecProj tier0VecPlus_norm,
      psdRpow_vecProj tier0Vec0_norm, psdRpow_vecProj tier0VecPlus_norm]
    split_ifs with huv0
    · rw [hop, one_div, Real.log_inv, neg_neg]
    · have huv_pos : 0 < w.1 + w.2 := not_le.mp huv0
      have hr_pos : 0 < 2 / (w.1 + w.2) := div_pos two_pos huv_pos
      rw [hsch _ hr_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.log_rpow (by norm_num : (0 : ℝ) < 1 / 2)]
      have hcancel : -(w.1 + w.2) * (1 / 2 * (2 / (w.1 + w.2)) * Real.log (1 / 2)) =
          -Real.log (1 / 2) := by field_simp [huv_pos.ne']
      rw [hcancel, one_div, Real.log_inv, neg_neg]
  refine ⟨hdisj, hnon, hg_const, ?_⟩
  intro x hx y hy
  refine ⟨(0, 0), Set.mem_singleton _, ?_⟩
  dsimp only
  rw [zero_sub, zero_sub, posPart_eq_zero_of_nonpos (neg_nonpos.mpr hx.1),
    posPart_eq_zero_of_nonpos (neg_nonpos.mpr hy.1), add_zero, add_zero,
    experimentEnvelope_zero_zero hnon, hg_const (1, 1) ⟨zero_le_one, le_refl 1⟩ ⟨zero_le_one, le_refl 1⟩]
  have hle : experimentEnvelope tier0PureExperiment x y ≤ Real.log 2 := by
    rw [experimentEnvelope, jointExponentEnvelope_le_iff (experimentSpectralFn_bddAbove hnon)]
    intro w hw1 hw2
    rw [hg_const w hw1 hw2]
    nlinarith [hw1.1, hw2.1, hx.1, hy.1]
  have hge : Real.log 2 ≤ experimentEnvelope tier0PureExperiment x y := by
    rw [← hg_const (0, 0) ⟨le_refl 0, zero_le_one⟩ ⟨le_refl 0, zero_le_one⟩]
    exact jointExponentEnvelope_ge_at_zero (experimentSpectralFn_bddAbove hnon) x y
  linarith

/-! ### Explicit Realization 2 (`s = 1`): Pure vs. Rank-2 Diagonal State on `Fin 3` -/

/-- Uniform unit vector `ψ = (1/√3, 1/√3, 1/√3)` on `Fin 3`. -/
def tier1Psi : Fin 3 → ℂ :=
  fun _ => ((1 / Real.sqrt 3 : ℝ) : ℂ)

lemma tier1Psi_norm : star tier1Psi ⬝ᵥ tier1Psi = 1 := by
  simp only [tier1Psi, Fin.sum_univ_three, dotProduct, Pi.star_apply, RCLike.star_def,
    Complex.conj_ofReal]
  norm_cast
  have hsq : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = (1 / 3 : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

/-- Rank-2 diagonal eigenvalue profile `(2/3, 1/3, 0)` on `Fin 3`. -/
def tier1DiagProfile : Fin 3 → ℝ := ![2 / 3, 1 / 3, 0]

lemma tier1DiagProfile_nonneg (i : Fin 3) : 0 ≤ tier1DiagProfile i := by
  fin_cases i <;> simp [tier1DiagProfile] <;> norm_num

lemma tier1Diag_posSemidef :
    (diagonal (fun i : Fin 3 => (tier1DiagProfile i : ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact_mod_cast tier1DiagProfile_nonneg i

/-- Explicit `s = 1` binary quantum experiment `(|ψ⟩⟨ψ|, diag(2/3, 1/3, 0))` on `Fin 3`. -/
def tier1PureMixedExperiment : BinaryExperiment (Fin 3) where
  state0 := vecProj tier1Psi
  state1 := diagonal (fun i => (tier1DiagProfile i : ℂ))
  h0 := vecProj_isQuantumState (by
    have h := congr_arg Complex.re tier1Psi_norm
    rw [star_dotProduct_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.one_re] at h
    exact h)
  h1 := ⟨tier1Diag_posSemidef, by
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Fin.sum_univ_three,
      tier1DiagProfile, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    norm_cast; norm_num⟩

/-- Exact 1D spectral profile `h(v) = (1 + v) log 3 - log(2^v + 1)` of `tier1PureMixedExperiment`. -/
def tier1Spectral1D (v : ℝ) : ℝ :=
  (1 + v) * Real.log 3 - Real.log ((2 : ℝ) ^ v + 1)

/-- Exact derivative `h'(v) = log 3 - (2^v / (2^v + 1)) log 2` of `tier1Spectral1D`. -/
def tier1Grad1D (v : ℝ) : ℝ :=
  Real.log 3 - ((2 : ℝ) ^ v / ((2 : ℝ) ^ v + 1)) * Real.log 2

lemma tier1Spectral1D_eq_neg_log (v : ℝ) :
    tier1Spectral1D v = -Real.log (((2 / 3 : ℝ) ^ v + (1 / 3 : ℝ) ^ v) / 3) := by
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ v := Real.rpow_pos_of_pos two_pos v
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ v := Real.rpow_pos_of_pos (by norm_num) v
  have hfrac : ((2 / 3 : ℝ) ^ v + (1 / 3 : ℝ) ^ v) / 3 =
      ((2 : ℝ) ^ v + 1) / ((3 : ℝ) ^ (1 + v)) := by
    rw [Real.div_rpow (by norm_num) (by norm_num) v,
      Real.div_rpow (by norm_num) (by norm_num) v, Real.one_rpow,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3) 1 v, Real.rpow_one]
    field_simp [h3_pos.ne']
  rw [hfrac, Real.log_div (by linarith) (Real.rpow_pos_of_pos (by norm_num) (1 + v)).ne',
    Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
  unfold tier1Spectral1D
  ring

lemma tier1Spectral1D_concave_tangent (v w : ℝ) :
    tier1Spectral1D w ≤ tier1Spectral1D v + tier1Grad1D v * (w - v) := by
  unfold tier1Spectral1D tier1Grad1D
  have h2v_pos : (0 : ℝ) < (2 : ℝ) ^ v := Real.rpow_pos_of_pos two_pos v
  have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w := Real.rpow_pos_of_pos two_pos w
  let p := (2 : ℝ) ^ v / ((2 : ℝ) ^ v + 1)
  let t := (w - v) * Real.log 2
  have hratio : ((2 : ℝ) ^ w + 1) / ((2 : ℝ) ^ v + 1) = p * Real.exp t + (1 - p) := by
    have h2w_eq : (2 : ℝ) ^ w = (2 : ℝ) ^ v * Real.exp t := by
      dsimp only [t]
      rw [mul_comm (w - v) (Real.log 2), ← Real.rpow_def_of_pos two_pos (w - v),
        ← Real.rpow_add two_pos]
      congr 1; ring
    dsimp only [p]
    rw [h2w_eq]
    field_simp [(by linarith : (2 : ℝ) ^ v + 1 ≠ 0)]
    ring
  have hp_pos : 0 < p := div_pos h2v_pos (by linarith)
  have h1p_pos : 0 < 1 - p := by
    dsimp only [p]
    rw [one_sub_div (by linarith), add_sub_cancel_left]
    exact div_pos zero_lt_one (by linarith)
  have hexp_jensen : Real.exp (p * t) ≤ p * Real.exp t + (1 - p) := by
    have h1 := Real.add_one_le_exp ((1 - p) * t)
    have h2 := Real.add_one_le_exp (-p * t)
    have hcomb : 1 ≤ p * Real.exp ((1 - p) * t) + (1 - p) * Real.exp (-p * t) := by
      nlinarith
    have hmult := mul_le_mul_of_nonneg_right hcomb (le_of_lt (Real.exp_pos (p * t)))
    rw [one_mul, add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add] at hmult
    have he1 : (1 - p) * t + p * t = t := by ring
    have he2 : -p * t + p * t = 0 := by ring
    rw [he1, he2, Real.exp_zero, mul_one] at hmult
    exact hmult
  have hlog_le : p * t ≤ Real.log (((2 : ℝ) ^ w + 1) / ((2 : ℝ) ^ v + 1)) := by
    rw [hratio, ← Real.log_exp (p * t)]
    exact Real.log_le_log (Real.exp_pos _) hexp_jensen
  rw [Real.log_div (by linarith) (by linarith)] at hlog_le
  dsimp only [p, t] at hlog_le
  nlinarith

lemma tier1Grad1D_pos (v : ℝ) : 0 < tier1Grad1D v := by
  unfold tier1Grad1D
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ v := Real.rpow_pos_of_pos two_pos v
  have hfrac_lt1 : (2 : ℝ) ^ v / ((2 : ℝ) ^ v + 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt_log3 : Real.log 2 < Real.log 3 :=
    Real.log_lt_log two_pos (by norm_num)
  nlinarith

lemma tier1Grad1D_strictAnti : StrictAnti tier1Grad1D := by
  intro v₁ v₂ hlt
  unfold tier1Grad1D
  have h2_lt : (2 : ℝ) ^ v₁ < (2 : ℝ) ^ v₂ := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt
  have hp1 : (0 : ℝ) < (2 : ℝ) ^ v₁ + 1 := by linarith [Real.rpow_pos_of_pos two_pos v₁]
  have hp2 : (0 : ℝ) < (2 : ℝ) ^ v₂ + 1 := by linarith [Real.rpow_pos_of_pos two_pos v₂]
  have hfrac_lt : (2 : ℝ) ^ v₁ / ((2 : ℝ) ^ v₁ + 1) < (2 : ℝ) ^ v₂ / ((2 : ℝ) ^ v₂ + 1) := by
    rw [div_lt_div_iff₀ hp1 hp2]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

lemma tier1Grad1D_continuous : Continuous tier1Grad1D := by
  unfold tier1Grad1D
  have h2_cont : Continuous (fun v : ℝ => (2 : ℝ) ^ v) :=
    Continuous.rpow continuous_const continuous_id (fun _ => Or.inl (by norm_num))
  have hden_cont : Continuous (fun v : ℝ => (2 : ℝ) ^ v + 1) :=
    h2_cont.add continuous_const
  refine continuous_const.sub ((h2_cont.div hden_cont ?_).mul continuous_const)
  intro v; linarith [Real.rpow_pos_of_pos two_pos v]

/-- **Tier `s = 1` Explicit Matrix Realization Theorem**:
`tier1PureMixedExperiment` on `Fin 3`:
1. Has disjoint supports (`DisjointSupport`) and is non-orthogonal (`NonOrthogonal`);
2. Satisfies `experimentSpectralFn tier1PureMixedExperiment (u, v) = tier1Spectral1D v`
   for all `(u, v) ∈ [0, 1]^2`;
3. On `W₀ = [1/4, 3/4]^2`, its gradient `grad(u, v) = (0, tier1Grad1D v)` satisfies
   `U(grad w) = g(w) - w · grad(w)` and its second coordinate covers the non-degenerate interval
   `[tier1Grad1D (3/4), tier1Grad1D (1/4)]` of strictly positive length
   `η = tier1Grad1D (1/4) - tier1Grad1D (3/4) > 0`. -/
theorem tier1PureMixedExperiment_properties :
    tier1PureMixedExperiment.DisjointSupport ∧
    tier1PureMixedExperiment.NonOrthogonal ∧
    (∀ w : ℝ × ℝ, w.1 ∈ Set.Icc (0 : ℝ) 1 → w.2 ∈ Set.Icc (0 : ℝ) 1 →
      experimentSpectralFn tier1PureMixedExperiment w = tier1Spectral1D w.2) ∧
    0 < tier1Grad1D (1 / 4) - tier1Grad1D (3 / 4) ∧
    (∀ w ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4),
      0 ≤ (0 : ℝ) ∧ 0 ≤ tier1Grad1D w.2 ∧
      experimentEnvelope tier1PureMixedExperiment 0 (tier1Grad1D w.2) =
        experimentSpectralFn tier1PureMixedExperiment w -
          w.1 * 0 - w.2 * tier1Grad1D w.2) ∧
    (∀ t ∈ Set.Icc (tier1Grad1D (3 / 4)) (tier1Grad1D (1 / 4)),
      ∃ w ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4),
        tier1Grad1D w.2 = t) := by
  have hdisj : tier1PureMixedExperiment.DisjointSupport := by
    rw [BinaryExperiment.DisjointSupport, Submodule.eq_bot_iff]
    intro x ⟨⟨w0, hw0⟩, ⟨w1, hw1⟩⟩
    change vecProj tier1Psi *ᵥ w0 = x at hw0
    change diagonal (fun i => (tier1DiagProfile i : ℂ)) *ᵥ w1 = x at hw1
    have hx_const : ∀ i : Fin 3, x i = x 2 := by
      intro i
      rw [← hw0]
      simp only [Matrix.mulVec, dotProduct, vecProj_apply, tier1Psi]
    have hx2_zero : x 2 = 0 := by
      rw [← hw1]
      simp [Matrix.mulVec, dotProduct, tier1DiagProfile, Fin.sum_univ_three]
    ext i; rw [hx_const i, hx2_zero]; rfl
  have hnon : tier1PureMixedExperiment.NonOrthogonal := by
    rw [BinaryExperiment.NonOrthogonal]
    have htr : (tier1PureMixedExperiment.state0 * tier1PureMixedExperiment.state1).trace =
        ((1 / 3 : ℝ) : ℂ) := by
      simp only [tier1PureMixedExperiment, Matrix.trace, Matrix.diag,
        Matrix.mul_diagonal, vecProj_apply, tier1Psi, tier1DiagProfile, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, RCLike.star_def, Complex.conj_ofReal]
      have hsq : (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) = (1 / 3 : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      exact_mod_cast (by nlinarith [hsq] :
        (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) * (2 / 3 : ℝ) +
        (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) * (1 / 3 : ℝ) +
        (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) * (0 : ℝ) = (1 / 3 : ℝ))
    rw [htr]; push_cast; norm_num
  have hg_eval : ∀ w : ℝ × ℝ, w.1 ∈ Set.Icc (0 : ℝ) 1 → w.2 ∈ Set.Icc (0 : ℝ) 1 →
      experimentSpectralFn tier1PureMixedExperiment w = tier1Spectral1D w.2 := by
    intro w _hw1 _hw2
    let dv : ℝ → Fin 3 → ℝ := fun s i =>
      if 0 < tier1DiagProfile i then (tier1DiagProfile i) ^ s else 0
    have hdv_0 : ∀ s : ℝ, dv s 0 = (2 / 3 : ℝ) ^ s := by
      intro s; simp [dv, tier1DiagProfile]
    have hdv_1 : ∀ s : ℝ, dv s 1 = (1 / 3 : ℝ) ^ s := by
      intro s; simp [dv, tier1DiagProfile]
    have hdv_2 : ∀ s : ℝ, dv s 2 = 0 := by
      intro s; simp [dv, tier1DiagProfile]
    have hstate0_rpow : ∀ s : ℝ, psdRpow tier1PureMixedExperiment.state0
        tier1PureMixedExperiment.h0.1 s = vecProj tier1Psi :=
      fun s => psdRpow_vecProj tier1Psi_norm s
    have hstate0_supp : supportProj tier1PureMixedExperiment.state0
        tier1PureMixedExperiment.h0.1 = vecProj tier1Psi :=
      supportProj_vecProj tier1Psi_norm
    have hstate1_rpow : ∀ s : ℝ, psdRpow tier1PureMixedExperiment.state1
        tier1PureMixedExperiment.h1.1 s = diagonal (fun i => (dv s i : ℂ)) :=
      fun s => psdRpow_diagonal_nonneg tier1DiagProfile tier1DiagProfile_nonneg
        tier1Diag_posSemidef s
    have hstate1_supp : supportProj tier1PureMixedExperiment.state1
        tier1PureMixedExperiment.h1.1 = diagonal (fun i => (dv 0 i : ℂ)) := by
      rw [← psdRpow_zero_eq_supportProj, hstate1_rpow 0]
    let μv : ℝ := ((2 / 3 : ℝ) ^ w.2 + (1 / 3 : ℝ) ^ w.2) / 3
    have hμv_pos : 0 < μv := by dsimp only [μv]; positivity
    have hMM_v : (vecProj tier1Psi * diagonal (fun i => (dv (w.2 / 2) i : ℂ))) *
        (vecProj tier1Psi * diagonal (fun i => (dv (w.2 / 2) i : ℂ)))ᴴ =
        (μv : ℂ) • vecProj tier1Psi := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply, vecProj_apply, tier1Psi, Fin.sum_univ_three, RCLike.star_def,
        Complex.conj_ofReal, hdv_0, hdv_1, hdv_2]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add,
        Complex.ofReal_zero, map_zero]
      have hsq3 : (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) = (1 / 3 : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hr0 : (2 / 3 : ℝ) ^ (w.2 / 2) * (2 / 3 : ℝ) ^ (w.2 / 2) = (2 / 3 : ℝ) ^ w.2 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2 / 3), add_halves]
      have hr1 : (1 / 3 : ℝ) ^ (w.2 / 2) * (1 / 3 : ℝ) ^ (w.2 / 2) = (1 / 3 : ℝ) ^ w.2 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 3), add_halves]
      dsimp only [μv]
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_div,
        ← Complex.ofReal_ofNat, Complex.conj_ofReal]
      congr 1
      rw [hsq3]
      have h9 : ∀ x : ℝ, (1 / 3 : ℝ) * x * ((1 / 3 : ℝ) * x) = (x * x) / 9 := fun x => by ring
      rw [h9, h9, hr0, hr1]
      ring
    unfold experimentSpectralFn
    rw [hstate0_supp, hstate0_rpow, hstate1_supp, hstate1_rpow, tier1Spectral1D_eq_neg_log]
    split_ifs with huv0
    · have hw20 : w.2 / 2 = 0 := by linarith [_hw1.1, _hw2.1]
      rw [hw20] at hMM_v
      have hμ0 : μv = ((2 / 3 : ℝ) ^ w.2 + (1 / 3 : ℝ) ^ w.2) / 3 := rfl
      obtain ⟨hop, _⟩ := opNormSq_and_schattenSum_of_mul_conjTranspose_eq_vecProj
        (vecProj tier1Psi * diagonal (fun i => (dv 0 i : ℂ))) tier1Psi_norm (le_of_lt hμv_pos) hMM_v
      rw [hop]
    · have huv_pos : 0 < w.1 + w.2 := not_le.mp huv0
      have hr_pos : 0 < 2 / (w.1 + w.2) := div_pos two_pos huv_pos
      obtain ⟨_, hsch⟩ := opNormSq_and_schattenSum_of_mul_conjTranspose_eq_vecProj
        (vecProj tier1Psi * diagonal (fun i => (dv (w.2 / 2) i : ℂ)))
        tier1Psi_norm (le_of_lt hμv_pos) hMM_v
      rw [hsch _ hr_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hμv_pos),
        Real.log_rpow hμv_pos]
      dsimp only [μv]
      field_simp [huv_pos.ne']
  have hη_pos : 0 < tier1Grad1D (1 / 4) - tier1Grad1D (3 / 4) :=
    sub_pos.mpr (tier1Grad1D_strictAnti (by norm_num : (1 / 4 : ℝ) < 3 / 4))
  refine ⟨hdisj, hnon, hg_eval, hη_pos, ?_, ?_⟩
  · intro w ⟨hw1, hw2⟩
    have hw1_01 : w.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hw1.1], by linarith [hw1.2]⟩
    have hw2_01 : w.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hw2.1], by linarith [hw2.2]⟩
    refine ⟨le_refl 0, le_of_lt (tier1Grad1D_pos w.2), ?_⟩
    apply le_antisymm
    · rw [experimentEnvelope, jointExponentEnvelope_le_iff (experimentSpectralFn_bddAbove hnon)]
      intro w' hw'1 hw'2
      rw [hg_eval w' hw'1 hw'2, hg_eval w hw1_01 hw2_01]
      have htan := tier1Spectral1D_concave_tangent w.2 w'.2
      linarith
    · have hmem := le_jointExponentEnvelope_of_mem (experimentSpectralFn_bddAbove hnon)
        hw1_01 hw2_01 0 (tier1Grad1D w.2)
      exact hmem
  · intro t ht
    obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
      tier1Grad1D_continuous.continuousOn ht
    exact ⟨(1 / 2, v), ⟨⟨by norm_num, by norm_num⟩, hv_mem⟩, hv_eq⟩

/-! ### Explicit Realization 3 (`s = 2`): Swapped Tensor-Product Experiment on `Fin 3 × Fin 3` -/

private lemma kronecker_conjTranspose {m₁ n₁ m₂ n₂ : Type*}
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) :
    (Matrix.kroneckerMap (· * ·) A B)ᴴ = Matrix.kroneckerMap (· * ·) Aᴴ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']

private lemma kronecker_mul_kronecker {l₁ m₁ n₁ l₂ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype m₂]
    (A : Matrix l₁ m₁ ℂ) (B : Matrix l₂ m₂ ℂ)
    (C : Matrix m₁ n₁ ℂ) (D : Matrix m₂ n₂ ℂ) :
    Matrix.kroneckerMap (· * ·) A B * Matrix.kroneckerMap (· * ·) C D =
      Matrix.kroneckerMap (· * ·) (A * C) (B * D) :=
  (Matrix.mul_kronecker_mul A C B D).symm

private lemma kronecker_one_one {n₁ n₂ : Type*} [DecidableEq n₁] [DecidableEq n₂] :
    Matrix.kroneckerMap (· * ·) (1 : Matrix n₁ n₁ ℂ) (1 : Matrix n₂ n₂ ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h1, h2]

/-- Explicit `s = 2` binary quantum experiment on `Fin 3 × Fin 3`:
`state0 = |ψ⟩⟨ψ| ⊗ diag(2/3, 1/3, 0)` and `state1 = diag(2/3, 1/3, 0) ⊗ |ψ⟩⟨ψ|`. -/
def tier2SwappedProductExperiment : BinaryExperiment (Fin 3 × Fin 3) where
  state0 := Matrix.kroneckerMap (· * ·)
    tier1PureMixedExperiment.state0 tier1PureMixedExperiment.state1
  state1 := Matrix.kroneckerMap (· * ·)
    tier1PureMixedExperiment.state1 tier1PureMixedExperiment.state0
  h0 := by
    let S₀ := CFC.sqrt tier1PureMixedExperiment.state0
    let S₁ := CFC.sqrt tier1PureMixedExperiment.state1
    have h0_herm := (Matrix.nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg tier1PureMixedExperiment.state0)).isHermitian
    have h1_herm := (Matrix.nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg tier1PureMixedExperiment.state1)).isHermitian
    have hS00 : S₀ᴴ * S₀ = tier1PureMixedExperiment.state0 := by
      rw [h0_herm.eq]
      exact CFC.sqrt_mul_sqrt_self _ tier1PureMixedExperiment.h0.1.nonneg
    have hS11 : S₁ᴴ * S₁ = tier1PureMixedExperiment.state1 := by
      rw [h1_herm.eq]
      exact CFC.sqrt_mul_sqrt_self _ tier1PureMixedExperiment.h1.1.nonneg
    refine ⟨?_, ?_⟩
    · have hfac : Matrix.kroneckerMap (· * ·)
          tier1PureMixedExperiment.state0 tier1PureMixedExperiment.state1 =
          (Matrix.kroneckerMap (· * ·) S₀ S₁)ᴴ * Matrix.kroneckerMap (· * ·) S₀ S₁ := by
        rw [kronecker_conjTranspose, kronecker_mul_kronecker, hS00, hS11]
      rw [hfac]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    · rw [Matrix.trace_kronecker, tier1PureMixedExperiment.h0.2,
        tier1PureMixedExperiment.h1.2, one_mul]
  h1 := by
    let S₀ := CFC.sqrt tier1PureMixedExperiment.state0
    let S₁ := CFC.sqrt tier1PureMixedExperiment.state1
    have h0_herm := (Matrix.nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg tier1PureMixedExperiment.state0)).isHermitian
    have h1_herm := (Matrix.nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg tier1PureMixedExperiment.state1)).isHermitian
    have hS00 : S₀ᴴ * S₀ = tier1PureMixedExperiment.state0 := by
      rw [h0_herm.eq]
      exact CFC.sqrt_mul_sqrt_self _ tier1PureMixedExperiment.h0.1.nonneg
    have hS11 : S₁ᴴ * S₁ = tier1PureMixedExperiment.state1 := by
      rw [h1_herm.eq]
      exact CFC.sqrt_mul_sqrt_self _ tier1PureMixedExperiment.h1.1.nonneg
    refine ⟨?_, ?_⟩
    · have hfac : Matrix.kroneckerMap (· * ·)
          tier1PureMixedExperiment.state1 tier1PureMixedExperiment.state0 =
          (Matrix.kroneckerMap (· * ·) S₁ S₀)ᴴ * Matrix.kroneckerMap (· * ·) S₁ S₀ := by
        rw [kronecker_conjTranspose, kronecker_mul_kronecker, hS11, hS00]
      rw [hfac]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    · rw [Matrix.trace_kronecker, tier1PureMixedExperiment.h1.2,
        tier1PureMixedExperiment.h0.2, one_mul]

private lemma unitary_kronecker_mem {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    {U₁ : Matrix idx₁ idx₁ ℂ} {U₂ : Matrix idx₂ idx₂ ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup idx₁ ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup idx₂ ℂ) :
    Matrix.kroneckerMap (· * ·) U₁ U₂ ∈ Matrix.unitaryGroup (idx₁ × idx₂) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (Matrix.kroneckerMap (· * ·) U₁ U₂)ᴴ * Matrix.kroneckerMap (· * ·) U₁ U₂ = 1
  have h1 : U₁ᴴ * U₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp hU₁
  have h2 : U₂ᴴ * U₂ = 1 := Matrix.mem_unitaryGroup_iff'.mp hU₂
  rw [kronecker_conjTranspose, kronecker_mul_kronecker, h1, h2, kronecker_one_one]

/-- **Tier `s = 2` Explicit Matrix Realization Theorem**:
`tier2SwappedProductExperiment` on `Fin 3 × Fin 3`:
1. Has disjoint supports (`DisjointSupport`) and is non-orthogonal (`NonOrthogonal`);
2. Satisfies `experimentSpectralFn tier2SwappedProductExperiment (u, v) = tier1Spectral1D u + tier1Spectral1D v`
   for all `(u, v) ∈ [0, 1]^2`;
3. On `W₀ = [1/4, 3/4]^2`, its gradient `grad(u, v) = (tier1Grad1D u, tier1Grad1D v)` satisfies
   `U(grad w) = g(w) - w · grad(w)` and `grad(W₀)` contains the 2D axis-aligned square
   `[x₀, x₀ + η] × [x₀, x₀ + η]` with `x₀ = tier1Grad1D (3/4)` and strictly positive side
   `η = tier1Grad1D (1/4) - tier1Grad1D (3/4) > 0`. -/
theorem tier2SwappedProductExperiment_properties :
    tier2SwappedProductExperiment.DisjointSupport ∧
    tier2SwappedProductExperiment.NonOrthogonal ∧
    (∀ w : ℝ × ℝ, w.1 ∈ Set.Icc (0 : ℝ) 1 → w.2 ∈ Set.Icc (0 : ℝ) 1 →
      experimentSpectralFn tier2SwappedProductExperiment w =
        tier1Spectral1D w.1 + tier1Spectral1D w.2) ∧
    0 < tier1Grad1D (1 / 4) - tier1Grad1D (3 / 4) ∧
    (∀ w ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4),
      0 ≤ tier1Grad1D w.1 ∧ 0 ≤ tier1Grad1D w.2 ∧
      experimentEnvelope tier2SwappedProductExperiment (tier1Grad1D w.1) (tier1Grad1D w.2) =
        experimentSpectralFn tier2SwappedProductExperiment w -
          w.1 * tier1Grad1D w.1 - w.2 * tier1Grad1D w.2) ∧
    (Set.Icc (tier1Grad1D (3 / 4)) (tier1Grad1D (1 / 4)) ×ˢ
      Set.Icc (tier1Grad1D (3 / 4)) (tier1Grad1D (1 / 4)) ⊆
      (fun w : ℝ × ℝ => (tier1Grad1D w.1, tier1Grad1D w.2)) ''
        (Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4))) := by
  have hdisj : tier2SwappedProductExperiment.DisjointSupport := by
    rw [BinaryExperiment.DisjointSupport, Submodule.eq_bot_iff]
    intro x ⟨⟨w0, hw0⟩, ⟨w1, hw1⟩⟩
    change tier2SwappedProductExperiment.state0 *ᵥ w0 = x at hw0
    change tier2SwappedProductExperiment.state1 *ᵥ w1 = x at hw1
    have hx_fst_const : ∀ i j : Fin 3, x (i, j) = x (2, j) := by
      intro i j
      rw [← hw0]
      simp only [tier2SwappedProductExperiment, tier1PureMixedExperiment,
        Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, vecProj_apply, tier1Psi]
    have hx_2j_zero : ∀ j : Fin 3, x (2, j) = 0 := by
      intro j
      rw [← hw1]
      simp only [tier2SwappedProductExperiment, tier1PureMixedExperiment,
        Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
      refine Finset.sum_eq_zero fun pq _ => ?_
      by_cases h2 : (2 : Fin 3) = pq.1
      · rw [← h2]; simp [tier1DiagProfile]
      · simp [h2]
    ext ⟨i, j⟩
    rw [hx_fst_const i j, hx_2j_zero j]; rfl
  have hnon : tier2SwappedProductExperiment.NonOrthogonal := by
    rw [BinaryExperiment.NonOrthogonal]
    have htr : (tier2SwappedProductExperiment.state0 *
        tier2SwappedProductExperiment.state1).trace = ((1 / 9 : ℝ) : ℂ) := by
      dsimp only [tier2SwappedProductExperiment]
      rw [kronecker_mul_kronecker, Matrix.trace_kronecker]
      have h1 : (tier1PureMixedExperiment.state0 * tier1PureMixedExperiment.state1).trace =
          ((1 / 3 : ℝ) : ℂ) := by
        simp only [tier1PureMixedExperiment, Matrix.trace, Matrix.diag, Matrix.mul_diagonal,
          vecProj_apply, tier1Psi, tier1DiagProfile, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          RCLike.star_def, Complex.conj_ofReal]
        have hsq : (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) = (1 / 3 : ℝ) := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        exact_mod_cast (by nlinarith [hsq] :
          (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) * (2 / 3 : ℝ) +
          (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) * (1 / 3 : ℝ) +
          (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) * (0 : ℝ) = (1 / 3 : ℝ))
      have h2 : (tier1PureMixedExperiment.state1 * tier1PureMixedExperiment.state0).trace =
          ((1 / 3 : ℝ) : ℂ) := by
        rw [Matrix.trace_mul_comm, h1]
      rw [h1, h2]; push_cast; norm_num
    rw [htr]; push_cast; norm_num
  -- Spectral function `g(u, v) = tier1Spectral1D u + tier1Spectral1D v`:
  have hg_eval : ∀ w : ℝ × ℝ, w.1 ∈ Set.Icc (0 : ℝ) 1 → w.2 ∈ Set.Icc (0 : ℝ) 1 →
      experimentSpectralFn tier2SwappedProductExperiment w =
        tier1Spectral1D w.1 + tier1Spectral1D w.2 := by
    intro w hw1 hw2
    obtain ⟨Uψ, hUψ_mem, hUψ_spec⟩ := exists_unitary_diag_vecProj (0 : Fin 3) tier1Psi_norm
    let d1 : Fin 3 → ℝ := tier1DiagProfile
    let U₀ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
      Matrix.kroneckerMap (· * ·) Uψ (1 : Matrix (Fin 3) (Fin 3) ℂ)
    let U₁ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 3) (Fin 3) ℂ) Uψ
    have hU₀_mem : U₀ ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ :=
      unitary_kronecker_mem hUψ_mem (Submonoid.one_mem _)
    have hU₁_mem : U₁ ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ :=
      unitary_kronecker_mem (Submonoid.one_mem _) hUψ_mem
    have hdiag_kron0 : diagonal (fun i : Fin 3 => if i = 0 then (1 : ℂ) else 0) ⊗ₖ
        diagonal (fun j : Fin 3 => (d1 j : ℂ)) =
        diagonal (fun p : Fin 3 × Fin 3 =>
          (((if p.1 = 0 then (1 : ℝ) else 0) * d1 p.2 : ℝ) : ℂ)) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases h : (i₁, j₁) = (i₂, j₂)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp only [Matrix.diagonal_apply_eq, Matrix.kroneckerMap_apply]
        by_cases hi : i₁ = 0 <;> simp [hi]
      · simp only [Matrix.diagonal_apply_ne _ h, Matrix.kroneckerMap_apply]
        by_cases hi : i₁ = i₂
        · subst hi
          have hj : j₁ ≠ j₂ := fun hj => h (Prod.ext rfl hj)
          simp [hj]
        · simp [hi]
    have hdiag_kron1 : diagonal (fun i : Fin 3 => (d1 i : ℂ)) ⊗ₖ
        diagonal (fun j : Fin 3 => if j = 0 then (1 : ℂ) else 0) =
        diagonal (fun p : Fin 3 × Fin 3 =>
          ((d1 p.1 * (if p.2 = 0 then (1 : ℝ) else 0) : ℝ) : ℂ)) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases h : (i₁, j₁) = (i₂, j₂)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp only [Matrix.diagonal_apply_eq, Matrix.kroneckerMap_apply]
        by_cases hj : j₁ = 0 <;> simp [hj]
      · simp only [Matrix.diagonal_apply_ne _ h, Matrix.kroneckerMap_apply]
        by_cases hi : i₁ = i₂
        · subst hi
          have hj : j₁ ≠ j₂ := fun hj => h (Prod.ext rfl hj)
          simp [hj]
        · simp [hi]
    have hst0_spec : tier2SwappedProductExperiment.state0 =
        U₀ * diagonal (fun p : Fin 3 × Fin 3 =>
          (((if p.1 = 0 then (1 : ℝ) else 0) * d1 p.2 : ℝ) : ℂ)) * U₀ᴴ := by
      dsimp only [tier2SwappedProductExperiment, tier1PureMixedExperiment, U₀, d1]
      rw [← hdiag_kron0, kronecker_conjTranspose, kronecker_mul_kronecker, kronecker_mul_kronecker,
        ← hUψ_spec, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have hst1_spec : tier2SwappedProductExperiment.state1 =
        U₁ * diagonal (fun p : Fin 3 × Fin 3 =>
          ((d1 p.1 * (if p.2 = 0 then (1 : ℝ) else 0) : ℝ) : ℂ)) * U₁ᴴ := by
      dsimp only [tier2SwappedProductExperiment, tier1PureMixedExperiment, U₁, d1]
      rw [← hdiag_kron1, kronecker_conjTranspose,
        kronecker_mul_kronecker, kronecker_mul_kronecker, ← hUψ_spec,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    let drpow : ℝ → Fin 3 → ℝ := fun s i => if 0 < d1 i then (d1 i) ^ s else 0
    have hdr_0 : ∀ s : ℝ, drpow s 0 = (2 / 3 : ℝ) ^ s := by
      intro s; simp [drpow, d1, tier1DiagProfile]
    have hdr_1 : ∀ s : ℝ, drpow s 1 = (1 / 3 : ℝ) ^ s := by
      intro s; simp [drpow, d1, tier1DiagProfile]
    have hdr_2 : ∀ s : ℝ, drpow s 2 = 0 := by
      intro s; simp [drpow, d1, tier1DiagProfile]
    have hrpow0 : ∀ s : ℝ, psdRpow tier2SwappedProductExperiment.state0
        tier2SwappedProductExperiment.h0.1 s =
        Matrix.kroneckerMap (· * ·) (vecProj tier1Psi) (diagonal (fun j => (drpow s j : ℂ))) := by
      intro s
      unfold psdRpow
      rw [hermitian_cfc_eq_of_unitary_diag tier2SwappedProductExperiment.h0.1.isHermitian
        hU₀_mem _ hst0_spec]
      have hD_eq : diagonal (fun p : Fin 3 × Fin 3 =>
          ((if 0 < (if p.1 = 0 then (1 : ℝ) else 0) * d1 p.2 then
            ((if p.1 = 0 then (1 : ℝ) else 0) * d1 p.2) ^ s else 0 : ℝ) : ℂ)) =
          diagonal (fun i : Fin 3 => if i = 0 then (1 : ℂ) else 0) ⊗ₖ
            diagonal (fun j : Fin 3 => (drpow s j : ℂ)) := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        by_cases h : (i₁, j₁) = (i₂, j₂)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          simp only [Matrix.diagonal_apply_eq, Matrix.kroneckerMap_apply, drpow]
          by_cases hi : i₁ = 0 <;> by_cases hj : 0 < d1 j₁ <;> simp [hi, hj]
        · simp only [Matrix.diagonal_apply_ne _ h, Matrix.kroneckerMap_apply]
          by_cases hi : i₁ = i₂
          · subst hi
            have hj : j₁ ≠ j₂ := fun hj => h (Prod.ext rfl hj)
            simp [hj]
          · simp [hi]
      change (U₀ * diagonal (fun p : Fin 3 × Fin 3 =>
          ((if 0 < (if p.1 = 0 then (1 : ℝ) else 0) * d1 p.2 then
            ((if p.1 = 0 then (1 : ℝ) else 0) * d1 p.2) ^ s else 0 : ℝ) : ℂ))) * U₀ᴴ = _
      rw [hD_eq]
      dsimp only [U₀]
      rw [kronecker_conjTranspose, kronecker_mul_kronecker,
        kronecker_mul_kronecker, ← hUψ_spec, Matrix.conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one]
    have hrpow1 : ∀ s : ℝ, psdRpow tier2SwappedProductExperiment.state1
        tier2SwappedProductExperiment.h1.1 s =
        Matrix.kroneckerMap (· * ·) (diagonal (fun i => (drpow s i : ℂ))) (vecProj tier1Psi) := by
      intro s
      unfold psdRpow
      rw [hermitian_cfc_eq_of_unitary_diag tier2SwappedProductExperiment.h1.1.isHermitian
        hU₁_mem _ hst1_spec]
      have hD_eq : diagonal (fun p : Fin 3 × Fin 3 =>
          ((if 0 < d1 p.1 * (if p.2 = 0 then (1 : ℝ) else 0) then
            (d1 p.1 * (if p.2 = 0 then (1 : ℝ) else 0)) ^ s else 0 : ℝ) : ℂ)) =
          diagonal (fun i : Fin 3 => (drpow s i : ℂ)) ⊗ₖ
            diagonal (fun j : Fin 3 => if j = 0 then (1 : ℂ) else 0) := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        by_cases h : (i₁, j₁) = (i₂, j₂)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          simp only [Matrix.diagonal_apply_eq, Matrix.kroneckerMap_apply, drpow]
          by_cases hj : j₁ = 0 <;> by_cases hi : 0 < d1 i₁ <;> simp [hi, hj]
        · simp only [Matrix.diagonal_apply_ne _ h, Matrix.kroneckerMap_apply]
          by_cases hi : i₁ = i₂
          · subst hi
            have hj : j₁ ≠ j₂ := fun hj => h (Prod.ext rfl hj)
            simp [hj]
          · simp [hi]
      change (U₁ * diagonal (fun p : Fin 3 × Fin 3 =>
          ((if 0 < d1 p.1 * (if p.2 = 0 then (1 : ℝ) else 0) then
            (d1 p.1 * (if p.2 = 0 then (1 : ℝ) else 0)) ^ s else 0 : ℝ) : ℂ))) * U₁ᴴ = _
      rw [hD_eq]
      dsimp only [U₁]
      rw [kronecker_conjTranspose, kronecker_mul_kronecker,
        kronecker_mul_kronecker, ← hUψ_spec, Matrix.conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one]
    -- Compute `(M_w) * (M_w)ᴴ` as `(μ(u) * μ(v)) • vecProj Φ_u`:
    let μFn : ℝ → ℝ := fun s => ((2 / 3 : ℝ) ^ s + (1 / 3 : ℝ) ^ s) / 3
    have hμ_pos : ∀ s : ℝ, 0 < μFn s := fun s => by dsimp only [μFn]; positivity
    let M_w := psdRpow tier2SwappedProductExperiment.state0 tier2SwappedProductExperiment.h0.1
        (w.1 / 2) *
      psdRpow tier2SwappedProductExperiment.state1 tier2SwappedProductExperiment.h1.1 (w.2 / 2)
    let φ_u : Fin 3 → ℂ := fun j =>
      (((1 / Real.sqrt (μFn w.1)) * drpow (w.1 / 2) j * (1 / Real.sqrt 3) : ℝ) : ℂ)
    let Φ_u : Fin 3 × Fin 3 → ℂ := fun p => tier1Psi p.1 * φ_u p.2
    have hφ_norm : star φ_u ⬝ᵥ φ_u = 1 := by
      simp only [φ_u, Fin.sum_univ_three, dotProduct, Pi.star_apply, RCLike.star_def,
        Complex.conj_ofReal, hdr_0, hdr_1, hdr_2, mul_zero, zero_mul, Complex.ofReal_zero, add_zero]
      have hsq3 : (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) = (1 / 3 : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hsqμ : (1 / Real.sqrt (μFn w.1)) * (1 / Real.sqrt (μFn w.1)) = 1 / μFn w.1 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt (hμ_pos w.1))]
      have hr0 : (2 / 3 : ℝ) ^ (w.1 / 2) * (2 / 3 : ℝ) ^ (w.1 / 2) = (2 / 3 : ℝ) ^ w.1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2 / 3), add_halves]
      have hr1 : (1 / 3 : ℝ) ^ (w.1 / 2) * (1 / 3 : ℝ) ^ (w.1 / 2) = (1 / 3 : ℝ) ^ w.1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 3), add_halves]
      have hreal : (1 / Real.sqrt (μFn w.1) * (2 / 3 : ℝ) ^ (w.1 / 2) * (1 / Real.sqrt 3)) *
          (1 / Real.sqrt (μFn w.1) * (2 / 3 : ℝ) ^ (w.1 / 2) * (1 / Real.sqrt 3)) +
          (1 / Real.sqrt (μFn w.1) * (1 / 3 : ℝ) ^ (w.1 / 2) * (1 / Real.sqrt 3)) *
          (1 / Real.sqrt (μFn w.1) * (1 / 3 : ℝ) ^ (w.1 / 2) * (1 / Real.sqrt 3)) = 1 := by
        have hcalc : (1 / Real.sqrt (μFn w.1) * (2 / 3 : ℝ) ^ (w.1 / 2) * (1 / Real.sqrt 3)) *
            (1 / Real.sqrt (μFn w.1) * (2 / 3 : ℝ) ^ (w.1 / 2) * (1 / Real.sqrt 3)) +
            (1 / Real.sqrt (μFn w.1) * (1 / 3 : ℝ) ^ (w.1 / 2) * (1 / Real.sqrt 3)) *
            (1 / Real.sqrt (μFn w.1) * (1 / 3 : ℝ) ^ (w.1 / 2) * (1 / Real.sqrt 3)) =
            ((1 / Real.sqrt (μFn w.1)) * (1 / Real.sqrt (μFn w.1))) *
            (((1 / Real.sqrt 3) * (1 / Real.sqrt 3)) *
              ((2 / 3 : ℝ) ^ (w.1 / 2) * (2 / 3 : ℝ) ^ (w.1 / 2) +
                (1 / 3 : ℝ) ^ (w.1 / 2) * (1 / 3 : ℝ) ^ (w.1 / 2))) := by ring
        rw [hcalc, hsqμ, hsq3, hr0, hr1]
        have hμ_ne := (hμ_pos w.1).ne'
        dsimp only [μFn] at hμ_ne ⊢
        field_simp [hμ_ne]
      exact_mod_cast hreal
    have hΦ_norm : star Φ_u ⬝ᵥ Φ_u = 1 := by
      rw [dotProduct, Fintype.sum_prod_type]
      simp only [Φ_u, Pi.star_apply, star_mul']
      have hprod : (∑ a : Fin 3, ∑ b : Fin 3,
          (star (tier1Psi a) * star (φ_u b)) * (tier1Psi a * φ_u b)) =
          (star tier1Psi ⬝ᵥ tier1Psi) * (star φ_u ⬝ᵥ φ_u) := by
        simp only [dotProduct, Pi.star_apply]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hprod, tier1Psi_norm, hφ_norm, mul_one]
    have hMM_prod : M_w * M_wᴴ = ((μFn w.1 * μFn w.2 : ℝ) : ℂ) • vecProj Φ_u := by
      dsimp only [M_w]
      rw [hrpow0 (w.1 / 2), hrpow1 (w.2 / 2), kronecker_mul_kronecker,
        kronecker_conjTranspose, kronecker_mul_kronecker]
      have hleft : (vecProj tier1Psi * diagonal (fun i => (drpow (w.2 / 2) i : ℂ))) *
          (vecProj tier1Psi * diagonal (fun i => (drpow (w.2 / 2) i : ℂ)))ᴴ =
          (μFn w.2 : ℂ) • vecProj tier1Psi := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.diagonal_apply, vecProj_apply, tier1Psi, Fin.sum_univ_three, RCLike.star_def,
          Complex.conj_ofReal, hdr_0, hdr_1, hdr_2]
        simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add,
          Complex.ofReal_zero, map_zero]
        have hsq3 : (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) = (1 / 3 : ℝ) := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        have hr0 : (2 / 3 : ℝ) ^ (w.2 / 2) * (2 / 3 : ℝ) ^ (w.2 / 2) = (2 / 3 : ℝ) ^ w.2 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2 / 3), add_halves]
        have hr1 : (1 / 3 : ℝ) ^ (w.2 / 2) * (1 / 3 : ℝ) ^ (w.2 / 2) = (1 / 3 : ℝ) ^ w.2 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 3), add_halves]
        dsimp only [μFn]
        simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_div,
          ← Complex.ofReal_ofNat, Complex.conj_ofReal]
        congr 1
        rw [hsq3]
        have h9 : ∀ x : ℝ, (1 / 3 : ℝ) * x * ((1 / 3 : ℝ) * x) = (x * x) / 9 := fun x => by ring
        rw [h9, h9, hr0, hr1]
        ring
      have hright : (diagonal (fun j => (drpow (w.1 / 2) j : ℂ)) * vecProj tier1Psi) *
          (diagonal (fun j => (drpow (w.1 / 2) j : ℂ)) * vecProj tier1Psi)ᴴ =
          (μFn w.1 : ℂ) • vecProj φ_u := by
        have hD_mul : diagonal (fun j => (drpow (w.1 / 2) j : ℂ)) * vecProj tier1Psi =
            Matrix.of (fun r c => (drpow (w.1 / 2) r : ℂ) * vecProj tier1Psi r c) := by
          ext r c; simp [Matrix.diagonal_mul]
        rw [hD_mul]
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply, vecProj_apply, tier1Psi, φ_u, Fin.sum_univ_three,
          RCLike.star_def, Complex.conj_ofReal]
        simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.conj_ofReal]
        congr 1
        have hsq3 : (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) = (1 / 3 : ℝ) := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        have hsqμ : μFn w.1 * ((1 / Real.sqrt (μFn w.1)) * (1 / Real.sqrt (μFn w.1))) = 1 := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt (hμ_pos w.1)),
            mul_one_div_cancel (hμ_pos w.1).ne']
        rw [hsq3]
        calc drpow (w.1 / 2) i * (1 / 3) * (drpow (w.1 / 2) j * (1 / 3)) +
              drpow (w.1 / 2) i * (1 / 3) * (drpow (w.1 / 2) j * (1 / 3)) +
              drpow (w.1 / 2) i * (1 / 3) * (drpow (w.1 / 2) j * (1 / 3))
            = (1 : ℝ) * (1 / 3 : ℝ) * (drpow (w.1 / 2) i * drpow (w.1 / 2) j) := by ring
          _ = (μFn w.1 * ((1 / Real.sqrt (μFn w.1)) * (1 / Real.sqrt (μFn w.1)))) *
                ((1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ)) *
                (drpow (w.1 / 2) i * drpow (w.1 / 2) j) := by rw [hsqμ, hsq3]
          _ = μFn w.1 * ((1 / Real.sqrt (μFn w.1) * drpow (w.1 / 2) i * (1 / Real.sqrt 3)) *
                (1 / Real.sqrt (μFn w.1) * drpow (w.1 / 2) j * (1 / Real.sqrt 3))) := by ring
      rw [hleft, hright]
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, vecProj_apply,
        Φ_u, star_mul']
      push_cast; ring
    have hprod_pos : 0 < μFn w.1 * μFn w.2 := mul_pos (hμ_pos w.1) (hμ_pos w.2)
    obtain ⟨hop, hsch⟩ := opNormSq_and_schattenSum_of_mul_conjTranspose_eq_vecProj
      M_w hΦ_norm (le_of_lt hprod_pos) hMM_prod
    unfold experimentSpectralFn
    rw [tier1Spectral1D_eq_neg_log w.1, tier1Spectral1D_eq_neg_log w.2]
    change (if w.1 + w.2 ≤ 0 then _ else _) = -Real.log (μFn w.1) + -Real.log (μFn w.2)
    have hlog_sum : -Real.log (μFn w.1) + -Real.log (μFn w.2) =
        -Real.log (μFn w.1 * μFn w.2) := by
      rw [Real.log_mul (hμ_pos w.1).ne' (hμ_pos w.2).ne']; ring
    rw [hlog_sum]
    split_ifs with huv0
    · have hw0 : w.1 = 0 ∧ w.2 = 0 := ⟨by linarith [hw1.1, hw2.1], by linarith [hw1.1, hw2.1]⟩
      have hM_supp : supportProj tier2SwappedProductExperiment.state0
            tier2SwappedProductExperiment.h0.1 *
          supportProj tier2SwappedProductExperiment.state1
            tier2SwappedProductExperiment.h1.1 = M_w := by
        dsimp only [M_w]
        rw [hw0.1, hw0.2, zero_div, psdRpow_zero_eq_supportProj, psdRpow_zero_eq_supportProj]
      rw [hM_supp, hop]
    · have huv_pos : 0 < w.1 + w.2 := not_le.mp huv0
      have hr_pos : 0 < 2 / (w.1 + w.2) := div_pos two_pos huv_pos
      change -(w.1 + w.2) * Real.log (schattenSum M_w (2 / (w.1 + w.2))) = _
      rw [hsch _ hr_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hprod_pos),
        Real.log_rpow hprod_pos]
      field_simp [huv_pos.ne']
  have hη_pos : 0 < tier1Grad1D (1 / 4) - tier1Grad1D (3 / 4) :=
    sub_pos.mpr (tier1Grad1D_strictAnti (by norm_num : (1 / 4 : ℝ) < 3 / 4))
  refine ⟨hdisj, hnon, hg_eval, hη_pos, ?_, ?_⟩
  · intro w ⟨hw1, hw2⟩
    have hw1_01 : w.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hw1.1], by linarith [hw1.2]⟩
    have hw2_01 : w.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hw2.1], by linarith [hw2.2]⟩
    refine ⟨le_of_lt (tier1Grad1D_pos w.1), le_of_lt (tier1Grad1D_pos w.2), ?_⟩
    apply le_antisymm
    · rw [experimentEnvelope, jointExponentEnvelope_le_iff (experimentSpectralFn_bddAbove hnon)]
      intro w' hw'1 hw'2
      rw [hg_eval w' hw'1 hw'2, hg_eval w hw1_01 hw2_01]
      have htan1 := tier1Spectral1D_concave_tangent w.1 w'.1
      have htan2 := tier1Spectral1D_concave_tangent w.2 w'.2
      linarith
    · exact le_jointExponentEnvelope_of_mem (experimentSpectralFn_bddAbove hnon)
        hw1_01 hw2_01 (tier1Grad1D w.1) (tier1Grad1D w.2)
  · rintro ⟨tx, ty⟩ ⟨htx, hty⟩
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
      tier1Grad1D_continuous.continuousOn htx
    obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
      tier1Grad1D_continuous.continuousOn hty
    exact ⟨(u, v), ⟨hu_mem, hv_mem⟩, Prod.ext hu_eq hv_eq⟩

end BlockDiagMemory

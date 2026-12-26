module

public import ZeroInterDuality.ZeroInterRateAndCyclicCatalyst

/-!
# Local Contact-Order Minimum Quantum Transmission Dimension Law and Even-Order Realizations

This module establishes the third pillar of the asymptotic and catalytic conversion theory
for finite-dimensional quantum statistical experiments:

1. **Multiscale Packing Lower Bound and Dyadic-Annuli Merged-Axis Covering Upper Bound**:
   - Around an interior exponent point `z₀ ∈ int(B)` of a compact exponent rectangle
     `B = [0, H₁] × [0, H₂]` with contact order `p ≥ 2`:
     `c₁ (ε + ‖z - z₀‖₁^p) ≤ S_ε(z) ≤ C₁ (ε + ‖z - z₀‖₁^p)` and edge-covering penalty
     `c₀ ‖a - z‖₁ ≤ E_ε(a, z) ≤ ‖a - z‖₁`:
   - **Packing Area Lower Bound**: any finite edge set `𝒜 ⊂ ℝ²` covering the central ball
     `‖z - z₀‖₁ ≤ ρ₀ ε^{1/p}` satisfies `|𝒜| ≥ c_low ε^{-2 + 2/p}`. Since a `d_ℓ`-dimensional
     quantum block supplies at most `⌊d_ℓ² / 4⌋` cross-family edges, the minimum single-system
     quantum dimension `D(ε)` (without classical side messages) and the minimum number of block
     messages `K_d(ε)` (with per-block dimension at most `d ≥ 2`) satisfy
     `D(ε) ≥ c_D ε^{-1 + 1/p}` and `K_d(ε) ≥ c_K max{1, ε^{-2 + 2/p} / d²}` (`c_K` independent of `d`).
   - **Dyadic-Annuli Merged-Axis Grid Upper Bound**: merging a central grid of step `∝ ε` with
     concentric dyadic annuli of radii `ρ_j = 2^j ε^{1/p}` and steps `∝ ρ_j^p` produces coordinate
     grids `𝒢₁, 𝒢₂` of cardinalities `|𝒢₁|, |𝒢₂| ≤ C_D ε^{-1 + 1/p}` covering the entire rectangle `B`,
     yielding `D(ε) ≤ 2 C_D ε^{-1 + 1/p} + 2` and `K_d(ε) ≤ C_K max{1, ε^{-2 + 2/p} / d²}` for all
     `d ≥ 2` (with universal `C_K` independent of `d`), locking in both `Θ(ε^{-1 + 1/p})` and
     `Θ(max{1, ε^{-2 + 2/p} / d²})`.

2. **Explicit Zero-Intersection Quantum Realization for Every Even Contact Order `p = 2 m` (`m ≥ 1`)**:
   - Formalizes the nonnegative binomial coefficient splitting
     `(A - 1)^{2 m} + (B - 1)^{2 m} = D_+(A, B) - D_-(A, B)` and partition polynomials
     `P_X = 1 + A + B + D_-`, `P_Y = 1 + A + B + D_+`, and constructs an explicit finite-dimensional
     pair of binary quantum statistical experiments `(X^{(2 m)}, Y^{(2 m)})` on `ℂ^{8 m + 6}`:
   - Strictly proves that both experiments are valid, pairwise non-orthogonal, and have zero
     support intersection between their two hypothesis states; `g_X(u, v) ≥ g_Y(u, v)` on `[0, 1]²`
     with equality **uniquely** at the interior point `w₀ = (1/2, 1/2)`; optimal spectral rate
     `R_*(X^{(2 m)}, Y^{(2 m)}) = 1`; and two-sided isotropic `2 m`-th order contact bounds
     `c_m ‖w - w₀‖₂^{2 m} ≤ g_X(w) - g_Y(w) ≤ C_m ‖w - w₀‖₂^{2 m}` (`0 < c_m ≤ C_m`) on a
     neighborhood of `w₀ = (1/2, 1/2)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace ZeroInterDuality

open Matrix BigOperators Complex
open scoped ComplexConjugate

/-! ## 1. Exponent Geometry, Realized Edge Penalty, and Quantum Transmission Records -/

/-- Planar `ℓ₁` distance `‖a - z‖₁ = |a₁ - z₁| + |a₂ - z₂|`. -/
def l1Dist (a z : ℝ × ℝ) : ℝ :=
  |a.1 - z.1| + |a.2 - z.2|

/-- Planar `ℓ₂` Euclidean distance `‖w - w₀‖₂ = √((w₁ - w₀₁)² + (w₂ - w₀₂)²)`. -/
def l2Dist (w w₀ : ℝ × ℝ) : ℝ :=
  Real.sqrt ((w.1 - w₀.1) ^ 2 + (w.2 - w₀.2) ^ 2)

lemma l1Dist_nonneg (a z : ℝ × ℝ) : 0 ≤ l1Dist a z :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma l1Dist_symm (a z : ℝ × ℝ) : l1Dist a z = l1Dist z a := by
  unfold l1Dist
  rw [abs_sub_comm a.1 z.1, abs_sub_comm a.2 z.2]

lemma l1Dist_triangle (x y z : ℝ × ℝ) : l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  unfold l1Dist
  have h1 : |x.1 - z.1| ≤ |x.1 - y.1| + |y.1 - z.1| := by
    have heq : x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) := by ring
    rw [heq]; exact abs_add_le _ _
  have h2 : |x.2 - z.2| ≤ |x.2 - y.2| + |y.2 - z.2| := by
    have heq : x.2 - z.2 = (x.2 - y.2) + (y.2 - z.2) := by ring
    rw [heq]; exact abs_add_le _ _
  linarith only [h1, h2]

lemma l2Dist_nonneg (w w₀ : ℝ × ℝ) : 0 ≤ l2Dist w w₀ :=
  Real.sqrt_nonneg _

lemma l2Dist_sq (w w₀ : ℝ × ℝ) :
    (l2Dist w w₀) ^ 2 = (w.1 - w₀.1) ^ 2 + (w.2 - w₀.2) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Compact joint-exponent rectangle `B = [0, H₁] × [0, H₂]`. -/
def ExponentBox (H₁ H₂ : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc 0 H₁ ×ˢ Set.Icc 0 H₂

/-- Actual joint-exponent excess penalty `E_r(a, z) = r U_Y(a/r) - r U_Y(z/r) + (a₁ - z₁)_+ + (a₂ - z₂)_+`
    induced by a target binary quantum experiment `Y` at rate `r > 0`. -/
def realizedEdgePenalty {d : ℕ} (Y : Experiment 2 d) (r : ℝ) (a z : ℝ × ℝ) : ℝ :=
  r * jointExponentPotential Y (a.1 / r) (a.2 / r) -
    r * jointExponentPotential Y (z.1 / r) (z.2 / r) +
    max (a.1 - z.1) 0 + max (a.2 - z.2) 0

/-- Universal nonnegativity and `1`-Lipschitz upper bound `0 ≤ E_r(a, z) ≤ ‖a - z‖₁` for the
    realized joint-exponent edge penalty of any valid pairwise non-orthogonal experiment `Y` (`r > 0`). -/
theorem realizedEdgePenalty_bounds {d : ℕ} {Y : Experiment 2 d}
    (hY : IsPairwiseNonOrthogonal Y) {r : ℝ} (hr : 0 < r) (a z : ℝ × ℝ) :
    0 ≤ realizedEdgePenalty Y r a z ∧ realizedEdgePenalty Y r a z ≤ l1Dist a z := by
  unfold realizedEdgePenalty l1Dist
  have hr_ne : r ≠ 0 := ne_of_gt hr
  let m₁ := min a.1 z.1
  let m₂ := min a.2 z.2
  -- Lower bound `0 ≤ E_r(a, z)`: `U_Y(a/r) ≥ U_Y((a + (z - a)_+)/r) ≥ U_Y(z/r) - ((a₁ - z₁)_+ + (a₂ - z₂)_+)/r`
  have hlow : 0 ≤ r * jointExponentPotential Y (a.1 / r) (a.2 / r) -
      r * jointExponentPotential Y (z.1 / r) (z.2 / r) +
      max (a.1 - z.1) 0 + max (a.2 - z.2) 0 := by
    let p₁ := max a.1 z.1
    let p₂ := max a.2 z.2
    have hanti : jointExponentPotential Y (p₁ / r) (p₂ / r) ≤
        jointExponentPotential Y (a.1 / r) (a.2 / r) :=
      jointExponentPotential_antitone hY.2.1 hY
        (div_le_div_of_nonneg_right (le_max_left a.1 z.1) (le_of_lt hr))
        (div_le_div_of_nonneg_right (le_max_left a.2 z.2) (le_of_lt hr))
    have hlip := (abs_le.mp (jointExponentPotential_lipschitz hY.2.1 hY
      (z.1 / r) (z.2 / r) (p₁ / r) (p₂ / r))).2
    have hd1 : |z.1 / r - p₁ / r| = max (a.1 - z.1) 0 / r := by
      have hsub : p₁ - z.1 = max (a.1 - z.1) 0 := by
        dsimp [p₁]
        rcases le_total a.1 z.1 with hle | hge
        · rw [max_eq_right hle, max_eq_right (sub_nonpos.mpr hle), sub_self]
        · rw [max_eq_left hge, max_eq_left (sub_nonneg.mpr hge)]
      have hdiv : z.1 / r - p₁ / r = -(max (a.1 - z.1) 0 / r) := by
        rw [← hsub]; field_simp [hr_ne]; ring
      rw [hdiv, abs_neg, abs_of_nonneg (div_nonneg (le_max_right _ _) (le_of_lt hr))]
    have hd2 : |z.2 / r - p₂ / r| = max (a.2 - z.2) 0 / r := by
      have hsub : p₂ - z.2 = max (a.2 - z.2) 0 := by
        dsimp [p₂]
        rcases le_total a.2 z.2 with hle | hge
        · rw [max_eq_right hle, max_eq_right (sub_nonpos.mpr hle), sub_self]
        · rw [max_eq_left hge, max_eq_left (sub_nonneg.mpr hge)]
      have hdiv : z.2 / r - p₂ / r = -(max (a.2 - z.2) 0 / r) := by
        rw [← hsub]; field_simp [hr_ne]; ring
      rw [hdiv, abs_neg, abs_of_nonneg (div_nonneg (le_max_right _ _) (le_of_lt hr))]
    rw [hd1, hd2] at hlip
    have hcomb : jointExponentPotential Y (z.1 / r) (z.2 / r) -
        jointExponentPotential Y (a.1 / r) (a.2 / r) ≤
        max (a.1 - z.1) 0 / r + max (a.2 - z.2) 0 / r := by
      linarith only [hanti, hlip]
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hr)
    have hrhs : r * (max (a.1 - z.1) 0 / r + max (a.2 - z.2) 0 / r) =
        max (a.1 - z.1) 0 + max (a.2 - z.2) 0 := by
      field_simp [hr_ne]
    have hlhs : r * (jointExponentPotential Y (z.1 / r) (z.2 / r) -
        jointExponentPotential Y (a.1 / r) (a.2 / r)) =
        r * jointExponentPotential Y (z.1 / r) (z.2 / r) -
        r * jointExponentPotential Y (a.1 / r) (a.2 / r) := by ring
    linarith only [hmul, hrhs, hlhs]
  -- Upper bound `E_r(a, z) ≤ |a₁ - z₁| + |a₂ - z₂|`: compare via `(min a₁ z₁, min a₂ z₂)`!
  have hhigh : r * jointExponentPotential Y (a.1 / r) (a.2 / r) -
      r * jointExponentPotential Y (z.1 / r) (z.2 / r) +
      max (a.1 - z.1) 0 + max (a.2 - z.2) 0 ≤ |a.1 - z.1| + |a.2 - z.2| := by
    have hanti : jointExponentPotential Y (a.1 / r) (a.2 / r) ≤
        jointExponentPotential Y (m₁ / r) (m₂ / r) :=
      jointExponentPotential_antitone hY.2.1 hY
        (div_le_div_of_nonneg_right (min_le_left a.1 z.1) (le_of_lt hr))
        (div_le_div_of_nonneg_right (min_le_left a.2 z.2) (le_of_lt hr))
    have hlip := (abs_le.mp (jointExponentPotential_lipschitz hY.2.1 hY
      (m₁ / r) (m₂ / r) (z.1 / r) (z.2 / r))).2
    have hd1 : |m₁ / r - z.1 / r| = max (z.1 - a.1) 0 / r := by
      have hsub : z.1 - m₁ = max (z.1 - a.1) 0 := by
        dsimp [m₁]
        rcases le_total a.1 z.1 with hle | hge
        · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]
        · rw [min_eq_right hge, max_eq_right (sub_nonpos.mpr hge), sub_self]
      have hdiv : m₁ / r - z.1 / r = -(max (z.1 - a.1) 0 / r) := by
        rw [← hsub]; field_simp [hr_ne]; ring
      rw [hdiv, abs_neg, abs_of_nonneg (div_nonneg (le_max_right _ _) (le_of_lt hr))]
    have hd2 : |m₂ / r - z.2 / r| = max (z.2 - a.2) 0 / r := by
      have hsub : z.2 - m₂ = max (z.2 - a.2) 0 := by
        dsimp [m₂]
        rcases le_total a.2 z.2 with hle | hge
        · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]
        · rw [min_eq_right hge, max_eq_right (sub_nonpos.mpr hge), sub_self]
      have hdiv : m₂ / r - z.2 / r = -(max (z.2 - a.2) 0 / r) := by
        rw [← hsub]; field_simp [hr_ne]; ring
      rw [hdiv, abs_neg, abs_of_nonneg (div_nonneg (le_max_right _ _) (le_of_lt hr))]
    rw [hd1, hd2] at hlip
    have hcomb : jointExponentPotential Y (a.1 / r) (a.2 / r) -
        jointExponentPotential Y (z.1 / r) (z.2 / r) ≤
        max (z.1 - a.1) 0 / r + max (z.2 - a.2) 0 / r := by
      linarith only [hanti, hlip]
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hr)
    have hrhs : r * (max (z.1 - a.1) 0 / r + max (z.2 - a.2) 0 / r) =
        max (z.1 - a.1) 0 + max (z.2 - a.2) 0 := by
      field_simp [hr_ne]
    have hlhs : r * (jointExponentPotential Y (a.1 / r) (a.2 / r) -
        jointExponentPotential Y (z.1 / r) (z.2 / r)) =
        r * jointExponentPotential Y (a.1 / r) (a.2 / r) -
        r * jointExponentPotential Y (z.1 / r) (z.2 / r) := by ring
    have habs1 : max (z.1 - a.1) 0 + max (a.1 - z.1) 0 = |a.1 - z.1| := by
      rcases le_total a.1 z.1 with hle | hge
      · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle),
          abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [max_eq_right (sub_nonpos.mpr hge), max_eq_left (sub_nonneg.mpr hge),
          abs_of_nonneg (sub_nonneg.mpr hge)]; ring
    have habs2 : max (z.2 - a.2) 0 + max (a.2 - z.2) 0 = |a.2 - z.2| := by
      rcases le_total a.2 z.2 with hle | hge
      · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle),
          abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [max_eq_right (sub_nonpos.mpr hge), max_eq_left (sub_nonneg.mpr hge),
          abs_of_nonneg (sub_nonneg.mpr hge)]; ring
    linarith only [hmul, hrhs, hlhs, habs1, habs2]
  exact ⟨hlow, hhigh⟩

/-- Geometric specification of a contact-order-`p` (`p ≥ 2`) exponent slack `S_ε` and edge penalty `E_ε`
    around an interior point `z₀ ∈ int([0, H₁] × [0, H₂])`. -/
structure ContactOrderGeometry where
  H₁ : ℝ
  H₂ : ℝ
  z₀ : ℝ × ℝ
  p : ℝ
  c₁ : ℝ
  C₁ : ℝ
  c₀ : ℝ
  S : ℝ → (ℝ × ℝ) → ℝ
  E : ℝ → (ℝ × ℝ) → (ℝ × ℝ) → ℝ
  hz₀_x_pos : 0 < z₀.1
  hz₀_x_lt : z₀.1 < H₁
  hz₀_y_pos : 0 < z₀.2
  hz₀_y_lt : z₀.2 < H₂
  hp_ge_two : 2 ≤ p
  hc₁_pos : 0 < c₁
  hc₁_le_C₁ : c₁ ≤ C₁
  hc₀_pos : 0 < c₀
  hc₀_le_one : c₀ ≤ 1
  slack_lower : ∀ {ε : ℝ}, 0 < ε → ∀ z ∈ ExponentBox H₁ H₂,
    c₁ * (ε + (l1Dist z z₀) ^ p) ≤ S ε z
  slack_upper : ∀ {ε : ℝ}, 0 < ε → ∀ z ∈ ExponentBox H₁ H₂,
    S ε z ≤ C₁ * (ε + (l1Dist z z₀) ^ p)
  edge_lower : ∀ {ε : ℝ}, 0 < ε → ∀ a : ℝ × ℝ, ∀ z ∈ ExponentBox H₁ H₂,
    c₀ * l1Dist a z ≤ E ε a z
  edge_upper : ∀ {ε : ℝ}, 0 < ε → ∀ a : ℝ × ℝ, ∀ z ∈ ExponentBox H₁ H₂,
    E ε a z ≤ l1Dist a z

lemma ContactOrderGeometry.H₁_pos (G : ContactOrderGeometry) : 0 < G.H₁ :=
  lt_trans G.hz₀_x_pos G.hz₀_x_lt

lemma ContactOrderGeometry.H₂_pos (G : ContactOrderGeometry) : 0 < G.H₂ :=
  lt_trans G.hz₀_y_pos G.hz₀_y_lt

/-- Distance from the interior contact point `z₀` to the boundary of `ExponentBox H₁ H₂`. -/
def ContactOrderGeometry.interiorMargin (G : ContactOrderGeometry) : ℝ :=
  min (min G.z₀.1 (G.H₁ - G.z₀.1)) (min G.z₀.2 (G.H₂ - G.z₀.2))

lemma ContactOrderGeometry.interiorMargin_pos (G : ContactOrderGeometry) :
    0 < G.interiorMargin := by
  unfold ContactOrderGeometry.interiorMargin
  refine lt_min (lt_min G.hz₀_x_pos (sub_pos.mpr G.hz₀_x_lt))
    (lt_min G.hz₀_y_pos (sub_pos.mpr G.hz₀_y_lt))

/-- Finite quantum transmission record `ℰ = ⨁_{ℓ ∈ Fin K} M_{d_ℓ}`:
    each block `ℓ` has dimension `d_ℓ` and carries `nI ℓ` left-cost labels `costI ℓ i ≥ 0`
    and `nJ ℓ` right-cost labels `costJ ℓ j ≥ 0` with `nI ℓ + nJ ℓ ≤ d_ℓ`, containing at
    least one zero-cost label in each family across the record. -/
structure QuantumTransmissionRecord where
  K : ℕ
  hK_pos : 1 ≤ K
  blockDim : Fin K → ℕ
  nI : Fin K → ℕ
  nJ : Fin K → ℕ
  costI : ∀ ℓ : Fin K, Fin (nI ℓ) → ℝ
  costJ : ∀ ℓ : Fin K, Fin (nJ ℓ) → ℝ
  dim_bound : ∀ ℓ : Fin K, nI ℓ + nJ ℓ ≤ blockDim ℓ
  costI_nonneg : ∀ (ℓ : Fin K) (i : Fin (nI ℓ)), 0 ≤ costI ℓ i
  costJ_nonneg : ∀ (ℓ : Fin K) (j : Fin (nJ ℓ)), 0 ≤ costJ ℓ j
  has_zero_I : ∃ (ℓ : Fin K) (i : Fin (nI ℓ)), costI ℓ i = 0
  has_zero_J : ∃ (ℓ : Fin K) (j : Fin (nJ ℓ)), costJ ℓ j = 0

/-- Finite set `𝒜(ℰ) ⊂ ℝ × ℝ` of all same-block cross-family cost edges `(a_i, b_j)`
    supplied by a quantum transmission record `ℰ`. -/
def QuantumTransmissionRecord.edgeFinset (R : QuantumTransmissionRecord) : Finset (ℝ × ℝ) :=
  Finset.univ.biUnion fun ℓ : Fin R.K =>
    (Finset.univ : Finset (Fin (R.nI ℓ) × Fin (R.nJ ℓ))).image
      (fun ij => (R.costI ℓ ij.1, R.costJ ℓ ij.2))

/-- Every `d_ℓ`-dimensional block supplies at most `⌊d_ℓ² / 4⌋` cross-family edges (`nI * nJ ≤ d_ℓ² / 4`). -/
lemma block_cross_edges_le_quarter_sq {nI nJ d : ℕ} (hsum : nI + nJ ≤ d) :
    nI * nJ ≤ d ^ 2 / 4 := by
  have h4 : 4 * (nI * nJ) ≤ (nI + nJ) ^ 2 := by
    have hdiff : 0 ≤ (nI : ℤ) ^ 2 - 2 * (nI : ℤ) * (nJ : ℤ) + (nJ : ℤ) ^ 2 := by
      have hsq : ((nI : ℤ) - (nJ : ℤ)) ^ 2 =
          (nI : ℤ) ^ 2 - 2 * (nI : ℤ) * (nJ : ℤ) + (nJ : ℤ) ^ 2 := by ring
      rw [← hsq]; exact sq_nonneg _
    have hident : ((nI : ℤ) + (nJ : ℤ)) ^ 2 - 4 * ((nI : ℤ) * (nJ : ℤ)) =
        (nI : ℤ) ^ 2 - 2 * (nI : ℤ) * (nJ : ℤ) + (nJ : ℤ) ^ 2 := by ring
    have hle_z : 4 * ((nI : ℤ) * (nJ : ℤ)) ≤ ((nI : ℤ) + (nJ : ℤ)) ^ 2 := by
      linarith only [hdiff, hident]
    exact_mod_cast hle_z
  have hsq_le : (nI + nJ) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hsum 2
  have htot : (nI * nJ) * 4 ≤ d ^ 2 := by omega
  exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mpr htot

/-- Total cross-family edge cardinality bound `|𝒜(ℰ)| ≤ ∑_{ℓ} ⌊d_ℓ² / 4⌋`. -/
theorem QuantumTransmissionRecord.card_edgeFinset_le (R : QuantumTransmissionRecord) :
    R.edgeFinset.card ≤ ∑ ℓ : Fin R.K, (R.blockDim ℓ) ^ 2 / 4 := by
  unfold QuantumTransmissionRecord.edgeFinset
  refine le_trans Finset.card_biUnion_le ?_
  refine Finset.sum_le_sum fun ℓ _ => ?_
  refine le_trans Finset.card_image_le ?_
  have hcard : (Finset.univ : Finset (Fin (R.nI ℓ) × Fin (R.nJ ℓ))).card =
      R.nI ℓ * R.nJ ℓ := by simp
  rw [hcard]
  exact block_cross_edges_le_quarter_sq (R.dim_bound ℓ)

/-- A finite edge set `𝒜` covers a subset `U ⊆ ℝ²` at parameter `ε` if every `z ∈ U` admits
    some `a ∈ 𝒜` with `E_ε(a, z) ≤ S_ε(z)`. -/
def EdgeSetCovers (G : ContactOrderGeometry) (ε : ℝ)
    (𝒜 : Finset (ℝ × ℝ)) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ z ∈ U, ∃ a ∈ 𝒜, G.E ε a z ≤ G.S ε z

/-- A quantum transmission record `ℰ` covers the full exponent rectangle `ExponentBox H₁ H₂` at `ε`. -/
def RecordCoversBox (G : ContactOrderGeometry) (ε : ℝ)
    (R : QuantumTransmissionRecord) : Prop :=
  EdgeSetCovers G ε R.edgeFinset (ExponentBox G.H₁ G.H₂)

/-! ## 2. Multiscale Packing Lower Bound (`|𝒜| ≥ c_low ε^{-2 + 2/p}`) and `D(ε), K_d(ε)` Lower Bounds -/

/-- **Central-Ball Packing Area Lower Bound Theorem**:
    For any central ball radius factor `ρ₀ > 0` and any `ε > 0` small enough that
    `ρ₀ ε^{1/p} ≤ G.interiorMargin`, every finite edge set `𝒜` covering the central `ℓ₁`-ball
    `{ z ∈ B | ‖z - z₀‖₁ ≤ ρ₀ ε^{1/p} }` must have cardinality
    `|𝒜| ≥ c_low * ε^{-2 + 2 / p}` with explicit positive constant
    `c_low = (ρ₀ * c₀ / (6 * C₁ * (1 + ρ₀ ^ p))) ^ 2 > 0`, and any `1`-block quantum record
    (`K = 1`, dimension `D`) covering this ball satisfies `D ≥ c_D * ε^{-1 + 1 / p}` with
    `c_D = ρ₀ * c₀ / (3 * C₁ * (1 + ρ₀ ^ p)) > 0`. -/
theorem central_ball_packing_lower_bound (G : ContactOrderGeometry)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    let R_cov : ℝ := G.C₁ * (1 + ρ₀ ^ G.p) / G.c₀
    let c_D : ℝ := ρ₀ / (3 * R_cov)
    let c_low : ℝ := (ρ₀ / (6 * R_cov)) ^ 2
    0 < c_low ∧ 0 < c_D ∧
    ∀ {ε : ℝ}, 0 < ε → ρ₀ * ε ^ (1 / G.p) ≤ G.interiorMargin →
      ∀ 𝒜 : Finset (ℝ × ℝ),
        EdgeSetCovers G ε 𝒜 { z ∈ ExponentBox G.H₁ G.H₂ | l1Dist z G.z₀ ≤ ρ₀ * ε ^ (1 / G.p) } →
        c_low * ε ^ (-2 + 2 / G.p) ≤ (𝒜.card : ℝ) ∧
        (∀ D : ℕ, 𝒜.card ≤ D ^ 2 / 4 → c_D * ε ^ (-1 + 1 / G.p) ≤ (D : ℝ)) := by
  have hp_pos : 0 < G.p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) G.hp_ge_two
  have hC₁_pos : 0 < G.C₁ := lt_of_lt_of_le G.hc₁_pos G.hc₁_le_C₁
  let R_cov : ℝ := G.C₁ * (1 + ρ₀ ^ G.p) / G.c₀
  have hR_pos : 0 < R_cov := by
    dsimp [R_cov]
    exact div_pos (mul_pos hC₁_pos (add_pos zero_lt_one (Real.rpow_pos_of_pos hρ₀ G.p))) G.hc₀_pos
  let c_D : ℝ := ρ₀ / (3 * R_cov)
  let c_low : ℝ := (ρ₀ / (6 * R_cov)) ^ 2
  have hcD_pos : 0 < c_D := div_pos hρ₀ (by linarith only [hR_pos])
  have hclow_pos : 0 < c_low := sq_pos_of_pos (div_pos hρ₀ (by linarith only [hR_pos]))
  refine ⟨hclow_pos, hcD_pos, ?_⟩
  intro ε hε hrad_le 𝒜 hcov
  let τ : ℝ := 3 * R_cov * ε
  have hτ_pos : 0 < τ := mul_pos (by linarith only [hR_pos]) hε
  let M : ℕ := Nat.floor (ρ₀ * ε ^ (1 / G.p) / (2 * τ)) + 1
  let gridPt : Fin M × Fin M → ℝ × ℝ := fun k =>
    (G.z₀.1 + (k.1.1 : ℝ) * τ, G.z₀.2 + (k.2.1 : ℝ) * τ)
  have hcoord_bound : ∀ k : Fin M,
      0 ≤ (k.1 : ℝ) * τ ∧ (k.1 : ℝ) * τ ≤ (ρ₀ * ε ^ (1 / G.p)) / 2 := by
    intro k
    have hk_nn : 0 ≤ (k.1 : ℝ) * τ := mul_nonneg (Nat.cast_nonneg k.1) (le_of_lt hτ_pos)
    have hk_le_fl : k.1 ≤ Nat.floor (ρ₀ * ε ^ (1 / G.p) / (2 * τ)) := by
      have hlt : k.1 < M := k.2
      dsimp [M] at hlt
      omega
    have hk_real : (k.1 : ℝ) ≤ ρ₀ * ε ^ (1 / G.p) / (2 * τ) := by
      refine le_trans (Nat.cast_le.mpr hk_le_fl) ?_
      exact Nat.floor_le (div_nonneg
        (mul_nonneg (le_of_lt hρ₀) (Real.rpow_nonneg (le_of_lt hε) _))
        (by linarith only [hτ_pos]))
    have h2τ_pos : 0 < 2 * τ := by linarith only [hτ_pos]
    have hm := (le_div_iff₀ h2τ_pos).mp hk_real
    exact ⟨hk_nn, by linarith only [hm]⟩
  have hgrid_mem : ∀ k : Fin M × Fin M,
      gridPt k ∈ ExponentBox G.H₁ G.H₂ ∧ l1Dist (gridPt k) G.z₀ ≤ ρ₀ * ε ^ (1 / G.p) := by
    intro k
    rcases hcoord_bound k.1 with ⟨hx0, hx_le⟩
    rcases hcoord_bound k.2 with ⟨hy0, hy_le⟩
    have hm1 : G.interiorMargin ≤ G.H₁ - G.z₀.1 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have hm2 : G.interiorMargin ≤ G.H₂ - G.z₀.2 :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hrad_nn : 0 ≤ ρ₀ * ε ^ (1 / G.p) :=
      mul_nonneg (le_of_lt hρ₀) (Real.rpow_nonneg (le_of_lt hε) _)
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · dsimp [gridPt]; linarith only [G.hz₀_x_pos, hx0]
    · dsimp [gridPt]; linarith only [hx_le, hrad_le, hm1, hrad_nn]
    · dsimp [gridPt]; linarith only [G.hz₀_y_pos, hy0]
    · dsimp [gridPt]; linarith only [hy_le, hrad_le, hm2, hrad_nn]
    · unfold l1Dist
      dsimp [gridPt]
      rw [add_sub_cancel_left, add_sub_cancel_left, abs_of_nonneg hx0, abs_of_nonneg hy0]
      linarith only [hx_le, hy_le]
  have hex_edge : ∀ k : Fin M × Fin M,
      ∃ a : { a // a ∈ 𝒜 }, l1Dist a.1 (gridPt k) ≤ R_cov * ε := by
    intro k
    rcases hgrid_mem k with ⟨hbox, hball⟩
    rcases hcov (gridPt k) ⟨hbox, hball⟩ with ⟨a, ha_mem, hES⟩
    have hE_low := G.edge_lower hε a (gridPt k) hbox
    have hS_up := G.slack_upper hε (gridPt k) hbox
    have hpow_le : (l1Dist (gridPt k) G.z₀) ^ G.p ≤ (ρ₀ * ε ^ (1 / G.p)) ^ G.p :=
      Real.rpow_le_rpow (l1Dist_nonneg _ _) hball (le_of_lt hp_pos)
    have hrpow_simp : (ρ₀ * ε ^ (1 / G.p)) ^ G.p = ρ₀ ^ G.p * ε := by
      rw [Real.mul_rpow (le_of_lt hρ₀) (Real.rpow_nonneg (le_of_lt hε) _),
        ← Real.rpow_mul (le_of_lt hε), one_div_mul_cancel (ne_of_gt hp_pos), Real.rpow_one]
    rw [hrpow_simp] at hpow_le
    have hS_bound : G.S ε (gridPt k) ≤ G.C₁ * (1 + ρ₀ ^ G.p) * ε := by
      have h1 : G.C₁ * (ε + (l1Dist (gridPt k) G.z₀) ^ G.p) ≤
          G.C₁ * (ε + ρ₀ ^ G.p * ε) :=
        mul_le_mul_of_nonneg_left (by linarith only [hpow_le]) (le_of_lt hC₁_pos)
      have h2 : G.C₁ * (ε + ρ₀ ^ G.p * ε) = G.C₁ * (1 + ρ₀ ^ G.p) * ε := by ring
      linarith only [hS_up, h1, h2]
    have hc₀_dist : G.c₀ * l1Dist a (gridPt k) ≤ G.C₁ * (1 + ρ₀ ^ G.p) * ε :=
      le_trans hE_low (le_trans hES hS_bound)
    have hdist_le : l1Dist a (gridPt k) ≤ R_cov * ε := by
      dsimp [R_cov]
      rw [div_mul_eq_mul_div, le_div_iff₀' G.hc₀_pos]
      exact hc₀_dist
    exact ⟨⟨a, ha_mem⟩, hdist_le⟩
  choose edgeMap hedge_dist using hex_edge
  have hinj : Function.Injective edgeMap := by
    intro k₁ k₂ heq
    by_contra hne
    have hidx_sum : (1 : ℝ) ≤
        |(k₁.1.1 : ℝ) - (k₂.1.1 : ℝ)| + |(k₁.2.1 : ℝ) - (k₂.2.1 : ℝ)| := by
      have hnat_ne : k₁.1.1 ≠ k₂.1.1 ∨ k₁.2.1 ≠ k₂.2.1 := by
        by_contra hboth
        rw [not_or, Classical.not_not, Classical.not_not] at hboth
        apply hne
        apply Prod.ext
        · exact Fin.ext hboth.1
        · exact Fin.ext hboth.2
      rcases hnat_ne with h1 | h2
      · have habs1 : (1 : ℝ) ≤ |(k₁.1.1 : ℝ) - (k₂.1.1 : ℝ)| := by
          rcases lt_or_gt_of_ne h1 with hlt | hgt
          · have hle : (k₁.1.1 : ℝ) + 1 ≤ (k₂.1.1 : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
            rw [abs_of_nonpos (by linarith only [hle])]; linarith only [hle]
          · have hle : (k₂.1.1 : ℝ) + 1 ≤ (k₁.1.1 : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
            rw [abs_of_nonneg (by linarith only [hle])]; linarith only [hle]
        have hnn2 := abs_nonneg ((k₁.2.1 : ℝ) - (k₂.2.1 : ℝ))
        linarith only [habs1, hnn2]
      · have habs2 : (1 : ℝ) ≤ |(k₁.2.1 : ℝ) - (k₂.2.1 : ℝ)| := by
          rcases lt_or_gt_of_ne h2 with hlt | hgt
          · have hle : (k₁.2.1 : ℝ) + 1 ≤ (k₂.2.1 : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
            rw [abs_of_nonpos (by linarith only [hle])]; linarith only [hle]
          · have hle : (k₂.2.1 : ℝ) + 1 ≤ (k₁.2.1 : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
            rw [abs_of_nonneg (by linarith only [hle])]; linarith only [hle]
        have hnn1 := abs_nonneg ((k₁.1.1 : ℝ) - (k₂.1.1 : ℝ))
        linarith only [habs2, hnn1]
    have hsep : 3 * R_cov * ε ≤ l1Dist (gridPt k₁) (gridPt k₂) := by
      unfold l1Dist
      dsimp [gridPt]
      have hx_eq : (G.z₀.1 + (k₁.1.1 : ℝ) * τ) - (G.z₀.1 + (k₂.1.1 : ℝ) * τ) =
          ((k₁.1.1 : ℝ) - (k₂.1.1 : ℝ)) * τ := by ring
      have hy_eq : (G.z₀.2 + (k₁.2.1 : ℝ) * τ) - (G.z₀.2 + (k₂.2.1 : ℝ) * τ) =
          ((k₁.2.1 : ℝ) - (k₂.2.1 : ℝ)) * τ := by ring
      have habs_x : |(G.z₀.1 + (k₁.1.1 : ℝ) * τ) - (G.z₀.1 + (k₂.1.1 : ℝ) * τ)| =
          |(k₁.1.1 : ℝ) - (k₂.1.1 : ℝ)| * τ := by
        rw [hx_eq, abs_mul, abs_of_pos hτ_pos]
      have habs_y : |(G.z₀.2 + (k₁.2.1 : ℝ) * τ) - (G.z₀.2 + (k₂.2.1 : ℝ) * τ)| =
          |(k₁.2.1 : ℝ) - (k₂.2.1 : ℝ)| * τ := by
        rw [hy_eq, abs_mul, abs_of_pos hτ_pos]
      rw [habs_x, habs_y, ← add_mul]
      have hm := mul_le_mul_of_nonneg_right hidx_sum (le_of_lt hτ_pos)
      rw [one_mul] at hm
      exact hm
    have htri : l1Dist (gridPt k₁) (gridPt k₂) ≤
        l1Dist (edgeMap k₁).1 (gridPt k₁) + l1Dist (edgeMap k₂).1 (gridPt k₂) := by
      rw [l1Dist_symm (edgeMap k₁).1 (gridPt k₁), heq]
      exact l1Dist_triangle (gridPt k₁) (edgeMap k₂).1 (gridPt k₂)
    have hd1 := hedge_dist k₁
    have hd2 := hedge_dist k₂
    have hRε_pos : 0 < R_cov * ε := mul_pos hR_pos hε
    linarith only [hsep, htri, hd1, hd2, hRε_pos]
  have hcard_nat : M * M ≤ 𝒜.card := by
    have h1 := Fintype.card_le_of_injective edgeMap hinj
    simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using h1
  have hM_gt : (ρ₀ / (6 * R_cov)) * ε ^ (-1 + 1 / G.p) ≤ (M : ℝ) := by
    have hlt_fl : ρ₀ * ε ^ (1 / G.p) / (2 * τ) < (M : ℝ) := by
      dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
    have hratio_eq : ρ₀ * ε ^ (1 / G.p) / (2 * τ) =
        (ρ₀ / (6 * R_cov)) * ε ^ (-1 + 1 / G.p) := by
      dsimp [τ]
      have hpow_split : ε ^ (-1 + 1 / G.p) = ε ^ (1 / G.p) / ε := by
        rw [add_comm (-1) (1 / G.p), ← sub_eq_add_neg,
          Real.rpow_sub hε, Real.rpow_one]
      rw [hpow_split]
      have hR_ne : R_cov ≠ 0 := ne_of_gt hR_pos
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      field_simp [hR_ne, hε_ne]
      ring
    rw [← hratio_eq]
    exact le_of_lt hlt_fl
  have hbase_nn : 0 ≤ (ρ₀ / (6 * R_cov)) * ε ^ (-1 + 1 / G.p) :=
    mul_nonneg (le_of_lt (div_pos hρ₀ (by linarith only [hR_pos])))
      (Real.rpow_nonneg (le_of_lt hε) _)
  have hcard_low : c_low * ε ^ (-2 + 2 / G.p) ≤ (𝒜.card : ℝ) := by
    have hM2_real : ((M : ℝ)) ^ 2 ≤ (𝒜.card : ℝ) := by
      rw [sq]; exact_mod_cast hcard_nat
    have hsq_low : ((ρ₀ / (6 * R_cov)) * ε ^ (-1 + 1 / G.p)) ^ 2 ≤ (M : ℝ) ^ 2 :=
      pow_le_pow_left₀ hbase_nn hM_gt 2
    have hsq_eq : ((ρ₀ / (6 * R_cov)) * ε ^ (-1 + 1 / G.p)) ^ 2 =
        c_low * ε ^ (-2 + 2 / G.p) := by
      dsimp [c_low]
      rw [mul_pow, ← Real.rpow_natCast (ε ^ (-1 + 1 / G.p)) 2,
        ← Real.rpow_mul (le_of_lt hε)]
      congr 2; push_cast; ring
    linarith only [hM2_real, hsq_low, hsq_eq]
  refine ⟨hcard_low, ?_⟩
  intro D hD_div
  have h4M : 4 * (M * M) ≤ D ^ 2 := by
    have h1 : M * M ≤ D ^ 2 / 4 := le_trans hcard_nat hD_div
    have h2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mp h1
    omega
  have h2M_le_D : 2 * M ≤ D := by
    by_contra hlt
    have hD_lt : D < 2 * M := not_le.mp hlt
    have hsq_lt : D ^ 2 < (2 * M) ^ 2 := Nat.pow_lt_pow_left hD_lt (by norm_num)
    have h2M_sq : (2 * M) ^ 2 = 4 * (M * M) := by ring
    omega
  have h2M_real : 2 * (M : ℝ) ≤ (D : ℝ) := by exact_mod_cast h2M_le_D
  have hcD_eq : c_D * ε ^ (-1 + 1 / G.p) =
      2 * ((ρ₀ / (6 * R_cov)) * ε ^ (-1 + 1 / G.p)) := by
    dsimp [c_D]
    have hR_ne : R_cov ≠ 0 := ne_of_gt hR_pos
    field_simp [hR_ne]
    ring
  linarith only [h2M_real, hM_gt, hcD_eq]

/-- **Record Dimension & Block-Message Lower Bound Theorem**:
    There exist explicit constants `ε₀ > 0`, `c_D > 0`, and `c_K > 0` (completely independent
    of the block dimension `d`!) such that for every `0 < ε ≤ ε₀` and every quantum transmission
    record `R` covering `ExponentBox G.H₁ G.H₂` at `ε`:
    1. If `R.K = 1` (single quantum system without classical side messages, dimension
       `D = R.blockDim ⟨0, _⟩`), then `c_D * ε^{-1 + 1 / p} ≤ D`.
    2. If `∀ ℓ, R.blockDim ℓ ≤ d` for any `d ≥ 1`, then
       `c_K * max 1 (ε^{-2 + 2 / p} / d²) ≤ R.K`. -/
theorem record_dimension_and_message_lower_bounds (G : ContactOrderGeometry) :
    ∃ (ε₀ c_D c_K : ℝ), 0 < ε₀ ∧ 0 < c_D ∧ 0 < c_K ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ R : QuantumTransmissionRecord, RecordCoversBox G ε R →
          (∀ hK1 : R.K = 1,
            c_D * ε ^ (-1 + 1 / G.p) ≤ (R.blockDim ⟨0, by omega⟩ : ℝ)) ∧
          (∀ {d : ℕ}, 1 ≤ d → (∀ ℓ : Fin R.K, R.blockDim ℓ ≤ d) →
            c_K * max 1 (ε ^ (-2 + 2 / G.p) / ((d : ℝ) ^ 2)) ≤ (R.K : ℝ)) := by
  have hp_pos : 0 < G.p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) G.hp_ge_two
  let ρ₀ : ℝ := G.interiorMargin
  have hρ₀ : 0 < ρ₀ := G.interiorMargin_pos
  rcases central_ball_packing_lower_bound G hρ₀ with ⟨hclow_pos, hcD_pos, hpack⟩
  let R_cov : ℝ := G.C₁ * (1 + ρ₀ ^ G.p) / G.c₀
  let c_D : ℝ := ρ₀ / (3 * R_cov)
  let c_low : ℝ := (ρ₀ / (6 * R_cov)) ^ 2
  let c_K : ℝ := min 1 (4 * c_low)
  have hcK_pos : 0 < c_K := lt_min zero_lt_one (by linarith only [hclow_pos])
  refine ⟨1, c_D, c_K, zero_lt_one, hcD_pos, hcK_pos, ?_⟩
  intro ε hε hε_le1 R hcov
  have hrad_le : ρ₀ * ε ^ (1 / G.p) ≤ G.interiorMargin := by
    have hrpow_le1 : ε ^ (1 / G.p) ≤ 1 :=
      Real.rpow_le_one (le_of_lt hε) hε_le1 (div_nonneg zero_le_one (le_of_lt hp_pos))
    dsimp [ρ₀]
    nlinarith only [hρ₀, hrpow_le1]
  have hcov_ball : EdgeSetCovers G ε R.edgeFinset
      { z ∈ ExponentBox G.H₁ G.H₂ | l1Dist z G.z₀ ≤ ρ₀ * ε ^ (1 / G.p) } :=
    fun z hz => hcov z hz.1
  rcases hpack hε hrad_le R.edgeFinset hcov_ball with ⟨hcard_low, h1block⟩
  constructor
  · intro hK1
    have hsum_card := R.card_edgeFinset_le
    have hsingle : (∑ ℓ : Fin R.K, (R.blockDim ℓ) ^ 2 / 4) =
        (R.blockDim ⟨0, by omega⟩) ^ 2 / 4 := by
      have huniq : ∀ ℓ : Fin R.K, ℓ = ⟨0, by omega⟩ := fun ℓ => by ext; omega
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · intro ℓ _ hne; exact False.elim (hne (huniq ℓ))
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hsingle] at hsum_card
    exact h1block (R.blockDim ⟨0, by omega⟩) hsum_card
  · intro d hd hblock_le
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
    have hd2_pos : 0 < (d : ℝ) ^ 2 := sq_pos_of_pos hd_pos
    have hK_ge1 : (1 : ℝ) ≤ (R.K : ℝ) := by exact_mod_cast R.hK_pos
    have hsum_le : R.edgeFinset.card ≤ R.K * (d ^ 2 / 4) := by
      refine le_trans R.card_edgeFinset_le ?_
      have h1 : (∑ ℓ : Fin R.K, (R.blockDim ℓ) ^ 2 / 4) ≤
          ∑ _ℓ : Fin R.K, (d ^ 2 / 4) :=
        Finset.sum_le_sum fun ℓ _ => Nat.div_le_div_right (Nat.pow_le_pow_left (hblock_le ℓ) 2)
      simpa using h1
    have h4card : 4 * (R.edgeFinset.card : ℝ) ≤ (R.K : ℝ) * ((d : ℝ) ^ 2) := by
      have hnat : 4 * R.edgeFinset.card ≤ R.K * d ^ 2 := by
        have hdiv4 : (d ^ 2 / 4) * 4 ≤ d ^ 2 := Nat.div_mul_le_self (d ^ 2) 4
        have hm := Nat.mul_le_mul_left 4 hsum_le
        calc
          4 * R.edgeFinset.card ≤ 4 * (R.K * (d ^ 2 / 4)) := hm
          _ = R.K * ((d ^ 2 / 4) * 4) := by ring
          _ ≤ R.K * d ^ 2 := Nat.mul_le_mul_left R.K hdiv4
      exact_mod_cast hnat
    have hK_ge_ratio : (4 * c_low) * (ε ^ (-2 + 2 / G.p) / ((d : ℝ) ^ 2)) ≤ (R.K : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hd2_pos]
      linarith only [hcard_low, h4card]
    rcases max_cases (1 : ℝ) (ε ^ (-2 + 2 / G.p) / ((d : ℝ) ^ 2)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]
      have hcK_le1 : c_K ≤ 1 := min_le_left _ _
      nlinarith only [hcK_le1, hK_ge1]
    · rw [hm]
      have hcK_le4 : c_K ≤ 4 * c_low := min_le_right _ _
      have hr_nn : 0 ≤ ε ^ (-2 + 2 / G.p) / ((d : ℝ) ^ 2) :=
        div_nonneg (Real.rpow_nonneg (le_of_lt hε) _) (le_of_lt hd2_pos)
      nlinarith only [hcK_le4, hr_nn, hK_ge_ratio]

/-! ## 3. Dyadic-Annuli Merged-Axis Covering Upper Bound (`D(ε)` and `K_d(ε)`) -/

private lemma nat_le_two_pow : ∀ k : ℕ, k ≤ 2 ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := nat_le_two_pow k
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    calc
      k + 1 ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih hp
      _ = 2 ^ (k + 1) := by ring

private lemma geom_sum_half_le_two (J : ℕ) :
    (∑ j ∈ Finset.range J, ((1 / 2 : ℝ)) ^ j) ≤ 2 := by
  have hid : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, ((1 / 2 : ℝ)) ^ j) = 2 * (1 - ((1 / 2 : ℝ)) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hid J]
  have hnn : 0 ≤ ((1 / 2 : ℝ)) ^ J := pow_nonneg (by norm_num) J
  linarith only [hnn]

/-- Uniform 1D grid on a nonempty compact interval `[L, R]` (`0 ≤ L ≤ R`) with step `h > 0`. -/
def intervalUniformGrid (L R h : ℝ) : Finset ℝ :=
  (Finset.range (Nat.floor ((R - L) / h) + 1)).image (fun k : ℕ => L + (k : ℝ) * h)

lemma intervalUniformGrid_spec {L R h : ℝ} (hL0 : 0 ≤ L) (_hLR : L ≤ R) (hh : 0 < h) :
    (∀ a ∈ intervalUniformGrid L R h, 0 ≤ a) ∧
    (intervalUniformGrid L R h).card ≤ Nat.floor ((R - L) / h) + 1 ∧
    (∀ t : ℝ, L ≤ t → t ≤ R → ∃ a ∈ intervalUniformGrid L R h, |a - t| ≤ h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
    have hkh : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh)
    linarith only [hL0, hkh]
  · unfold intervalUniformGrid
    exact le_trans Finset.card_image_le (by simp)
  · intro t hLt htR
    let k : ℕ := Nat.floor ((t - L) / h)
    have hk_le : k ≤ Nat.floor ((R - L) / h) :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith only [htR]) (le_of_lt hh))
    have hk_mem : k ∈ Finset.range (Nat.floor ((R - L) / h) + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
    refine ⟨L + (k : ℝ) * h, Finset.mem_image_of_mem _ hk_mem, ?_⟩
    have h1 : (k : ℝ) ≤ (t - L) / h :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr hLt) (le_of_lt hh))
    have h2 : (t - L) / h < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm1 := (le_div_iff₀ hh).mp h1
    have hm2 := (div_lt_iff₀ hh).mp h2
    rw [abs_le]
    constructor <;> linarith only [hm1, hm2, hh]

/-- **1D Merged Central-Ball + Dyadic-Annuli Coordinate Grid Construction**:
    For an interval `[0, H]` (`H > 0`), interior/box point `t₀ ∈ [0, H]`, contact order `p ≥ 2`,
    step factor `η > 0`, and `0 < ε ≤ 1`, constructs a finite nonnegative coordinate set `𝒢 ⊂ ℝ`
    containing `0` such that:
    1. `|𝒢| ≤ C_axis * ε^{-1 + 1 / p}` with explicit constant
       `C_axis = 10 / η + (H + 1) ^ (p - 1) + 4`,
    2. For every `t ∈ [0, H]`, there exists `a ∈ 𝒢` with `|a - t| ≤ η * (ε + |t - t₀| ^ p)`. -/
def dyadicAxisGrid (H t₀ p η ε : ℝ) : Finset ℝ :=
  let r0 : ℝ := ε ^ (1 / p)
  let G_center : Finset ℝ :=
    intervalUniformGrid (max 0 (t₀ - r0)) (min H (t₀ + r0)) (η * ε)
  let M_ceil : ℕ := Nat.ceil (H / r0)
  let J : ℕ := Nat.log 2 M_ceil + 1
  let G_annuli : Finset ℝ :=
    (Finset.range J).biUnion fun j : ℕ =>
      let ρ_in : ℝ := (2 : ℝ) ^ j * r0
      let ρ_out : ℝ := (2 : ℝ) ^ (j + 1) * r0
      intervalUniformGrid (max 0 (t₀ - ρ_out)) (min H (t₀ + ρ_out)) (η * ρ_in ^ p)
  insert (0 : ℝ) (G_center ∪ G_annuli)

theorem dyadicAxisGrid_spec {H t₀ p η : ℝ}
    (hH : 0 < H) (ht₀_0 : 0 ≤ t₀) (ht₀_H : t₀ ≤ H)
    (hp : 2 ≤ p) (hη : 0 < η) :
    let C_axis : ℝ := 10 / η + (H + 1) ^ (p - 1) + 4
    0 < C_axis ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      (0 : ℝ) ∈ dyadicAxisGrid H t₀ p η ε ∧
      (∀ a ∈ dyadicAxisGrid H t₀ p η ε, 0 ≤ a) ∧
      ((dyadicAxisGrid H t₀ p η ε).card : ℝ) ≤ C_axis * ε ^ (-1 + 1 / p) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) H,
        ∃ a ∈ dyadicAxisGrid H t₀ p η ε, |a - t| ≤ η * (ε + |t - t₀| ^ p)) := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hp
  have hp_sub1_ge1 : 1 ≤ p - 1 := by linarith only [hp]
  let C_axis : ℝ := 10 / η + (H + 1) ^ (p - 1) + 4
  have hC_pos : 0 < C_axis := by
    dsimp [C_axis]
    have h1 : 0 < 10 / η := div_pos (by norm_num) hη
    have h2 : 0 < (H + 1) ^ (p - 1) := Real.rpow_pos_of_pos (by linarith only [hH]) _
    linarith only [h1, h2]
  refine ⟨hC_pos, ?_⟩
  intro ε hε hε1
  let r0 : ℝ := ε ^ (1 / p)
  have hr0_pos : 0 < r0 := Real.rpow_pos_of_pos hε _
  have hr0_le1 : r0 ≤ 1 := Real.rpow_le_one (le_of_lt hε) hε1 (div_nonneg zero_le_one (le_of_lt hp_pos))
  have hr0_pow : r0 ^ p = ε := by
    dsimp [r0]
    rw [← Real.rpow_mul (le_of_lt hε), one_div_mul_cancel (ne_of_gt hp_pos), Real.rpow_one]
  have hexp_ge1 : (1 : ℝ) ≤ ε ^ (-1 + 1 / p) := by
    have hneg : -1 + 1 / p ≤ 0 := by
      have h1p : 1 / p ≤ 1 := (div_le_one hp_pos).mpr (by linarith only [hp])
      linarith only [h1p]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 hneg
  let Lc := max 0 (t₀ - r0)
  let Rc := min H (t₀ + r0)
  have hLc_nn : 0 ≤ Lc := le_max_left 0 _
  have hLc_Rc : Lc ≤ Rc := by
    dsimp [Lc, Rc]
    refine le_min (max_le (le_of_lt hH) (by linarith only [ht₀_H, hr0_pos])) ?_
    exact max_le (by linarith only [ht₀_0, hr0_pos]) (by linarith only [hr0_pos])
  have hc_spec := intervalUniformGrid_spec hLc_nn hLc_Rc (mul_pos hη hε)
  let M_ceil : ℕ := Nat.ceil (H / r0)
  let J : ℕ := Nat.log 2 M_ceil + 1
  have hann_spec : ∀ j : ℕ,
      let ρ_in : ℝ := (2 : ℝ) ^ j * r0
      let ρ_out : ℝ := (2 : ℝ) ^ (j + 1) * r0
      let Lj := max 0 (t₀ - ρ_out)
      let Rj := min H (t₀ + ρ_out)
      0 ≤ Lj ∧ Lj ≤ Rj ∧ 0 < η * ρ_in ^ p := by
    intro j
    have hρ_in_pos : 0 < (2 : ℝ) ^ j * r0 := mul_pos (pow_pos (by norm_num) j) hr0_pos
    have hρ_out_pos : 0 < (2 : ℝ) ^ (j + 1) * r0 := mul_pos (pow_pos (by norm_num) (j + 1)) hr0_pos
    refine ⟨le_max_left 0 _, ?_, mul_pos hη (Real.rpow_pos_of_pos hρ_in_pos p)⟩
    refine le_min (max_le (le_of_lt hH) (by linarith only [ht₀_H, hρ_out_pos])) ?_
    exact max_le (by linarith only [ht₀_0, hρ_out_pos]) (by linarith only [hρ_out_pos])
  -- 1. `0 ∈ dyadicAxisGrid`
  have h0_mem : (0 : ℝ) ∈ dyadicAxisGrid H t₀ p η ε := by
    unfold dyadicAxisGrid; exact Finset.mem_insert_self 0 _
  -- 2. Nonnegativity of all grid points
  have hall_nn : ∀ a ∈ dyadicAxisGrid H t₀ p η ε, 0 ≤ a := by
    intro a ha
    unfold dyadicAxisGrid at ha
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact le_refl 0
    · rcases Finset.mem_union.mp hmem with hcent | hann
      · exact hc_spec.1 a hcent
      · rcases Finset.mem_biUnion.mp hann with ⟨j, _, hj_mem⟩
        rcases hann_spec j with ⟨hLj0, hLjRj, hhj⟩
        exact (intervalUniformGrid_spec hLj0 hLjRj hhj).1 a hj_mem
  -- 3. Cardinality upper bound `|𝒢| ≤ C_axis * ε^{-1 + 1 / p}`
  have hcard_bound : ((dyadicAxisGrid H t₀ p η ε).card : ℝ) ≤
      C_axis * ε ^ (-1 + 1 / p) := by
    let G_center := intervalUniformGrid Lc Rc (η * ε)
    let G_annuli := (Finset.range J).biUnion fun j : ℕ =>
      intervalUniformGrid (max 0 (t₀ - ((2 : ℝ) ^ (j + 1) * r0)))
        (min H (t₀ + ((2 : ℝ) ^ (j + 1) * r0))) (η * ((2 : ℝ) ^ j * r0) ^ p)
    have hcard_nat : (dyadicAxisGrid H t₀ p η ε).card ≤
        1 + G_center.card +
          ∑ j ∈ Finset.range J,
            (intervalUniformGrid (max 0 (t₀ - ((2 : ℝ) ^ (j + 1) * r0)))
              (min H (t₀ + ((2 : ℝ) ^ (j + 1) * r0))) (η * ((2 : ℝ) ^ j * r0) ^ p)).card := by
      change (insert (0 : ℝ) (G_center ∪ G_annuli)).card ≤ _
      calc
        (insert (0 : ℝ) (G_center ∪ G_annuli)).card
            ≤ (G_center ∪ G_annuli).card + 1 := Finset.card_insert_le _ _
        _ ≤ (G_center.card + G_annuli.card) + 1 :=
              Nat.add_le_add_right (Finset.card_union_le G_center G_annuli) 1
        _ = 1 + G_center.card + G_annuli.card := by omega
        _ ≤ 1 + G_center.card +
              ∑ j ∈ Finset.range J,
                (intervalUniformGrid (max 0 (t₀ - ((2 : ℝ) ^ (j + 1) * r0)))
                  (min H (t₀ + ((2 : ℝ) ^ (j + 1) * r0))) (η * ((2 : ℝ) ^ j * r0) ^ p)).card :=
              Nat.add_le_add_left Finset.card_biUnion_le _
    -- Bound `G_center.card`
    have hcent_real : (G_center.card : ℝ) ≤ (2 / η) * ε ^ (-1 + 1 / p) + 1 := by
      have hc1 : (G_center.card : ℝ) ≤ (Nat.floor ((Rc - Lc) / (η * ε)) : ℝ) + 1 := by
        exact_mod_cast hc_spec.2.1
      have hlen_c : Rc - Lc ≤ 2 * r0 := by
        have hR : Rc ≤ t₀ + r0 := min_le_right _ _
        have hL : t₀ - r0 ≤ Lc := le_max_right _ _
        linarith only [hR, hL]
      have hfl_le : (Nat.floor ((Rc - Lc) / (η * ε)) : ℝ) ≤ (Rc - Lc) / (η * ε) :=
        Nat.floor_le (div_nonneg (sub_nonneg.mpr hLc_Rc) (le_of_lt (mul_pos hη hε)))
      have hdiv_c : (Rc - Lc) / (η * ε) ≤ (2 * r0) / (η * ε) :=
        div_le_div_of_nonneg_right hlen_c (le_of_lt (mul_pos hη hε))
      have hpow_eq : (2 * r0) / (η * ε) = (2 / η) * ε ^ (-1 + 1 / p) := by
        dsimp [r0]
        rw [add_comm (-1) (1 / p), ← sub_eq_add_neg, Real.rpow_sub hε, Real.rpow_one]
        field_simp [ne_of_gt hη, ne_of_gt hε]
      linarith only [hc1, hfl_le, hdiv_c, hpow_eq]
    -- Bound each annulus `j` cardinality by `(4 / η) * ε^{-1 + 1/p} * (1 / 2) ^ j + 1`
    have hann_each : ∀ j ∈ Finset.range J,
        ((intervalUniformGrid (max 0 (t₀ - ((2 : ℝ) ^ (j + 1) * r0)))
            (min H (t₀ + ((2 : ℝ) ^ (j + 1) * r0))) (η * ((2 : ℝ) ^ j * r0) ^ p)).card : ℝ) ≤
        ((4 / η) * ε ^ (-1 + 1 / p)) * ((1 / 2 : ℝ)) ^ j + 1 := by
      intro j _
      rcases hann_spec j with ⟨hLj0, hLjRj, hhj⟩
      have hsp := intervalUniformGrid_spec hLj0 hLjRj hhj
      let Lj := max 0 (t₀ - ((2 : ℝ) ^ (j + 1) * r0))
      let Rj := min H (t₀ + ((2 : ℝ) ^ (j + 1) * r0))
      have hc_j : ((intervalUniformGrid Lj Rj (η * ((2 : ℝ) ^ j * r0) ^ p)).card : ℝ) ≤
          (Nat.floor ((Rj - Lj) / (η * ((2 : ℝ) ^ j * r0) ^ p)) : ℝ) + 1 := by
        have hnat : (intervalUniformGrid Lj Rj (η * ((2 : ℝ) ^ j * r0) ^ p)).card ≤
            Nat.floor ((Rj - Lj) / (η * ((2 : ℝ) ^ j * r0) ^ p)) + 1 := hsp.2.1
        exact_mod_cast hnat
      have hfl_j : (Nat.floor ((Rj - Lj) / (η * ((2 : ℝ) ^ j * r0) ^ p)) : ℝ) ≤
          (Rj - Lj) / (η * ((2 : ℝ) ^ j * r0) ^ p) :=
        Nat.floor_le (div_nonneg (sub_nonneg.mpr hLjRj) (le_of_lt hhj))
      have hlen_j : Rj - Lj ≤ 4 * ((2 : ℝ) ^ j * r0) := by
        have hR : Rj ≤ t₀ + (2 : ℝ) ^ (j + 1) * r0 := min_le_right _ _
        have hL : t₀ - (2 : ℝ) ^ (j + 1) * r0 ≤ Lj := le_max_right _ _
        have hp2 : (2 : ℝ) ^ (j + 1) * r0 = 2 * ((2 : ℝ) ^ j * r0) := by rw [pow_succ]; ring
        linarith only [hR, hL, hp2]
      have hdiv_j : (Rj - Lj) / (η * ((2 : ℝ) ^ j * r0) ^ p) ≤
          (4 * ((2 : ℝ) ^ j * r0)) / (η * ((2 : ℝ) ^ j * r0) ^ p) :=
        div_le_div_of_nonneg_right hlen_j (le_of_lt hhj)
      have hρ_pos : 0 < (2 : ℝ) ^ j * r0 := mul_pos (pow_pos (by norm_num) j) hr0_pos
      have hquot_eq : (4 * ((2 : ℝ) ^ j * r0)) / (η * ((2 : ℝ) ^ j * r0) ^ p) =
          (4 / η) * (((2 : ℝ) ^ j) ^ (1 - p) * r0 ^ (1 - p)) := by
        have hr1 : ((2 : ℝ) ^ j * r0) / (((2 : ℝ) ^ j * r0) ^ p) =
            ((2 : ℝ) ^ j * r0) ^ (1 - p) := by
          rw [Real.rpow_sub hρ_pos, Real.rpow_one]
        have hr2 : ((2 : ℝ) ^ j * r0) ^ (1 - p) =
            ((2 : ℝ) ^ j) ^ (1 - p) * r0 ^ (1 - p) :=
          Real.mul_rpow (le_of_lt (pow_pos (by norm_num) j)) (le_of_lt hr0_pos)
        calc
          (4 * ((2 : ℝ) ^ j * r0)) / (η * ((2 : ℝ) ^ j * r0) ^ p)
              = (4 / η) * (((2 : ℝ) ^ j * r0) / (((2 : ℝ) ^ j * r0) ^ p)) := by
                field_simp [ne_of_gt hη, ne_of_gt (Real.rpow_pos_of_pos hρ_pos p)]
          _ = (4 / η) * (((2 : ℝ) ^ j) ^ (1 - p) * r0 ^ (1 - p)) := by rw [hr1, hr2]
      have hr0_1p : r0 ^ (1 - p) = ε ^ (-1 + 1 / p) := by
        dsimp [r0]
        rw [← Real.rpow_mul (le_of_lt hε)]
        congr 1
        field_simp [ne_of_gt hp_pos]; ring
      have h2j_le : ((2 : ℝ) ^ j) ^ (1 - p) ≤ ((1 / 2 : ℝ)) ^ j := by
        have hbase_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have hexp_le : 1 - p ≤ (-1 : ℝ) := by linarith only [hp]
        have h1 := Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
        rw [Real.rpow_neg_one, ← inv_pow] at h1
        simpa [one_div] using h1
      have hterm_le : (4 / η) * (((2 : ℝ) ^ j) ^ (1 - p) * r0 ^ (1 - p)) ≤
          ((4 / η) * ε ^ (-1 + 1 / p)) * ((1 / 2 : ℝ)) ^ j := by
        rw [hr0_1p]
        have hcoeff_nn : 0 ≤ (4 / η) * ε ^ (-1 + 1 / p) :=
          mul_nonneg (le_of_lt (div_pos (by norm_num) hη)) (le_of_lt (lt_of_lt_of_le zero_lt_one hexp_ge1))
        calc
          (4 / η) * (((2 : ℝ) ^ j) ^ (1 - p) * ε ^ (-1 + 1 / p))
              = ((4 / η) * ε ^ (-1 + 1 / p)) * (((2 : ℝ) ^ j) ^ (1 - p)) := by ring
          _ ≤ ((4 / η) * ε ^ (-1 + 1 / p)) * ((1 / 2 : ℝ)) ^ j :=
                mul_le_mul_of_nonneg_left h2j_le hcoeff_nn
      linarith only [hc_j, hfl_j, hdiv_j, hquot_eq, hterm_le]
    -- Sum over `j ∈ Finset.range J`
    have hann_sum : (∑ j ∈ Finset.range J,
        ((intervalUniformGrid (max 0 (t₀ - ((2 : ℝ) ^ (j + 1) * r0)))
          (min H (t₀ + ((2 : ℝ) ^ (j + 1) * r0))) (η * ((2 : ℝ) ^ j * r0) ^ p)).card : ℝ)) ≤
        (8 / η) * ε ^ (-1 + 1 / p) + (J : ℝ) := by
      have hs1 := Finset.sum_le_sum hann_each
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs1
      have hs_const : (∑ _j ∈ Finset.range J, (1 : ℝ)) = (J : ℝ) := by simp
      rw [hs_const] at hs1
      have hgeom := geom_sum_half_le_two J
      have hcoeff_nn : 0 ≤ (4 / η) * ε ^ (-1 + 1 / p) :=
        mul_nonneg (le_of_lt (div_pos (by norm_num) hη)) (le_of_lt (lt_of_lt_of_le zero_lt_one hexp_ge1))
      have hm := mul_le_mul_of_nonneg_left hgeom hcoeff_nn
      have h8 : ((4 / η) * ε ^ (-1 + 1 / p)) * 2 = (8 / η) * ε ^ (-1 + 1 / p) := by ring
      linarith only [hs1, hm, h8]
    -- Bound `(J : ℝ) ≤ ((H + 1) ^ (p - 1) + 1) * ε ^ (-1 + 1 / p)`
    have hJ_bound : (J : ℝ) ≤ ((H + 1) ^ (p - 1) + 1) * ε ^ (-1 + 1 / p) := by
      let k_log : ℕ := Nat.log 2 M_ceil
      have hM_pos : 0 < M_ceil := Nat.ceil_pos.mpr (div_pos hH hr0_pos)
      have h2k_le_M : 2 ^ k_log ≤ M_ceil := Nat.pow_log_le_self 2 (Nat.ne_of_gt hM_pos)
      have hM_le_real : (M_ceil : ℝ) ≤ (H + 1) / r0 := by
        have hlt1 : (M_ceil : ℝ) < H / r0 + 1 := Nat.ceil_lt_add_one (le_of_lt (div_pos hH hr0_pos))
        have h1_div : (1 : ℝ) ≤ 1 / r0 := (one_le_div hr0_pos).mpr hr0_le1
        have hadd : H / r0 + 1 ≤ (H + 1) / r0 := by
          rw [add_div]; linarith only [h1_div]
        linarith only [hlt1, hadd]
      have h2k_real : ((2 : ℝ) ^ k_log) ≤ (H + 1) / r0 :=
        le_trans (by exact_mod_cast h2k_le_M) hM_le_real
      have hk_le_2k : (k_log : ℝ) ≤ (2 : ℝ) ^ k_log := by
        exact_mod_cast (nat_le_two_pow k_log)
      have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k_log := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have h2k_pow : (2 : ℝ) ^ k_log ≤ ((2 : ℝ) ^ k_log) ^ (p - 1) := by
        conv_lhs => rw [← Real.rpow_one ((2 : ℝ) ^ k_log)]
        exact Real.rpow_le_rpow_of_exponent_le h2k_ge1 hp_sub1_ge1
      have hrhs_pow : ((2 : ℝ) ^ k_log) ^ (p - 1) ≤ ((H + 1) / r0) ^ (p - 1) :=
        Real.rpow_le_rpow (le_of_lt (pow_pos (by norm_num) k_log)) h2k_real
          (le_trans zero_le_one hp_sub1_ge1)
      have hquot_pow : ((H + 1) / r0) ^ (p - 1) =
          (H + 1) ^ (p - 1) * ε ^ (-1 + 1 / p) := by
        rw [Real.div_rpow (by linarith only [hH]) (le_of_lt hr0_pos)]
        dsimp [r0]
        rw [← Real.rpow_mul (le_of_lt hε), div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hε)]
        congr 2
        field_simp [ne_of_gt hp_pos]; ring
      have hk_bound : (k_log : ℝ) ≤ (H + 1) ^ (p - 1) * ε ^ (-1 + 1 / p) :=
        le_trans hk_le_2k (le_trans h2k_pow (le_trans hrhs_pow (le_of_eq hquot_pow)))
      have hJ_eq : (J : ℝ) = (k_log : ℝ) + 1 := by dsimp [J, k_log]; push_cast; rfl
      rw [hJ_eq, add_mul, one_mul]
      exact add_le_add hk_bound hexp_ge1
    have hcard_real : ((dyadicAxisGrid H t₀ p η ε).card : ℝ) ≤
        1 + (G_center.card : ℝ) +
          ∑ j ∈ Finset.range J,
            ((intervalUniformGrid (max 0 (t₀ - ((2 : ℝ) ^ (j + 1) * r0)))
              (min H (t₀ + ((2 : ℝ) ^ (j + 1) * r0))) (η * ((2 : ℝ) ^ j * r0) ^ p)).card : ℝ) := by
      exact_mod_cast hcard_nat
    have htot_alg :
        (2 / η) * ε ^ (-1 + 1 / p) + (8 / η) * ε ^ (-1 + 1 / p) +
          ((H + 1) ^ (p - 1) + 1) * ε ^ (-1 + 1 / p) + 3 * ε ^ (-1 + 1 / p) =
        C_axis * ε ^ (-1 + 1 / p) := by
      dsimp [C_axis]; ring
    linarith only [hcard_real, hcent_real, hann_sum, hJ_bound, hexp_ge1, htot_alg]
  -- 4. Pointwise covering of `[0, H]` with error `≤ η * (ε + |t - t₀| ^ p)`!
  refine ⟨h0_mem, hall_nn, hcard_bound, ?_⟩
  intro t ⟨ht0, htH⟩
  by_cases hcent : |t - t₀| ≤ r0
  · have hsub := abs_le.mp hcent
    have ht_L : Lc ≤ t := max_le ht0 (by linarith only [hsub.1])
    have ht_R : t ≤ Rc := le_min htH (by linarith only [hsub.2])
    rcases hc_spec.2.2 t ht_L ht_R with ⟨a, ha_c, hdist⟩
    have ha_mem : a ∈ dyadicAxisGrid H t₀ p η ε := by
      unfold dyadicAxisGrid
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ha_c)
    have herr : η * ε ≤ η * (ε + |t - t₀| ^ p) := by
      have hp_nn : 0 ≤ |t - t₀| ^ p := Real.rpow_nonneg (abs_nonneg _) p
      nlinarith only [hη, hp_nn]
    exact ⟨a, ha_mem, le_trans hdist herr⟩
  · have hgt_r0 : r0 < |t - t₀| := not_le.mp hcent
    have hratio_gt1 : 1 < |t - t₀| / r0 := (one_lt_div hr0_pos).mpr hgt_r0
    have hdist_le_H : |t - t₀| ≤ H := by
      rw [abs_le]; constructor <;> linarith only [ht0, htH, ht₀_0, ht₀_H]
    -- Choose dyadic shell `j = Nat.log 2 (Nat.floor (|t - t₀| / r0))`!
    let Q_fl : ℕ := Nat.floor (|t - t₀| / r0)
    have hQ_ge1 : 1 ≤ Q_fl := by
      have h1 : ((1 : ℕ) : ℝ) ≤ |t - t₀| / r0 := by simpa using le_of_lt hratio_gt1
      exact Nat.le_floor h1
    let j : ℕ := Nat.log 2 Q_fl
    have hj_lt_J : j < J := by
      have hQ_le_M : Q_fl ≤ M_ceil := by
        have h1 : |t - t₀| / r0 ≤ H / r0 :=
          div_le_div_of_nonneg_right hdist_le_H (le_of_lt hr0_pos)
        exact le_trans (Nat.floor_mono h1) (Nat.floor_le_ceil _)
      have hlog_le : Nat.log 2 Q_fl ≤ Nat.log 2 M_ceil := Nat.log_mono_right hQ_le_M
      dsimp [j, J]; omega
    have h2j_le : (2 : ℝ) ^ j * r0 ≤ |t - t₀| := by
      have h1 : 2 ^ j ≤ Q_fl := Nat.pow_log_le_self 2 (by omega)
      have h2 : ((2 ^ j : ℕ) : ℝ) ≤ |t - t₀| / r0 :=
        le_trans (by exact_mod_cast h1) (Nat.floor_le (le_of_lt (lt_trans zero_lt_one hratio_gt1)))
      have h3 : (2 : ℝ) ^ j ≤ |t - t₀| / r0 := by simpa using h2
      exact (le_div_iff₀ hr0_pos).mp h3
    have hlt_2j1 : |t - t₀| ≤ (2 : ℝ) ^ (j + 1) * r0 := by
      have h1 : Q_fl < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Q_fl
      have h2 : (Q_fl : ℝ) + 1 ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt h1)
      have h3 : |t - t₀| / r0 < (Q_fl : ℝ) + 1 := Nat.lt_floor_add_one _
      have h4 : |t - t₀| / r0 ≤ (2 : ℝ) ^ (j + 1) := by
        have hcast : ((2 ^ (j + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) := by push_cast; rfl
        linarith only [h2, h3, hcast]
      exact (div_le_iff₀ hr0_pos).mp h4
    rcases hann_spec j with ⟨hLj0, hLjRj, hhj⟩
    have hsub := abs_le.mp hlt_2j1
    have ht_L : max 0 (t₀ - (2 : ℝ) ^ (j + 1) * r0) ≤ t :=
      max_le ht0 (by linarith only [hsub.1])
    have ht_R : t ≤ min H (t₀ + (2 : ℝ) ^ (j + 1) * r0) :=
      le_min htH (by linarith only [hsub.2])
    rcases (intervalUniformGrid_spec hLj0 hLjRj hhj).2.2 t ht_L ht_R with ⟨a, ha_j, hdist⟩
    have ha_mem : a ∈ dyadicAxisGrid H t₀ p η ε := by
      unfold dyadicAxisGrid
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt_J, ha_j⟩
    have herr : η * ((2 : ℝ) ^ j * r0) ^ p ≤ η * (ε + |t - t₀| ^ p) := by
      have hρ_nn : 0 ≤ (2 : ℝ) ^ j * r0 :=
        mul_nonneg (pow_nonneg (by norm_num) j) (le_of_lt hr0_pos)
      have hpow_le : ((2 : ℝ) ^ j * r0) ^ p ≤ |t - t₀| ^ p :=
        Real.rpow_le_rpow hρ_nn h2j_le (le_of_lt hp_pos)
      nlinarith only [hη, hε, hpow_le]
    exact ⟨a, ha_mem, le_trans hdist herr⟩

/-- **Dyadic-Annuli Merged-Axis Covering Upper Bound Theorem**:
    For any contact-order-`p` geometry `G` (`p ≥ 2`), there exist explicit constants
    `C_D > 0` and `C_K > 0` (with `C_K` completely independent of `d`!) such that for every
    `0 < ε ≤ 1`:
    1. The merged coordinate grids `𝒢₁, 𝒢₂` satisfy `|𝒢₁| ≤ C_D ε^{-1 + 1/p}`,
       `|𝒢₂| ≤ C_D ε^{-1 + 1/p}`, and `EdgeSetCovers G ε (𝒢₁ ×ˢ 𝒢₂) (ExponentBox G.H₁ G.H₂)`
       (in fact with strict slack `E_ε(a, z) ≤ (c₁ / 2) (ε + ‖z - z₀‖₁^p) < S_ε(z)`).
    2. **Single-System Upper Bound**: there exists a `1`-block `QuantumTransmissionRecord` `R₁`
       (`R₁.K = 1`) covering `ExponentBox G.H₁ G.H₂` with dimension
       `R₁.blockDim ⟨0, _⟩ ≤ 2 * C_D * ε^{-1 + 1 / p} + 2`.
    3. **Block-Message Upper Bound**: for EVERY per-block dimension cap `d ≥ 2`, there exists a
       `QuantumTransmissionRecord` `R_d` covering `ExponentBox G.H₁ G.H₂` with
       `∀ ℓ, R_d.blockDim ℓ ≤ d` and
       `R_d.K ≤ C_K * max 1 (ε^{-2 + 2 / p} / d²)`. -/
theorem dyadic_merged_axis_covering_upper_bounds (G : ContactOrderGeometry) :
    ∃ (C_D C_K : ℝ), 0 < C_D ∧ 0 < C_K ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        (∃ 𝒢₁ 𝒢₂ : Finset ℝ,
          ((𝒢₁.card : ℝ) ≤ C_D * ε ^ (-1 + 1 / G.p)) ∧
          ((𝒢₂.card : ℝ) ≤ C_D * ε ^ (-1 + 1 / G.p)) ∧
          EdgeSetCovers G ε (𝒢₁ ×ˢ 𝒢₂) (ExponentBox G.H₁ G.H₂)) ∧
        (∃ R₁ : QuantumTransmissionRecord,
          R₁.K = 1 ∧ RecordCoversBox G ε R₁ ∧
          (R₁.blockDim ⟨0, R₁.hK_pos⟩ : ℝ) ≤ 2 * C_D * ε ^ (-1 + 1 / G.p) + 2) ∧
        (∀ {d : ℕ}, 2 ≤ d →
          ∃ R_d : QuantumTransmissionRecord,
            (∀ ℓ : Fin R_d.K, R_d.blockDim ℓ ≤ d) ∧
            RecordCoversBox G ε R_d ∧
            (R_d.K : ℝ) ≤ C_K * max 1 (ε ^ (-2 + 2 / G.p) / ((d : ℝ) ^ 2))) := by
  let η : ℝ := G.c₁ / 4
  have hη : 0 < η := div_pos G.hc₁_pos (by norm_num)
  have hp_pos : 0 < G.p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) G.hp_ge_two
  rcases dyadicAxisGrid_spec G.H₁_pos (le_of_lt G.hz₀_x_pos) (le_of_lt G.hz₀_x_lt) G.hp_ge_two hη with
    ⟨hC₁_axis, hspec₁⟩
  rcases dyadicAxisGrid_spec G.H₂_pos (le_of_lt G.hz₀_y_pos) (le_of_lt G.hz₀_y_lt) G.hp_ge_two hη with
    ⟨hC₂_axis, hspec₂⟩
  let C_D : ℝ := max (10 / η + (G.H₁ + 1) ^ (G.p - 1) + 4)
    (10 / η + (G.H₂ + 1) ^ (G.p - 1) + 4)
  have hCD_pos : 0 < C_D := lt_of_lt_of_le hC₁_axis (le_max_left _ _)
  let C_K : ℝ := (3 * C_D + 1) ^ 2 + 1
  have hCK_pos : 0 < C_K := by positivity
  refine ⟨C_D, C_K, hCD_pos, hCK_pos, ?_⟩
  intro ε hε hε1
  let 𝒢₁ := dyadicAxisGrid G.H₁ G.z₀.1 G.p η ε
  let 𝒢₂ := dyadicAxisGrid G.H₂ G.z₀.2 G.p η ε
  rcases hspec₁ hε hε1 with ⟨h0_1, hnn_1, hcard_1, hcov_1⟩
  rcases hspec₂ hε hε1 with ⟨h0_2, hnn_2, hcard_2, hcov_2⟩
  have hexp_nn : 0 ≤ ε ^ (-1 + 1 / G.p) := Real.rpow_nonneg (le_of_lt hε) _
  have hcard1_CD : (𝒢₁.card : ℝ) ≤ C_D * ε ^ (-1 + 1 / G.p) :=
    le_trans hcard_1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_nn)
  have hcard2_CD : (𝒢₂.card : ℝ) ≤ C_D * ε ^ (-1 + 1 / G.p) :=
    le_trans hcard_2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hexp_nn)
  -- Prove that `𝒢₁ ×ˢ 𝒢₂` covers `ExponentBox G.H₁ G.H₂`!
  have hprod_cov : EdgeSetCovers G ε (𝒢₁ ×ˢ 𝒢₂) (ExponentBox G.H₁ G.H₂) := by
    intro z hz
    rcases hcov_1 z.1 hz.1 with ⟨a₁, ha₁, hd₁⟩
    rcases hcov_2 z.2 hz.2 with ⟨a₂, ha₂, hd₂⟩
    refine ⟨(a₁, a₂), Finset.mem_product.mpr ⟨ha₁, ha₂⟩, ?_⟩
    have hE_up := G.edge_upper hε (a₁, a₂) z hz
    have hS_low := G.slack_lower hε z hz
    have hl1_eq : l1Dist (a₁, a₂) z = |a₁ - z.1| + |a₂ - z.2| := rfl
    have hp1_le : |z.1 - G.z₀.1| ^ G.p ≤ (l1Dist z G.z₀) ^ G.p :=
      Real.rpow_le_rpow (abs_nonneg _)
        (by unfold l1Dist; linarith only [abs_nonneg (z.2 - G.z₀.2)]) (le_of_lt hp_pos)
    have hp2_le : |z.2 - G.z₀.2| ^ G.p ≤ (l1Dist z G.z₀) ^ G.p :=
      Real.rpow_le_rpow (abs_nonneg _)
        (by unfold l1Dist; linarith only [abs_nonneg (z.1 - G.z₀.1)]) (le_of_lt hp_pos)
    have hsum_err : l1Dist (a₁, a₂) z ≤ (G.c₁ / 2) * (ε + (l1Dist z G.z₀) ^ G.p) := by
      rw [hl1_eq]
      have h12 : |a₁ - z.1| + |a₂ - z.2| ≤ 2 * η * (ε + (l1Dist z G.z₀) ^ G.p) := by
        nlinarith only [hd₁, hd₂, hp1_le, hp2_le, hη]
      have h2η : 2 * η = G.c₁ / 2 := by dsimp [η]; ring
      rwa [h2η] at h12
    have hhalf_le : (G.c₁ / 2) * (ε + (l1Dist z G.z₀) ^ G.p) ≤
        G.c₁ * (ε + (l1Dist z G.z₀) ^ G.p) := by
      have hpos_term : 0 ≤ ε + (l1Dist z G.z₀) ^ G.p :=
        add_nonneg (le_of_lt hε) (Real.rpow_nonneg (l1Dist_nonneg _ _) _)
      nlinarith only [G.hc₁_pos, hpos_term]
    exact le_trans hE_up (le_trans hsum_err (le_trans hhalf_le hS_low))
  let e₁ : 𝒢₁ ≃ Fin 𝒢₁.card := 𝒢₁.equivFin
  let e₂ : 𝒢₂ ≃ Fin 𝒢₂.card := 𝒢₂.equivFin
  refine ⟨⟨𝒢₁, 𝒢₂, hcard1_CD, hcard2_CD, hprod_cov⟩, ?_, ?_⟩
  -- Part 2: Single-system (`K = 1`) record `R₁` with `blockDim = 𝒢₁.card + 𝒢₂.card`
  · let R₁ : QuantumTransmissionRecord :=
      { K := 1
        hK_pos := le_refl 1
        blockDim := fun _ => 𝒢₁.card + 𝒢₂.card
        nI := fun _ => 𝒢₁.card
        nJ := fun _ => 𝒢₂.card
        costI := fun _ i => (e₁.symm i).1
        costJ := fun _ j => (e₂.symm j).1
        dim_bound := fun _ => le_refl _
        costI_nonneg := fun _ i => hnn_1 _ (e₁.symm i).2
        costJ_nonneg := fun _ j => hnn_2 _ (e₂.symm j).2
        has_zero_I := ⟨⟨0, Nat.zero_lt_one⟩, e₁ ⟨0, h0_1⟩, by simp⟩
        has_zero_J := ⟨⟨0, Nat.zero_lt_one⟩, e₂ ⟨0, h0_2⟩, by simp⟩ }
    have hR₁_cov : RecordCoversBox G ε R₁ := by
      intro z hz
      rcases hprod_cov z hz with ⟨⟨a₁, a₂⟩, hmem, hES⟩
      rcases Finset.mem_product.mp hmem with ⟨ha₁, ha₂⟩
      refine ⟨(a₁, a₂), ?_, hES⟩
      unfold QuantumTransmissionRecord.edgeFinset
      refine Finset.mem_biUnion.mpr ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _, ?_⟩
      refine Finset.mem_image.mpr ⟨(e₁ ⟨a₁, ha₁⟩, e₂ ⟨a₂, ha₂⟩), Finset.mem_univ _, ?_⟩
      simp [R₁]
    have hR₁_dim : (R₁.blockDim ⟨0, R₁.hK_pos⟩ : ℝ) ≤
        2 * C_D * ε ^ (-1 + 1 / G.p) + 2 := by
      change ((𝒢₁.card + 𝒢₂.card : ℕ) : ℝ) ≤ _
      push_cast
      linarith only [hcard1_CD, hcard2_CD]
    exact ⟨R₁, rfl, hR₁_cov, hR₁_dim⟩
  -- Part 3: Block-message record `R_d` for arbitrary `d ≥ 2`
  · intro d hd
    let s : ℕ := d / 2
    have hs_pos : 0 < s := by dsimp [s]; omega
    have h2s_le_d : s + s ≤ d := by dsimp [s]; omega
    have hd_le_3s : (d : ℝ) ≤ 3 * (s : ℝ) := by
      have hnat : d ≤ 3 * s := by dsimp [s]; omega
      exact_mod_cast hnat
    have hL₁_pos : 0 < 𝒢₁.card := Finset.card_pos.mpr ⟨0, h0_1⟩
    have hL₂_pos : 0 < 𝒢₂.card := Finset.card_pos.mpr ⟨0, h0_2⟩
    let N₁ : ℕ := (𝒢₁.card + s - 1) / s
    let N₂ : ℕ := (𝒢₂.card + s - 1) / s
    have hN₁_pos : 1 ≤ N₁ := by
      dsimp [N₁]; exact (Nat.le_div_iff_mul_le hs_pos).mpr (by omega)
    have hN₂_pos : 1 ≤ N₂ := by
      dsimp [N₂]; exact (Nat.le_div_iff_mul_le hs_pos).mpr (by omega)
    -- `K = N₁ * N₂ + 1` blocks: first `N₁ * N₂` blocks tile `𝒢₁ ×ˢ 𝒢₂` by `s × s` chunks,
    -- last block `N₁ * N₂` holds `(0, 0)` to witness zero-cost labels cleanly!
    let K_tot : ℕ := N₁ * N₂ + 1
    let idxEquiv : Fin (N₁ * N₂) ≃ Fin N₁ × Fin N₂ := finProdFinEquiv.symm
    let R_d : QuantumTransmissionRecord :=
      { K := K_tot
        hK_pos := Nat.succ_le_succ (Nat.zero_le _)
        blockDim := fun _ => d
        nI := fun ℓ => if ℓ.1 < N₁ * N₂ then s else 1
        nJ := fun ℓ => if ℓ.1 < N₁ * N₂ then s else 1
        costI := fun ℓ i =>
          if hlt : ℓ.1 < N₁ * N₂ then
            let b₁ := (idxEquiv ⟨ℓ.1, hlt⟩).1.1
            if hidx : b₁ * s + i.1 < 𝒢₁.card then
              (e₁.symm ⟨b₁ * s + i.1, hidx⟩).1
            else 0
          else 0
        costJ := fun ℓ j =>
          if hlt : ℓ.1 < N₁ * N₂ then
            let b₂ := (idxEquiv ⟨ℓ.1, hlt⟩).2.1
            if hidx : b₂ * s + j.1 < 𝒢₂.card then
              (e₂.symm ⟨b₂ * s + j.1, hidx⟩).1
            else 0
          else 0
        dim_bound := fun ℓ => by
          by_cases hlt : ℓ.1 < N₁ * N₂ <;> simp only [hlt, ↓reduceIte] <;> omega
        costI_nonneg := fun ℓ i => by
          by_cases hlt : ℓ.1 < N₁ * N₂
          · simp only [hlt, ↓reduceDIte]
            by_cases hidx : (idxEquiv ⟨ℓ.1, hlt⟩).1.1 * s + i.1 < 𝒢₁.card
            · simp only [hidx, ↓reduceDIte]
              exact hnn_1 _ (e₁.symm ⟨_, hidx⟩).2
            · simp [hidx]
          · simp [hlt]
        costJ_nonneg := fun ℓ j => by
          by_cases hlt : ℓ.1 < N₁ * N₂
          · simp only [hlt, ↓reduceDIte]
            by_cases hidx : (idxEquiv ⟨ℓ.1, hlt⟩).2.1 * s + j.1 < 𝒢₂.card
            · simp only [hidx, ↓reduceDIte]
              exact hnn_2 _ (e₂.symm ⟨_, hidx⟩).2
            · simp [hidx]
          · simp [hlt]
        has_zero_I := by
          let ℓ_last : Fin K_tot := ⟨N₁ * N₂, Nat.lt_succ_self _⟩
          refine ⟨ℓ_last, ⟨0, by simp [ℓ_last]⟩, ?_⟩
          simp [ℓ_last]
        has_zero_J := by
          let ℓ_last : Fin K_tot := ⟨N₁ * N₂, Nat.lt_succ_self _⟩
          refine ⟨ℓ_last, ⟨0, by simp [ℓ_last]⟩, ?_⟩
          simp [ℓ_last] }
    have hRd_cov : RecordCoversBox G ε R_d := by
      intro z hz
      rcases hprod_cov z hz with ⟨⟨a₁, a₂⟩, hmem, hES⟩
      rcases Finset.mem_product.mp hmem with ⟨ha₁, ha₂⟩
      let idx₁ : Fin 𝒢₁.card := e₁ ⟨a₁, ha₁⟩
      let idx₂ : Fin 𝒢₂.card := e₂ ⟨a₂, ha₂⟩
      let b₁ : ℕ := idx₁.1 / s
      let r₁ : ℕ := idx₁.1 % s
      let b₂ : ℕ := idx₂.1 / s
      let r₂ : ℕ := idx₂.1 % s
      have hb₁_lt : b₁ < N₁ := by
        dsimp [b₁, N₁]
        rw [Nat.div_lt_iff_lt_mul hs_pos]
        have hdiv : (𝒢₁.card + s - 1) / s * s + (𝒢₁.card + s - 1) % s = 𝒢₁.card + s - 1 := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
        have hmod : (𝒢₁.card + s - 1) % s < s := Nat.mod_lt _ hs_pos
        have h1 := idx₁.2
        omega
      have hb₂_lt : b₂ < N₂ := by
        dsimp [b₂, N₂]
        rw [Nat.div_lt_iff_lt_mul hs_pos]
        have hdiv : (𝒢₂.card + s - 1) / s * s + (𝒢₂.card + s - 1) % s = 𝒢₂.card + s - 1 := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
        have hmod : (𝒢₂.card + s - 1) % s < s := Nat.mod_lt _ hs_pos
        have h2 := idx₂.2
        omega
      have hr₁_lt : r₁ < s := Nat.mod_lt _ hs_pos
      have hr₂_lt : r₂ < s := Nat.mod_lt _ hs_pos
      let p_block : Fin (N₁ * N₂) := idxEquiv.symm (⟨b₁, hb₁_lt⟩, ⟨b₂, hb₂_lt⟩)
      let ℓ : Fin K_tot := ⟨p_block.1, Nat.lt_succ_of_lt p_block.2⟩
      have hℓ_lt : ℓ.1 < N₁ * N₂ := p_block.2
      have hidx_eq : idxEquiv ⟨ℓ.1, hℓ_lt⟩ = (⟨b₁, hb₁_lt⟩, ⟨b₂, hb₂_lt⟩) := by
        have hfin : (⟨ℓ.1, hℓ_lt⟩ : Fin (N₁ * N₂)) = p_block := rfl
        rw [hfin]; exact idxEquiv.apply_symm_apply _
      have hb₁_eq : b₁ * s + r₁ = idx₁.1 := by
        dsimp [b₁, r₁]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx₁.1 s
      have hb₂_eq : b₂ * s + r₂ = idx₂.1 := by
        dsimp [b₂, r₂]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx₂.1 s
      refine ⟨(a₁, a₂), ?_, hES⟩
      unfold QuantumTransmissionRecord.edgeFinset
      refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ, ?_⟩
      let i_in : Fin (R_d.nI ℓ) := ⟨r₁, by dsimp [R_d]; simp only [hℓ_lt, ↓reduceIte]; exact hr₁_lt⟩
      let j_in : Fin (R_d.nJ ℓ) := ⟨r₂, by dsimp [R_d]; simp only [hℓ_lt, ↓reduceIte]; exact hr₂_lt⟩
      refine Finset.mem_image.mpr ⟨(i_in, j_in), Finset.mem_univ _, ?_⟩
      have hcostI_eq : R_d.costI ℓ i_in = a₁ := by
        dsimp [R_d, i_in]
        simp only [hℓ_lt, ↓reduceDIte, hidx_eq]
        have hlt1 : b₁ * s + r₁ < 𝒢₁.card := by rw [hb₁_eq]; exact idx₁.2
        simp only [hlt1, ↓reduceDIte]
        have hfin1 : (⟨b₁ * s + r₁, hlt1⟩ : Fin 𝒢₁.card) = idx₁ := by ext; exact hb₁_eq
        rw [hfin1]; simp [idx₁]
      have hcostJ_eq : R_d.costJ ℓ j_in = a₂ := by
        dsimp [R_d, j_in]
        simp only [hℓ_lt, ↓reduceDIte, hidx_eq]
        have hlt2 : b₂ * s + r₂ < 𝒢₂.card := by rw [hb₂_eq]; exact idx₂.2
        simp only [hlt2, ↓reduceDIte]
        have hfin2 : (⟨b₂ * s + r₂, hlt2⟩ : Fin 𝒢₂.card) = idx₂ := by ext; exact hb₂_eq
        rw [hfin2]; simp [idx₂]
      rw [hcostI_eq, hcostJ_eq]
    -- Bound `R_d.K = N₁ * N₂ + 1 ≤ C_K * max 1 (ε^{-2 + 2/p} / d²)`
    have hs_real_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    let X_ratio : ℝ := ε ^ (-1 + 1 / G.p) / (d : ℝ)
    have hX_nn : 0 ≤ X_ratio := div_nonneg hexp_nn (le_of_lt hd_real_pos)
    have hN_bound : ∀ {L N : ℕ}, 1 ≤ L → N = (L + s - 1) / s →
        (L : ℝ) ≤ C_D * ε ^ (-1 + 1 / G.p) →
        (N : ℝ) ≤ (3 * C_D + 1) * max 1 X_ratio := by
      intro L N hL1 hN_eq hL_le
      have hNs : N * s ≤ L + s - 1 := by rw [hN_eq]; exact Nat.div_mul_le_self _ _
      have hNs_real : (N : ℝ) * (s : ℝ) ≤ (L : ℝ) + (s : ℝ) := by
        have hnat : N * s ≤ L + s := by omega
        exact_mod_cast hnat
      have hN_div : (N : ℝ) ≤ (L : ℝ) / (s : ℝ) + 1 := by
        have h1 := (le_div_iff₀ hs_real_pos).mpr hNs_real
        have h2 : ((L : ℝ) + (s : ℝ)) / (s : ℝ) = (L : ℝ) / (s : ℝ) + 1 := by
          rw [add_div, div_self (ne_of_gt hs_real_pos)]
        linarith only [h1, h2]
      have hLs_le : (L : ℝ) / (s : ℝ) ≤ 3 * C_D * X_ratio := by
        have h1 : (L : ℝ) / (s : ℝ) ≤ (3 * (L : ℝ)) / (d : ℝ) := by
          rw [div_le_div_iff₀ hs_real_pos hd_real_pos]
          have hL_nn : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
          nlinarith only [hd_le_3s, hL_nn]
        have h2 : (3 * (L : ℝ)) / (d : ℝ) ≤ (3 * (C_D * ε ^ (-1 + 1 / G.p))) / (d : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hL_le]) (le_of_lt hd_real_pos)
        have h3 : (3 * (C_D * ε ^ (-1 + 1 / G.p))) / (d : ℝ) = 3 * C_D * X_ratio := by
          dsimp [X_ratio]; ring
        linarith only [h1, h2, h3]
      have h1_le_max : (1 : ℝ) ≤ max 1 X_ratio := le_max_left _ _
      have hX_le_max : X_ratio ≤ max 1 X_ratio := le_max_right _ _
      nlinarith only [hN_div, hLs_le, hCD_pos, h1_le_max, hX_le_max]
    have hN₁_b := hN_bound hL₁_pos rfl hcard1_CD
    have hN₂_b := hN_bound hL₂_pos rfl hcard2_CD
    have hmax_sq : (max 1 X_ratio) ^ 2 =
        max 1 (ε ^ (-2 + 2 / G.p) / ((d : ℝ) ^ 2)) := by
      have hX2 : X_ratio ^ 2 = ε ^ (-2 + 2 / G.p) / ((d : ℝ) ^ 2) := by
        dsimp [X_ratio]
        rw [div_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hε)]
        congr 2; push_cast; ring
      rcases max_cases (1 : ℝ) X_ratio with ⟨hm, hge⟩ | ⟨hm, hlt⟩
      · rw [hm, one_pow]
        have hsq_le1 : X_ratio ^ 2 ≤ 1 := by nlinarith only [hge, hX_nn]
        rw [hX2] at hsq_le1
        exact (max_eq_left hsq_le1).symm
      · rw [hm]
        have h1_lt : 1 ≤ X_ratio ^ 2 := by nlinarith only [hlt]
        rw [hX2] at h1_lt ⊢
        exact (max_eq_right h1_lt).symm
    have hK_le : (R_d.K : ℝ) ≤ C_K * max 1 (ε ^ (-2 + 2 / G.p) / ((d : ℝ) ^ 2)) := by
      change ((N₁ * N₂ + 1 : ℕ) : ℝ) ≤ _
      push_cast
      have hprod : (N₁ : ℝ) * (N₂ : ℝ) ≤ ((3 * C_D + 1) * max 1 X_ratio) ^ 2 := by
        rw [sq]
        exact mul_le_mul hN₁_b hN₂_b (Nat.cast_nonneg N₂)
          (mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _)))
      rw [mul_pow, hmax_sq] at hprod
      have h1_le_m2 : (1 : ℝ) ≤ max 1 (ε ^ (-2 + 2 / G.p) / ((d : ℝ) ^ 2)) := le_max_left _ _
      dsimp [C_K]
      nlinarith only [hprod, h1_le_m2]
    exact ⟨R_d, fun _ => le_refl d, hRd_cov, hK_le⟩

/-- **Minimum Single-System Quantum Dimension `D(ε)` and Minimum Block Messages `K_d(ε)`**
    together with their Two-Sided Tight Asymptotic Scaling `Θ(ε^{-1 + 1/p})` and
    `Θ(max{1, ε^{-2 + 2/p} / d²})`. -/
def minSingleSystemDim (G : ContactOrderGeometry) (ε : ℝ) : ℕ :=
  sInf { D : ℕ | ∃ R : QuantumTransmissionRecord,
      R.K = 1 ∧ RecordCoversBox G ε R ∧ R.blockDim ⟨0, R.hK_pos⟩ = D }

def minBlockMessages (G : ContactOrderGeometry) (ε : ℝ) (d : ℕ) : ℕ :=
  sInf { K : ℕ | ∃ R : QuantumTransmissionRecord,
      (∀ ℓ : Fin R.K, R.blockDim ℓ ≤ d) ∧ RecordCoversBox G ε R ∧ R.K = K }

theorem contact_order_minimum_transmission_dimension_law (G : ContactOrderGeometry) :
    ∃ (ε₀ c_D C_D c_K C_K : ℝ),
      0 < ε₀ ∧ 0 < c_D ∧ 0 < C_D ∧ 0 < c_K ∧ 0 < C_K ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        (c_D * ε ^ (-1 + 1 / G.p) ≤ (minSingleSystemDim G ε : ℝ) ∧
         (minSingleSystemDim G ε : ℝ) ≤ 2 * C_D * ε ^ (-1 + 1 / G.p) + 2) ∧
        (∀ {d : ℕ}, 2 ≤ d →
          c_K * max 1 (ε ^ (-2 + 2 / G.p) / ((d : ℝ) ^ 2)) ≤ (minBlockMessages G ε d : ℝ) ∧
          (minBlockMessages G ε d : ℝ) ≤ C_K * max 1 (ε ^ (-2 + 2 / G.p) / ((d : ℝ) ^ 2))) := by
  rcases record_dimension_and_message_lower_bounds G with
    ⟨ε₀, c_D, c_K, hε₀, hcD, hcK, hlow⟩
  rcases dyadic_merged_axis_covering_upper_bounds G with
    ⟨C_D, C_K, hCD, hCK, hup⟩
  refine ⟨min ε₀ 1, c_D, C_D, c_K, C_K, lt_min hε₀ zero_lt_one, hcD, hCD, hcK, hCK, ?_⟩
  intro ε hε hε_min
  have hε_le0 : ε ≤ ε₀ := le_trans hε_min (min_le_left _ _)
  have hε_le1 : ε ≤ 1 := le_trans hε_min (min_le_right _ _)
  rcases hup hε hε_le1 with ⟨_, ⟨R₁, hR₁_K, hR₁_cov, hR₁_dim⟩, hup_d⟩
  constructor
  · -- Single-system `D(ε)` two-sided bounds
    let S_D : Set ℕ := { D : ℕ | ∃ R : QuantumTransmissionRecord,
        R.K = 1 ∧ RecordCoversBox G ε R ∧ R.blockDim ⟨0, R.hK_pos⟩ = D }
    have hS_ne : S_D.Nonempty := ⟨R₁.blockDim ⟨0, R₁.hK_pos⟩, R₁, hR₁_K, hR₁_cov, rfl⟩
    have hinf_mem : minSingleSystemDim G ε ∈ S_D := Nat.sInf_mem hS_ne
    rcases hinf_mem with ⟨R_opt, hR_opt_K, hR_opt_cov, hR_opt_D⟩
    have hD_low : c_D * ε ^ (-1 + 1 / G.p) ≤ (minSingleSystemDim G ε : ℝ) := by
      rw [← hR_opt_D]
      exact (hlow hε hε_le0 R_opt hR_opt_cov).1 hR_opt_K
    have hD_up : (minSingleSystemDim G ε : ℝ) ≤ 2 * C_D * ε ^ (-1 + 1 / G.p) + 2 := by
      have hle_nat : minSingleSystemDim G ε ≤ R₁.blockDim ⟨0, R₁.hK_pos⟩ :=
        Nat.sInf_le ⟨R₁, hR₁_K, hR₁_cov, rfl⟩
      exact le_trans (by exact_mod_cast hle_nat) hR₁_dim
    exact ⟨hD_low, hD_up⟩
  · -- Block-message `K_d(ε)` two-sided bounds for all `d ≥ 2`
    intro d hd
    rcases hup_d hd with ⟨R_d, hRd_dim, hRd_cov, hRd_K⟩
    let S_K : Set ℕ := { K : ℕ | ∃ R : QuantumTransmissionRecord,
        (∀ ℓ : Fin R.K, R.blockDim ℓ ≤ d) ∧ RecordCoversBox G ε R ∧ R.K = K }
    have hSK_ne : S_K.Nonempty := ⟨R_d.K, R_d, hRd_dim, hRd_cov, rfl⟩
    have hinf_mem : minBlockMessages G ε d ∈ S_K := Nat.sInf_mem hSK_ne
    rcases hinf_mem with ⟨R_opt, hR_opt_dim, hR_opt_cov, hR_opt_K⟩
    have hK_low : c_K * max 1 (ε ^ (-2 + 2 / G.p) / ((d : ℝ) ^ 2)) ≤
        (minBlockMessages G ε d : ℝ) := by
      rw [← hR_opt_K]
      exact (hlow hε hε_le0 R_opt hR_opt_cov).2 (by omega) hR_opt_dim
    have hK_up : (minBlockMessages G ε d : ℝ) ≤
        C_K * max 1 (ε ^ (-2 + 2 / G.p) / ((d : ℝ) ^ 2)) := by
      have hle_nat : minBlockMessages G ε d ≤ R_d.K :=
        Nat.sInf_le ⟨R_d, hRd_dim, hRd_cov, rfl⟩
      exact le_trans (by exact_mod_cast hle_nat) hRd_K
    exact ⟨hK_low, hK_up⟩

/-! ## 4. Explicit Zero-Intersection Quantum Realization for Every Even Contact Order `p = 2 m` -/

/-! ### 4A. Binomial Positive/Negative Splitting and Partition Polynomials `P_X, P_Y` -/

/-- Nonnegative even-index binomial coefficient of `(A - 1)^{2 m}`. -/
def binomPosCoeff (m k : ℕ) : ℝ :=
  if k % 2 = 0 then (Nat.choose (2 * m) k : ℝ) else 0

/-- Nonnegative odd-index binomial coefficient of `(A - 1)^{2 m}`. -/
def binomNegCoeff (m k : ℕ) : ℝ :=
  if k % 2 = 1 then (Nat.choose (2 * m) k : ℝ) else 0

lemma binomPosCoeff_nonneg (m k : ℕ) : 0 ≤ binomPosCoeff m k := by
  unfold binomPosCoeff
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_refl 0

lemma binomNegCoeff_nonneg (m k : ℕ) : 0 ≤ binomNegCoeff m k := by
  unfold binomNegCoeff
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_refl 0

lemma binomPos_sub_binomNeg (m k : ℕ) :
    binomPosCoeff m k - binomNegCoeff m k =
      (-1 : ℝ) ^ k * (Nat.choose (2 * m) k : ℝ) := by
  unfold binomPosCoeff binomNegCoeff
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · simp [h0]
    have hk_ev : k = 2 * (k / 2) := by omega
    conv_rhs => rw [hk_ev]
    rw [pow_mul, neg_one_sq, one_pow, one_mul, ← hk_ev]
  · simp [h1]
    have hk_odd : k = 2 * (k / 2) + 1 := by omega
    conv_rhs => rw [hk_odd]
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, ← hk_odd]

lemma sub_one_even_pow_eq_sum (m : ℕ) (A : ℝ) :
    (A - 1) ^ (2 * m) =
      ∑ k ∈ Finset.range (2 * m + 1),
        (binomPosCoeff m k - binomNegCoeff m k) * A ^ k := by
  rw [sub_eq_add_neg, add_pow]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [binomPos_sub_binomNeg]
  have hk_le : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsign : (-1 : ℝ) ^ (2 * m - k) = (-1 : ℝ) ^ k := by
    have hprod : (-1 : ℝ) ^ (2 * m - k) * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hk_le, pow_mul, neg_one_sq, one_pow]
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, show k + k = 2 * k by ring, pow_mul, neg_one_sq, one_pow]
    calc
      (-1 : ℝ) ^ (2 * m - k) = (-1 : ℝ) ^ (2 * m - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by
        rw [hsq, mul_one]
      _ = ((-1 : ℝ) ^ (2 * m - k) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k := by ring
      _ = (-1 : ℝ) ^ k := by rw [hprod, one_mul]
  rw [hsign]
  ring

/-- Nonnegative-coefficient polynomial `D_+(A, B)` in `(A - 1)^{2 m} + (B - 1)^{2 m} = D_+ - D_-`. -/
def polyDPlus (m : ℕ) (A B : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (2 * m + 1), binomPosCoeff m k * A ^ k) +
    (∑ k ∈ Finset.range (2 * m + 1), binomPosCoeff m k * B ^ k)

/-- Nonnegative-coefficient polynomial `D_-(A, B)` in `(A - 1)^{2 m} + (B - 1)^{2 m} = D_+ - D_-`. -/
def polyDMinus (m : ℕ) (A B : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (2 * m + 1), binomNegCoeff m k * A ^ k) +
    (∑ k ∈ Finset.range (2 * m + 1), binomNegCoeff m k * B ^ k)

/-- Source partition polynomial `P_X^{(2 m)}(A, B) = 1 + A + B + D_-(A, B)`. -/
def polyPX (m : ℕ) (A B : ℝ) : ℝ :=
  1 + A + B + polyDMinus m A B

/-- Target partition polynomial `P_Y^{(2 m)}(A, B) = 1 + A + B + D_+(A, B)`. -/
def polyPY (m : ℕ) (A B : ℝ) : ℝ :=
  1 + A + B + polyDPlus m A B

/-- Exact binomial splitting identity `D_+(A, B) - D_-(A, B) = (A - 1)^{2 m} + (B - 1)^{2 m}`
    and `P_Y(A, B) - P_X(A, B) = (A - 1)^{2 m} + (B - 1)^{2 m}`. -/
theorem polyDPlus_sub_polyDMinus_eq (m : ℕ) (A B : ℝ) :
    polyDPlus m A B - polyDMinus m A B = (A - 1) ^ (2 * m) + (B - 1) ^ (2 * m) ∧
    polyPY m A B - polyPX m A B = (A - 1) ^ (2 * m) + (B - 1) ^ (2 * m) := by
  have hd : polyDPlus m A B - polyDMinus m A B =
      (A - 1) ^ (2 * m) + (B - 1) ^ (2 * m) := by
    rw [sub_one_even_pow_eq_sum m A, sub_one_even_pow_eq_sum m B]
    unfold polyDPlus polyDMinus
    have hA : (∑ k ∈ Finset.range (2 * m + 1), binomPosCoeff m k * A ^ k) -
        (∑ k ∈ Finset.range (2 * m + 1), binomNegCoeff m k * A ^ k) =
        ∑ k ∈ Finset.range (2 * m + 1), (binomPosCoeff m k - binomNegCoeff m k) * A ^ k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hB : (∑ k ∈ Finset.range (2 * m + 1), binomPosCoeff m k * B ^ k) -
        (∑ k ∈ Finset.range (2 * m + 1), binomNegCoeff m k * B ^ k) =
        ∑ k ∈ Finset.range (2 * m + 1), (binomPosCoeff m k - binomNegCoeff m k) * B ^ k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    linarith only [hA, hB]
  refine ⟨hd, ?_⟩
  unfold polyPY polyPX
  linarith only [hd]

lemma polyPX_gt_one {m : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    1 < polyPX m A B := by
  unfold polyPX polyDMinus
  have h1 : 0 ≤ ∑ k ∈ Finset.range (2 * m + 1), binomNegCoeff m k * A ^ k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (binomNegCoeff_nonneg m k) (pow_nonneg (le_of_lt hA) k)
  have h2 : 0 ≤ ∑ k ∈ Finset.range (2 * m + 1), binomNegCoeff m k * B ^ k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (binomNegCoeff_nonneg m k) (pow_nonneg (le_of_lt hB) k)
  linarith only [hA, hB, h1, h2]

/-! ### 4B. Explicit `2 × 2` Labeled Pure-Pair + Orthogonal-Remainder Block Realization -/

/-- Number of active monomial slots `4 m + 3` (`0`: constant `1`, `1`: `A`, `2`: `B`,
    `3 + k` (`0 ≤ k ≤ 2 m`): `A^k` term of `D_±`, `2 m + 4 + k` (`0 ≤ k ≤ 2 m`): `B^k` term of `D_±`),
    plus `1` orthogonal remainder slot `4 m + 5`, for `4 m + 6` total `2 × 2` blocks
    (total Hilbert space dimension `d_m = 8 m + 12`). -/
abbrev evenContactNumBlocks (m : ℕ) : ℕ := 4 * m + 6

abbrev evenContactDim (m : ℕ) : ℕ :=
  ∑ _b : Fin (evenContactNumBlocks m), 2

/-- Exponents `(i, j)` of `A^i B^j` assigned to active slot `b ∈ {0, ..., 4 m + 4}`. -/
def activeExponents (m : ℕ) (b : ℕ) : ℕ × ℕ :=
  if b = 0 then (0, 0)
  else if b = 1 then (1, 0)
  else if b = 2 then (0, 1)
  else if b ≤ 2 * m + 3 then (b - 3, 0)
  else (0, b - (2 * m + 4))

/-- Nonnegative monomial coefficient `c_b` for `P_X` (`isY = false`) or `P_Y` (`isY = true`)
    on active slots `b < 4 m + 5`. -/
def activeCoeff (m : ℕ) (isY : Bool) (b : ℕ) : ℝ :=
  if b = 0 then 1
  else if b = 1 then 1
  else if b = 2 then 1
  else if b ≤ 2 * m + 3 then
    if isY then binomPosCoeff m (b - 3) else binomNegCoeff m (b - 3)
  else if b ≤ 4 * m + 4 then
    if isY then binomPosCoeff m (b - (2 * m + 4)) else binomNegCoeff m (b - (2 * m + 4))
  else 0

lemma activeCoeff_nonneg (m : ℕ) (isY : Bool) (b : ℕ) :
    0 ≤ activeCoeff m isY b := by
  unfold activeCoeff
  split_ifs <;> first | exact binomPosCoeff_nonneg _ _ | exact binomNegCoeff_nonneg _ _ | norm_num

lemma activeExponents_bounds {m : ℕ} (hm : 1 ≤ m) {b : ℕ} (hb : b < 4 * m + 5) :
    (activeExponents m b).1 ≤ 2 * m ∧ (activeExponents m b).2 ≤ 2 * m := by
  unfold activeExponents
  split_ifs <;> constructor <;> dsimp <;> omega

lemma sum_active_monomials_eq_poly (m : ℕ) (isY : Bool) (A B : ℝ) :
    (∑ b ∈ Finset.range (4 * m + 5),
      activeCoeff m isY b * A ^ (activeExponents m b).1 * B ^ (activeExponents m b).2) =
    if isY then polyPY m A B else polyPX m A B := by
  -- Split `Finset.range (4 * m + 5)` into `{0, 1, 2}`, `3 + range (2 * m + 1)`, and `(2 * m + 4) + range (2 * m + 1)`
  have hsplit1 : (∑ b ∈ Finset.range (4 * m + 5),
      activeCoeff m isY b * A ^ (activeExponents m b).1 * B ^ (activeExponents m b).2) =
      (∑ b ∈ Finset.range 3,
        activeCoeff m isY b * A ^ (activeExponents m b).1 * B ^ (activeExponents m b).2) +
      (∑ k ∈ Finset.range (2 * m + 1),
        activeCoeff m isY (3 + k) * A ^ (activeExponents m (3 + k)).1 *
          B ^ (activeExponents m (3 + k)).2) +
      (∑ k ∈ Finset.range (2 * m + 1),
        activeCoeff m isY ((2 * m + 4) + k) * A ^ (activeExponents m ((2 * m + 4) + k)).1 *
          B ^ (activeExponents m ((2 * m + 4) + k)).2) := by
    have h1 := Finset.sum_range_add
      (fun b => activeCoeff m isY b * A ^ (activeExponents m b).1 * B ^ (activeExponents m b).2)
      (2 * m + 4) (2 * m + 1)
    have h2 := Finset.sum_range_add
      (fun b => activeCoeff m isY b * A ^ (activeExponents m b).1 * B ^ (activeExponents m b).2)
      3 (2 * m + 1)
    have hn1 : (2 * m + 4) + (2 * m + 1) = 4 * m + 5 := by omega
    have hn2 : 3 + (2 * m + 1) = 2 * m + 4 := by omega
    rw [hn1] at h1
    rw [hn2] at h2
    linarith only [h1, h2]
  rw [hsplit1]
  have hhead : (∑ b ∈ Finset.range 3,
      activeCoeff m isY b * A ^ (activeExponents m b).1 * B ^ (activeExponents m b).2) =
      1 + A + B := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [activeCoeff, activeExponents]
  have hmid : (∑ k ∈ Finset.range (2 * m + 1),
      activeCoeff m isY (3 + k) * A ^ (activeExponents m (3 + k)).1 *
        B ^ (activeExponents m (3 + k)).2) =
      ∑ k ∈ Finset.range (2 * m + 1),
        (if isY then binomPosCoeff m k else binomNegCoeff m k) * A ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hne1 : 3 + k ≠ 1 := by omega
    have hne2 : 3 + k ≠ 2 := by omega
    have hle : 3 + k ≤ 2 * m + 3 := by omega
    have hsub : 3 + k - 3 = k := by omega
    simp [activeCoeff, activeExponents, hne1, hne2, hle, hsub]
  have htail : (∑ k ∈ Finset.range (2 * m + 1),
      activeCoeff m isY ((2 * m + 4) + k) * A ^ (activeExponents m ((2 * m + 4) + k)).1 *
        B ^ (activeExponents m ((2 * m + 4) + k)).2) =
      ∑ k ∈ Finset.range (2 * m + 1),
        (if isY then binomPosCoeff m k else binomNegCoeff m k) * B ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hne1 : (2 * m + 4) + k ≠ 1 := by omega
    have hne2 : (2 * m + 4) + k ≠ 2 := by omega
    have hnot_le1 : ¬ ((2 * m + 4) + k ≤ 2 * m + 3) := by omega
    have hle2 : (2 * m + 4) + k ≤ 4 * m + 4 := by omega
    have hsub : (2 * m + 4) + k - (2 * m + 4) = k := by omega
    simp [activeCoeff, activeExponents, hne1, hne2, hnot_le1, hle2, hsub]
  rw [hhead, hmid, htail]
  cases isY <;> simp [polyPX, polyPY, polyDPlus, polyDMinus, add_assoc]

/-- Normalization weight factor `λ_m = 1 / (16 * 4^{2 m}) > 0` ensuring total active weights `< 1`
    in both hypothesis rows of `X^{(2 m)}` and `Y^{(2 m)}`. -/
def evenContactLambda (m : ℕ) : ℝ :=
  1 / (16 * (4 : ℝ) ^ (2 * m))

lemma evenContactLambda_pos (m : ℕ) : 0 < evenContactLambda m := by
  unfold evenContactLambda; positivity

/-- Row-`0` weight `α_b` on active slot `b`: `λ_m * c_b * 4^i * 2^{-i - j}`. -/
def activeWeight0 (m : ℕ) (isY : Bool) (b : ℕ) : ℝ :=
  let ij := activeExponents m b
  evenContactLambda m * activeCoeff m isY b * (4 : ℝ) ^ ij.1 *
    ((1 / 2 : ℝ)) ^ (ij.1 + ij.2)

/-- Row-`1` weight `β_b` on active slot `b`: `λ_m * c_b * 2^{-i - j}`. -/
def activeWeight1 (m : ℕ) (isY : Bool) (b : ℕ) : ℝ :=
  let ij := activeExponents m b
  evenContactLambda m * activeCoeff m isY b * ((1 / 2 : ℝ)) ^ (ij.1 + ij.2)

/-- Pure-state squared overlap `γ_b = 2^{-(2 m + 1 - j)} ∈ (0, 1/2]` on active slot `b`. -/
def activeOverlapSq (m : ℕ) (b : ℕ) : ℝ :=
  ((1 / 2 : ℝ)) ^ (2 * m + 1 - (activeExponents m b).2)

lemma activeWeight0_nonneg (m : ℕ) (isY : Bool) (b : ℕ) :
    0 ≤ activeWeight0 m isY b :=
  mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (evenContactLambda_pos m))
    (activeCoeff_nonneg m isY b)) (pow_nonneg (by norm_num) _)) (pow_nonneg (by norm_num) _)

lemma activeWeight1_nonneg (m : ℕ) (isY : Bool) (b : ℕ) :
    0 ≤ activeWeight1 m isY b :=
  mul_nonneg (mul_nonneg (le_of_lt (evenContactLambda_pos m))
    (activeCoeff_nonneg m isY b)) (pow_nonneg (by norm_num) _)

lemma activeOverlapSq_bounds {m : ℕ} (hm : 1 ≤ m) {b : ℕ} (hb : b < 4 * m + 5) :
    0 < activeOverlapSq m b ∧ activeOverlapSq m b ≤ 1 / 2 := by
  unfold activeOverlapSq
  have hj_le : (activeExponents m b).2 ≤ 2 * m := (activeExponents_bounds hm hb).2
  have hexp_ge1 : 1 ≤ 2 * m + 1 - (activeExponents m b).2 := by omega
  refine ⟨pow_pos (by norm_num) _, ?_⟩
  have h1 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hexp_ge1
  simpa using h1

lemma sum_activeWeights_pos_and_lt_one {m : ℕ} (hm : 1 ≤ m) (isY : Bool) :
    (0 < ∑ b ∈ Finset.range (4 * m + 5), activeWeight0 m isY b ∧
     (∑ b ∈ Finset.range (4 * m + 5), activeWeight0 m isY b) < 1) ∧
    (0 < ∑ b ∈ Finset.range (4 * m + 5), activeWeight1 m isY b ∧
     (∑ b ∈ Finset.range (4 * m + 5), activeWeight1 m isY b) < 1) := by
  -- Positivity from `b = 0` (`c_0 = 1, i = j = 0`)
  have hb0_mem : (0 : ℕ) ∈ Finset.range (4 * m + 5) := Finset.mem_range.mpr (by omega)
  have hw0_pos : 0 < activeWeight0 m isY 0 := by
    unfold activeWeight0 activeCoeff activeExponents
    simp only [↓reduceIte, pow_zero, add_zero, mul_one]
    exact evenContactLambda_pos m
  have hw1_pos : 0 < activeWeight1 m isY 0 := by
    unfold activeWeight1 activeCoeff activeExponents
    simp only [↓reduceIte, add_zero, pow_zero, mul_one]
    exact evenContactLambda_pos m
  have hsum0_pos : 0 < ∑ b ∈ Finset.range (4 * m + 5), activeWeight0 m isY b :=
    lt_of_lt_of_le hw0_pos
      (Finset.single_le_sum (fun b _ => activeWeight0_nonneg m isY b) hb0_mem)
  have hsum1_pos : 0 < ∑ b ∈ Finset.range (4 * m + 5), activeWeight1 m isY b :=
    lt_of_lt_of_le hw1_pos
      (Finset.single_le_sum (fun b _ => activeWeight1_nonneg m isY b) hb0_mem)
  -- Upper bound via `sum_active_monomials_eq_poly`:
  have hpow_comb : ∀ b ∈ Finset.range (4 * m + 5),
      (4 : ℝ) ^ (activeExponents m b).1 *
        ((1 / 2 : ℝ)) ^ ((activeExponents m b).1 + (activeExponents m b).2) ≤
      (2 : ℝ) ^ (2 * m) := by
    intro b hb
    have hi_le : (activeExponents m b).1 ≤ 2 * m :=
      (activeExponents_bounds hm (Finset.mem_range.mp hb)).1
    rw [pow_add, ← mul_assoc]
    have h4_half : (4 : ℝ) ^ (activeExponents m b).1 *
        ((1 / 2 : ℝ)) ^ (activeExponents m b).1 = (2 : ℝ) ^ (activeExponents m b).1 := by
      rw [← mul_pow]; norm_num
    rw [h4_half]
    have h2_le : (2 : ℝ) ^ (activeExponents m b).1 ≤ (2 : ℝ) ^ (2 * m) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi_le
    have hh_le1 : ((1 / 2 : ℝ)) ^ (activeExponents m b).2 ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith only [h2_le, hh_le1, show (0 : ℝ) ≤ (2 : ℝ) ^ (activeExponents m b).1 from pow_nonneg (by norm_num) _]
  have hpoly11_le : (if isY then polyPY m 1 1 else polyPX m 1 1) ≤
      5 * (2 : ℝ) ^ (2 * m) := by
    have hsum_choose : (∑ k ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) k : ℝ)) =
        (2 : ℝ) ^ (2 * m) := by
      have hnat := Nat.sum_range_choose (2 * m)
      exact_mod_cast hnat
    have hpos_le : (∑ k ∈ Finset.range (2 * m + 1), binomPosCoeff m k * (1 : ℝ) ^ k) ≤
        (2 : ℝ) ^ (2 * m) := by
      rw [← hsum_choose]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [one_pow, mul_one]
      unfold binomPosCoeff; split_ifs
      · exact le_refl _
      · exact Nat.cast_nonneg _
    have hneg_le : (∑ k ∈ Finset.range (2 * m + 1), binomNegCoeff m k * (1 : ℝ) ^ k) ≤
        (2 : ℝ) ^ (2 * m) := by
      rw [← hsum_choose]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [one_pow, mul_one]
      unfold binomNegCoeff; split_ifs
      · exact le_refl _
      · exact Nat.cast_nonneg _
    have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    cases isY <;> dsimp [polyPY, polyPX, polyDPlus, polyDMinus] <;>
      linarith only [hpos_le, hneg_le, h2m_ge1]
  have hsum0_bound : (∑ b ∈ Finset.range (4 * m + 5), activeWeight0 m isY b) ≤ 5 / 16 := by
    have h1 : (∑ b ∈ Finset.range (4 * m + 5), activeWeight0 m isY b) ≤
        evenContactLambda m * (2 : ℝ) ^ (2 * m) *
          (∑ b ∈ Finset.range (4 * m + 5),
            activeCoeff m isY b * (1 : ℝ) ^ (activeExponents m b).1 *
              (1 : ℝ) ^ (activeExponents m b).2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      unfold activeWeight0
      simp only [one_pow, mul_one]
      have hlc_nn : 0 ≤ evenContactLambda m * activeCoeff m isY b :=
        mul_nonneg (le_of_lt (evenContactLambda_pos m)) (activeCoeff_nonneg m isY b)
      have hm := mul_le_mul_of_nonneg_left (hpow_comb b hb) hlc_nn
      calc
        evenContactLambda m * activeCoeff m isY b * (4 : ℝ) ^ (activeExponents m b).1 *
            ((1 / 2 : ℝ)) ^ ((activeExponents m b).1 + (activeExponents m b).2)
            = (evenContactLambda m * activeCoeff m isY b) *
                ((4 : ℝ) ^ (activeExponents m b).1 *
                  ((1 / 2 : ℝ)) ^ ((activeExponents m b).1 + (activeExponents m b).2)) := by ring
        _ ≤ (evenContactLambda m * activeCoeff m isY b) * (2 : ℝ) ^ (2 * m) := hm
        _ = evenContactLambda m * (2 : ℝ) ^ (2 * m) * activeCoeff m isY b := by ring
    rw [sum_active_monomials_eq_poly] at h1
    have h2 : evenContactLambda m * (2 : ℝ) ^ (2 * m) * (5 * (2 : ℝ) ^ (2 * m)) = 5 / 16 := by
      unfold evenContactLambda
      have h24 : (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ (2 * m) := by
        rw [← mul_pow]; norm_num
      have h4_ne : (4 : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (by norm_num)
      calc
        (1 / (16 * (4 : ℝ) ^ (2 * m))) * (2 : ℝ) ^ (2 * m) * (5 * (2 : ℝ) ^ (2 * m))
            = 5 * ((2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (2 * m)) / (16 * (4 : ℝ) ^ (2 * m)) := by ring
        _ = 5 * (4 : ℝ) ^ (2 * m) / (16 * (4 : ℝ) ^ (2 * m)) := by rw [h24]
        _ = 5 / 16 := by field_simp [h4_ne]
    have hfac_nn : 0 ≤ evenContactLambda m * (2 : ℝ) ^ (2 * m) :=
      mul_nonneg (le_of_lt (evenContactLambda_pos m)) (pow_nonneg (by norm_num) _)
    have hm := mul_le_mul_of_nonneg_left hpoly11_le hfac_nn
    linarith only [h1, hm, h2]
  have hsum1_bound : (∑ b ∈ Finset.range (4 * m + 5), activeWeight1 m isY b) ≤ 5 / 16 := by
    refine le_trans (Finset.sum_le_sum fun b _ => ?_) hsum0_bound
    unfold activeWeight1 activeWeight0
    have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ (activeExponents m b).1 :=
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
    have hlc_nn : 0 ≤ evenContactLambda m * activeCoeff m isY b :=
      mul_nonneg (le_of_lt (evenContactLambda_pos m)) (activeCoeff_nonneg m isY b)
    have hh_nn : 0 ≤ ((1 / 2 : ℝ)) ^ ((activeExponents m b).1 + (activeExponents m b).2) :=
      pow_nonneg (by norm_num) _
    have hm1 := mul_le_mul_of_nonneg_left h4_ge1 hlc_nn
    rw [mul_one] at hm1
    exact mul_le_mul_of_nonneg_right hm1 hh_nn
  exact ⟨⟨hsum0_pos, by linarith only [hsum0_bound]⟩, ⟨hsum1_pos, by linarith only [hsum1_bound]⟩⟩

/-- Unit vector `e₀ = (1, 0) ∈ ℂ²` for row-`0` pure states. -/
def vec2E0 : Fin 2 → ℂ := fun k => if k.1 = 0 then 1 else 0

/-- Unit vector `e₁ = (0, 1) ∈ ℂ²` for the row-`1` orthogonal remainder state. -/
def vec2E1 : Fin 2 → ℂ := fun k => if k.1 = 1 then 1 else 0

/-- Tilted unit vector `(√γ, √(1 - γ)) ∈ ℂ²` (`0 ≤ γ ≤ 1`) with `|⟨e₀, φ(γ)⟩|² = γ`. -/
def vec2Tilted (γ : ℝ) : Fin 2 → ℂ :=
  fun k => if k.1 = 0 then (Real.sqrt γ : ℂ) else (Real.sqrt (1 - γ) : ℂ)

lemma normSqVec_vec2E0 : normSqVec vec2E0 = 1 := by
  unfold normSqVec vec2E0
  rw [Fin.sum_univ_two]
  simp

lemma normSqVec_vec2E1 : normSqVec vec2E1 = 1 := by
  unfold normSqVec vec2E1
  rw [Fin.sum_univ_two]
  simp

lemma normSqVec_vec2Tilted {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    normSqVec (vec2Tilted γ) = 1 := by
  simp only [normSqVec, vec2Tilted, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    ↓reduceIte, one_ne_zero, Complex.normSq_ofReal]
  have hs1 : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt h0
  have hs2 : Real.sqrt (1 - γ) * Real.sqrt (1 - γ) = 1 - γ :=
    Real.mul_self_sqrt (sub_nonneg.mpr h1)
  linarith only [hs1, hs2]

/-- `2 × 2` matrix block on slot `b ∈ Fin (4 m + 6)` for experiment `isY ∈ {false, true}`
    and hypothesis row `i ∈ Fin 2`. -/
def evenContactBlockMat (m : ℕ) (isY : Bool) (i : Fin 2)
    (b : Fin (evenContactNumBlocks m)) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b.1 < 4 * m + 5 then
    if i.1 = 0 then
      ((activeWeight0 m isY b.1 : ℝ) : ℂ) • rankOneProj vec2E0
    else
      ((activeWeight1 m isY b.1 : ℝ) : ℂ) • rankOneProj (vec2Tilted (activeOverlapSq m b.1))
  else
    if i.1 = 0 then
      (((1 - ∑ k ∈ Finset.range (4 * m + 5), activeWeight0 m isY k : ℝ) : ℂ)) •
        rankOneProj vec2E0
    else
      (((1 - ∑ k ∈ Finset.range (4 * m + 5), activeWeight1 m isY k : ℝ) : ℂ)) •
        rankOneProj vec2E1

/-- Explicit `2 m`-th contact-order source experiment `X^{(2 m)} : Experiment 2 (evenContactDim m)`. -/
def evenContactExpX (m : ℕ) : Experiment 2 (evenContactDim m) :=
  fun i => directSumMat (fun _ : Fin (evenContactNumBlocks m) => 2)
    (evenContactBlockMat m false i)

/-- Explicit `2 m`-th contact-order target experiment `Y^{(2 m)} : Experiment 2 (evenContactDim m)`. -/
def evenContactExpY (m : ℕ) : Experiment 2 (evenContactDim m) :=
  fun i => directSumMat (fun _ : Fin (evenContactNumBlocks m) => 2)
    (evenContactBlockMat m true i)

/-! ### 4C. Direct-Sum Spectral Functional Evaluation on `2 × 2` Rank-One Blocks -/

private lemma mat_sum_apply_local {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    (∑ x ∈ s, f x) a b = ∑ x ∈ s, f x a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Matrix.add_apply, ih, Finset.sum_insert hx]

private lemma sum_sigma_univ_local {B_num : ℕ} {D : Fin B_num → ℕ}
    (g : (Σ b : Fin B_num, Fin (D b)) → ℝ) :
    (∑ p : (Σ b : Fin B_num, Fin (D b)), g p) =
      ∑ b : Fin B_num, ∑ k : Fin (D b), g ⟨b, k⟩ := by
  simpa using (Fintype.sum_sigma (f := g))

private lemma directSumMat_diagonal {B_num : ℕ} (D : Fin B_num → ℕ)
    (fn : ∀ b : Fin B_num, Fin (D b) → ℝ) :
    directSumMat D (fun b => Matrix.diagonal (fun k => (fn b k : ℂ))) =
      Matrix.diagonal (fun p =>
        (fn ((finSigmaEquiv D).symm p).1 ((finSigmaEquiv D).symm p).2 : ℂ)) := by
  ext p q
  unfold directSumMat
  rw [mat_sum_apply_local]
  rcases hsp : (finSigmaEquiv D).symm p with ⟨bp, kp⟩
  rcases hsq : (finSigmaEquiv D).symm q with ⟨bq, kq⟩
  by_cases hpq : p = q
  · subst hpq
    have hpair : (⟨bp, kp⟩ : Σ b, Fin (D b)) = ⟨bq, kq⟩ := hsp.symm.trans hsq
    cases hpair
    rw [Matrix.diagonal_apply_eq]
    have hfn_eq : (fun x : Σ b, Fin (D b) => fn x.1 x.2) ((finSigmaEquiv D).symm p) =
        fn bp kp :=
      congrArg (fun x : Σ b, Fin (D b) => fn x.1 x.2) hsp
    dsimp only at hfn_eq
    rw [Finset.sum_eq_single bp]
    · simp only [Matrix.mul_apply, Matrix.diagonal_apply, conjTranspose_apply,
        blockIso, Matrix.of_apply, hsp]
      rw [Finset.sum_eq_single kp]
      · simp only [↓reduceIte, star_one, mul_one]
        rw [Finset.sum_eq_single kp]
        · simp [hfn_eq]
        · intro k _ hk; simp [Ne.symm hk]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · intro k _ hk
        have hne : (⟨bp, kp⟩ : Σ b, Fin (D b)) ≠ ⟨bp, k⟩ :=
          fun h => hk (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro b _ hb
      simp only [Matrix.mul_apply, conjTranspose_apply, blockIso, Matrix.of_apply, hsp]
      refine Finset.sum_eq_zero fun k₁ _ => ?_
      have hne : (⟨bp, kp⟩ : Σ b', Fin (D b')) ≠ ⟨b, k₁⟩ :=
        fun h => hb (congrArg Sigma.fst h).symm
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · rw [Matrix.diagonal_apply_ne _ hpq]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, conjTranspose_apply,
      blockIso, Matrix.of_apply, hsp, hsq]
    refine Finset.sum_eq_zero fun k₂ _ => ?_
    by_cases hq : (⟨bq, kq⟩ : Σ b', Fin (D b')) = ⟨b, k₂⟩
    · simp only [hq, ↓reduceIte, star_one, mul_one]
      refine Finset.sum_eq_zero fun k₁ _ => ?_
      by_cases hk : k₁ = k₂
      · subst hk
        have hp_ne : (⟨bp, kp⟩ : Σ b', Fin (D b')) ≠ ⟨b, k₁⟩ := by
          intro hp
          apply hpq
          exact (finSigmaEquiv D).symm.injective
            (hsp.trans (hp.trans (hq.symm.trans hsq.symm)))
        simp [hp_ne]
      · simp [hk]
    · simp [hq]

private lemma rankOneProj_unit_rpow {v : Fin 2 → ℂ} (hv : normSqVec v = 1)
    {w : ℝ} (hw : 0 ≤ w) (s : ℝ) :
    matPosRpow (((w : ℝ) : ℂ) • rankOneProj v) s =
      (((if 0 < w then w ^ s else 0 : ℝ) : ℂ)) • rankOneProj v := by
  let v_perp : Fin 2 → ℂ := fun k => if k.1 = 0 then -star (v 1) else star (v 0)
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun r c => if c.1 = 0 then v r else v_perp r
  have hv_sum : Complex.normSq (v 0) + Complex.normSq (v 1) = 1 := by
    simpa [normSqVec, Fin.sum_univ_two] using hv
  have hU : Uᴴ * U = 1 := by
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases a <;> fin_cases b
    · simp only [conjTranspose_apply, U, Matrix.of_apply, ↓reduceIte]
      rw [conj_mul_self_eq_normSq, conj_mul_self_eq_normSq, ← Complex.ofReal_add, hv_sum,
        Complex.ofReal_one]
    · simp only [conjTranspose_apply, U, v_perp, Matrix.of_apply, Fin.val_zero, Fin.val_one,
        Fin.mk.injEq, zero_ne_one, one_ne_zero, ↓reduceIte]
      ring
    · simp only [conjTranspose_apply, U, v_perp, Matrix.of_apply, Fin.val_zero, Fin.val_one,
        Fin.mk.injEq, one_ne_zero, ↓reduceIte, star_neg, star_star]
      ring
    · simp only [conjTranspose_apply, U, v_perp, Matrix.of_apply, Fin.val_zero, Fin.val_one,
        ↓reduceIte, one_ne_zero, star_neg, star_star]
      rw [neg_mul_neg, self_mul_conj_eq_normSq, self_mul_conj_eq_normSq,
        add_comm, ← Complex.ofReal_add, hv_sum, Complex.ofReal_one]
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mpr hU
  have hproj_diag : rankOneProj v =
      U * Matrix.diagonal (fun k : Fin 2 => ((if k.1 = 0 then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ := by
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      conjTranspose_apply, U, v_perp, Matrix.of_apply, rankOneProj, outerMat,
      Fin.val_zero, Fin.val_one, ↓reduceIte, zero_ne_one, one_ne_zero,
      Complex.ofReal_one, Complex.ofReal_zero]
    ring
  have hM_diag : ((w : ℝ) : ℂ) • rankOneProj v =
      U * Matrix.diagonal (fun k : Fin 2 => ((if k.1 = 0 then w else 0 : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hproj_diag]
    rw [conj_unitary_diag_smul]
    congr 2
    apply congrArg Matrix.diagonal
    funext k
    fin_cases k <;> simp
  have hMH : (((w : ℝ) : ℂ) • rankOneProj v).IsHermitian :=
    ((isPSD_rankOneProj v).smul_real hw).1
  rw [matPosRpow_eq_of_unitary_diag hMH hU hUU
    (fun k : Fin 2 => if k.1 = 0 then w else 0) hM_diag s]
  conv_rhs => rw [hproj_diag]
  rw [conj_unitary_diag_smul]
  congr 2
  apply congrArg Matrix.diagonal
  funext k
  fin_cases k <;> simp

private lemma matPosRpow_directSumMat_two {B_num : ℕ}
    {M : ∀ _b : Fin B_num, Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ b : Fin B_num, IsPSD (M b)) (s : ℝ) :
    matPosRpow (directSumMat (fun _ : Fin B_num => 2) M) s =
      directSumMat (fun _ : Fin B_num => 2) (fun b => matPosRpow (M b) s) := by
  let D : Fin B_num → ℕ := fun _ => 2
  let U_b : ∀ b : Fin B_num, Matrix (Fin 2) (Fin 2) ℂ :=
    fun b => (hM b).1.eigenvectorUnitary
  have hUb : ∀ b : Fin B_num, (U_b b)ᴴ * U_b b = 1 :=
    fun b => unitary_conjTranspose_mul (hM b).1.eigenvectorUnitary
  have hUUb : ∀ b : Fin B_num, U_b b * (U_b b)ᴴ = 1 :=
    fun b => unitary_mul_conjTranspose (hM b).1.eigenvectorUnitary
  let U_big : Matrix (Fin (∑ b : Fin B_num, D b)) (Fin (∑ b : Fin B_num, D b)) ℂ :=
    directSumMat D U_b
  have hU_big_H : U_bigᴴ = directSumMat D (fun b => (U_b b)ᴴ) := by
    unfold U_big directSumMat
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hdirect_one : directSumMat D (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    unfold directSumMat
    simp only [Matrix.mul_one]
    exact sum_blockIso_mul_conjTranspose D
  have hU_big : U_bigᴴ * U_big = 1 := by
    dsimp [U_big]
    rw [hU_big_H, directSumMat_mul]
    simp_rw [hUb]
    exact hdirect_one
  have hUU_big : U_big * U_bigᴴ = 1 := by
    dsimp [U_big]
    rw [hU_big_H, directSumMat_mul]
    simp_rw [hUUb]
    exact hdirect_one
  let e := finSigmaEquiv D
  let μ : Fin (∑ b : Fin B_num, D b) → ℝ :=
    fun p => (hM (e.symm p).1).1.eigenvalues (e.symm p).2
  have hdiag_eq : ∀ fn : (∀ b : Fin B_num, Fin 2 → ℝ),
      directSumMat D (fun b => Matrix.diagonal (fun k => (fn b k : ℂ))) =
        Matrix.diagonal (fun p => (fn (e.symm p).1 (e.symm p).2 : ℂ)) :=
    fun fn => directSumMat_diagonal D fn
  have hM_spec : directSumMat D M =
      U_big * Matrix.diagonal (fun p => (μ p : ℂ)) * U_bigᴴ := by
    rw [← hdiag_eq (fun b k => (hM b).1.eigenvalues k)]
    dsimp [U_big]
    rw [hU_big_H, directSumMat_mul, directSumMat_mul]
    congr 1; funext b
    exact isHermitian_spectral_eq (hM b).1
  rw [matPosRpow_eq_of_unitary_diag (isPSD_directSumMat hM).1 hU_big hUU_big μ hM_spec s]
  dsimp [μ]
  rw [← hdiag_eq (fun b k => if 0 < (hM b).1.eigenvalues k then
    ((hM b).1.eigenvalues k) ^ s else 0)]
  dsimp [U_big]
  rw [hU_big_H, directSumMat_mul, directSumMat_mul]
  congr 1; funext b
  exact (matPosRpow_eq_of_unitary_diag (hM b).1 (hUb b) (hUUb b)
    (hM b).1.eigenvalues (isHermitian_spectral_eq (hM b).1) s).symm

/-- Each block `evenContactBlockMat m isY i b` is positive semidefinite. -/
lemma isPSD_evenContactBlockMat {m : ℕ} (hm : 1 ≤ m) (isY : Bool) (i : Fin 2)
    (b : Fin (evenContactNumBlocks m)) :
    IsPSD (evenContactBlockMat m isY i b) := by
  unfold evenContactBlockMat
  rcases sum_activeWeights_pos_and_lt_one hm isY with ⟨⟨_, hlt0⟩, ⟨_, hlt1⟩⟩
  split_ifs
  · exact (isPSD_rankOneProj _).smul_real (activeWeight0_nonneg m isY b.1)
  · exact (isPSD_rankOneProj _).smul_real (activeWeight1_nonneg m isY b.1)
  · exact (isPSD_rankOneProj _).smul_real (sub_nonneg.mpr (le_of_lt hlt0))
  · exact (isPSD_rankOneProj _).smul_real (sub_nonneg.mpr (le_of_lt hlt1))

/-- Both `X^{(2 m)}` and `Y^{(2 m)}` are valid pairwise non-orthogonal experiments! -/
theorem isPairwiseNonOrthogonal_evenContact {m : ℕ} (hm : 1 ≤ m) (isY : Bool) :
    let E : Experiment 2 (evenContactDim m) :=
      if isY then evenContactExpY m else evenContactExpX m
    IsValidExperiment E ∧ IsPairwiseNonOrthogonal E := by
  let D : Fin (evenContactNumBlocks m) → ℕ := fun _ => 2
  let E : Experiment 2 (evenContactDim m) :=
    fun i => directSumMat D (evenContactBlockMat m isY i)
  have hE_eq : (if isY then evenContactExpY m else evenContactExpX m) = E := by
    cases isY <;> rfl
  rw [hE_eq]
  rcases sum_activeWeights_pos_and_lt_one hm isY with ⟨⟨_, hlt0⟩, ⟨_, hlt1⟩⟩
  have htr_proj0 : Matrix.trace (rankOneProj vec2E0) = 1 := by
    unfold rankOneProj; rw [trace_outerMat, innerVec_self, normSqVec_vec2E0, Complex.ofReal_one]
  have htr_proj1 : Matrix.trace (rankOneProj vec2E1) = 1 := by
    unfold rankOneProj; rw [trace_outerMat, innerVec_self, normSqVec_vec2E1, Complex.ofReal_one]
  have hvalid : IsValidExperiment E := by
    intro i
    refine ⟨isPSD_directSumMat (fun b => isPSD_evenContactBlockMat hm isY i b), ?_⟩
    rw [trace_directSumMat]
    have hsplit : (∑ b : Fin (evenContactNumBlocks m),
        Matrix.trace (evenContactBlockMat m isY i b)) =
        (∑ b ∈ Finset.range (4 * m + 5),
          if i.1 = 0 then ((activeWeight0 m isY b : ℝ) : ℂ)
          else ((activeWeight1 m isY b : ℝ) : ℂ)) +
        (if i.1 = 0 then
          (((1 - ∑ k ∈ Finset.range (4 * m + 5), activeWeight0 m isY k : ℝ) : ℂ))
        else
          (((1 - ∑ k ∈ Finset.range (4 * m + 5), activeWeight1 m isY k : ℝ) : ℂ))) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hblt : (Fin.castSucc b).1 < 4 * m + 5 := b.2
        unfold evenContactBlockMat
        simp only [hblt, ↓reduceIte]
        by_cases hi0 : i.1 = 0
        · simp [hi0, trace_smul, htr_proj0]
        · simp only [hi0, ↓reduceIte, trace_smul]
          have hγ := activeOverlapSq_bounds hm b.2
          have htr_tilt : Matrix.trace (rankOneProj (vec2Tilted (activeOverlapSq m b.1))) = 1 := by
            unfold rankOneProj
            rw [trace_outerMat, innerVec_self,
              normSqVec_vec2Tilted (le_of_lt hγ.1) (le_trans hγ.2 (by norm_num)),
              Complex.ofReal_one]
          simp [htr_tilt]
      · have hnot : ¬ ((Fin.last (4 * m + 5)).1 < 4 * m + 5) := Nat.lt_irrefl _
        unfold evenContactBlockMat
        simp only [hnot, ↓reduceIte]
        by_cases hi0 : i.1 = 0 <;> simp [hi0, trace_smul, htr_proj0, htr_proj1]
    rw [hsplit]
    by_cases hi0 : i.1 = 0 <;> simp only [hi0, ↓reduceIte] <;> push_cast <;> ring
  have hd_pos : 0 < evenContactDim m := by
    change 0 < ∑ _b : Fin (4 * m + 6), 2
    simp
  refine ⟨hvalid, ⟨hd_pos, hvalid, fun i₁ i₂ => ?_⟩⟩
  dsimp [E]
  rw [directSumMat_mul, trace_directSumMat, Complex.re_sum]
  let b₀ : Fin (evenContactNumBlocks m) := ⟨0, by unfold evenContactNumBlocks; omega⟩
  have hb₀_pos : 0 < (Matrix.trace (evenContactBlockMat m isY i₁ b₀ *
      evenContactBlockMat m isY i₂ b₀)).re := by
    have hlt_b0 : b₀.1 < 4 * m + 5 := by dsimp [b₀]; omega
    have hw0_pos : 0 < activeWeight0 m isY 0 := by
      unfold activeWeight0 activeCoeff activeExponents; simp [evenContactLambda_pos m]
    have hw1_pos : 0 < activeWeight1 m isY 0 := by
      unfold activeWeight1 activeCoeff activeExponents; simp [evenContactLambda_pos m]
    have hγ0 : 0 < activeOverlapSq m 0 ∧ activeOverlapSq m 0 ≤ 1 / 2 :=
      activeOverlapSq_bounds hm hlt_b0
    have hin1 : innerVec vec2E0 (vec2Tilted (activeOverlapSq m 0)) =
        (Real.sqrt (activeOverlapSq m 0) : ℂ) := by
      unfold innerVec dotProduct vec2E0 vec2Tilted
      rw [Fin.sum_univ_two]; simp
    have hin2 : innerVec (vec2Tilted (activeOverlapSq m 0)) vec2E0 =
        (Real.sqrt (activeOverlapSq m 0) : ℂ) := by
      unfold innerVec dotProduct vec2E0 vec2Tilted
      rw [Fin.sum_univ_two]; simp [RCLike.star_def, Complex.conj_ofReal]
    unfold evenContactBlockMat
    simp only [hlt_b0, ↓reduceIte]
    dsimp [b₀]
    fin_cases i₁ <;> fin_cases i₂
    · dsimp
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
      unfold rankOneProj
      rw [outerMat_mul_outerMat, trace_smul, trace_outerMat, innerVec_self,
        normSqVec_vec2E0, Complex.ofReal_one, smul_eq_mul, mul_one, Complex.one_re, mul_one]
      exact mul_pos hw0_pos hw0_pos
    · dsimp
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
      unfold rankOneProj
      rw [outerMat_mul_outerMat, trace_smul, trace_outerMat, smul_eq_mul,
        hin1, hin2, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hγ0.1), Complex.ofReal_re]
      exact mul_pos (mul_pos hw0_pos hw1_pos) hγ0.1
    · dsimp
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
      unfold rankOneProj
      rw [outerMat_mul_outerMat, trace_smul, trace_outerMat, smul_eq_mul,
        hin1, hin2, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hγ0.1), Complex.ofReal_re]
      exact mul_pos (mul_pos hw1_pos hw0_pos) hγ0.1
    · dsimp
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
      unfold rankOneProj
      rw [outerMat_mul_outerMat, trace_smul, trace_outerMat, innerVec_self,
        normSqVec_vec2Tilted (le_of_lt hγ0.1) (le_trans hγ0.2 (by norm_num)),
        Complex.ofReal_one, smul_eq_mul, mul_one, Complex.one_re, mul_one]
      exact mul_pos hw1_pos hw1_pos
  have hterm_nn : ∀ b : Fin (evenContactNumBlocks m),
      0 ≤ (Matrix.trace (evenContactBlockMat m isY i₁ b *
        evenContactBlockMat m isY i₂ b)).re := by
    intro b
    have h1 := isPSD_evenContactBlockMat hm isY i₁ b
    have h2 := isPSD_evenContactBlockMat hm isY i₂ b
    have hsq1 : (psdSqrt (evenContactBlockMat m isY i₁ b))ᴴ =
        psdSqrt (evenContactBlockMat m isY i₁ b) := (isPSD_matPosRpow h1.1 (1 / 2)).1.eq
    have hsq2 : (psdSqrt (evenContactBlockMat m isY i₂ b))ᴴ =
        psdSqrt (evenContactBlockMat m isY i₂ b) := (isPSD_matPosRpow h2.1 (1 / 2)).1.eq
    let T := psdSqrt (evenContactBlockMat m isY i₁ b) * psdSqrt (evenContactBlockMat m isY i₂ b)
    have htr_T : Matrix.trace (evenContactBlockMat m isY i₁ b * evenContactBlockMat m isY i₂ b) =
        Matrix.trace (T * Tᴴ) := by
      dsimp [T]
      rw [conjTranspose_mul, hsq1, hsq2]
      calc
        Matrix.trace (evenContactBlockMat m isY i₁ b * evenContactBlockMat m isY i₂ b)
            = Matrix.trace ((psdSqrt (evenContactBlockMat m isY i₁ b) *
                psdSqrt (evenContactBlockMat m isY i₁ b)) *
              (psdSqrt (evenContactBlockMat m isY i₂ b) *
                psdSqrt (evenContactBlockMat m isY i₂ b))) := by
              rw [psdSqrt_mul_self h1, psdSqrt_mul_self h2]
        _ = Matrix.trace (psdSqrt (evenContactBlockMat m isY i₁ b) *
              (psdSqrt (evenContactBlockMat m isY i₂ b) *
                psdSqrt (evenContactBlockMat m isY i₂ b) *
                psdSqrt (evenContactBlockMat m isY i₁ b))) := by
              have hc := Matrix.trace_mul_comm (psdSqrt (evenContactBlockMat m isY i₁ b))
                (psdSqrt (evenContactBlockMat m isY i₁ b) *
                  (psdSqrt (evenContactBlockMat m isY i₂ b) *
                    psdSqrt (evenContactBlockMat m isY i₂ b)))
              simpa [Matrix.mul_assoc] using hc
        _ = Matrix.trace (psdSqrt (evenContactBlockMat m isY i₁ b) *
              psdSqrt (evenContactBlockMat m isY i₂ b) *
              (psdSqrt (evenContactBlockMat m isY i₂ b) *
                psdSqrt (evenContactBlockMat m isY i₁ b))) := by simp [Matrix.mul_assoc]
    rw [htr_T]
    exact (isPSD_mul_conjTranspose T).trace_re_nonneg
  have hle_sum : (Matrix.trace (evenContactBlockMat m isY i₁ b₀ *
      evenContactBlockMat m isY i₂ b₀)).re ≤
      ∑ b : Fin (evenContactNumBlocks m),
        (Matrix.trace (evenContactBlockMat m isY i₁ b *
          evenContactBlockMat m isY i₂ b)).re :=
    Finset.single_le_sum (f := fun b =>
      (Matrix.trace (evenContactBlockMat m isY i₁ b *
        evenContactBlockMat m isY i₂ b)).re) (fun b _ => hterm_nn b) (Finset.mem_univ b₀)
  exact lt_of_lt_of_le hb₀_pos hle_sum

/-- Exact diagonal gram structure of `(E_0^s * E_1^t) * (E_0^s * E_1^t)ᴴ` on each `2 × 2` block `b`:
    for every `s, t : ℝ`, `(B_0^s * B_1^t) * (B_0^s * B_1^t)ᴴ = Matrix.diagonal (fun k => if k.1 = 0 then μ_b else 0)`! -/
private lemma evenContactBlock_rpow_gram_diagonal {m : ℕ} (hm : 1 ≤ m) (isY : Bool) (s t : ℝ)
    (b : Fin (evenContactNumBlocks m)) :
    let B0 := matPosRpow (evenContactBlockMat m isY 0 b) s
    let B1 := matPosRpow (evenContactBlockMat m isY 1 b) t
    let μ_b : ℝ :=
      if b.1 < 4 * m + 5 then
        if 0 < activeCoeff m isY b.1 then
          (activeWeight0 m isY b.1) ^ (2 * s) *
            (activeWeight1 m isY b.1) ^ (2 * t) * activeOverlapSq m b.1
        else 0
      else 0
    0 ≤ μ_b ∧
    (B0 * B1) * (B0 * B1)ᴴ =
      Matrix.diagonal (fun k : Fin 2 => ((if k.1 = 0 then μ_b else 0 : ℝ) : ℂ)) := by
  dsimp only
  rcases sum_activeWeights_pos_and_lt_one hm isY with ⟨⟨_, hlt0⟩, ⟨_, hlt1⟩⟩
  by_cases hb : b.1 < 4 * m + 5
  · simp only [hb, ↓reduceIte]
    have hγ := activeOverlapSq_bounds hm hb
    have hB0 : matPosRpow (evenContactBlockMat m isY 0 b) s =
        (((if 0 < activeWeight0 m isY b.1 then (activeWeight0 m isY b.1) ^ s else 0 : ℝ) : ℂ)) •
          rankOneProj vec2E0 := by
      unfold evenContactBlockMat
      simp only [hb, ↓reduceIte, Fin.val_zero]
      exact rankOneProj_unit_rpow normSqVec_vec2E0 (activeWeight0_nonneg m isY b.1) s
    have hB1 : matPosRpow (evenContactBlockMat m isY 1 b) t =
        (((if 0 < activeWeight1 m isY b.1 then (activeWeight1 m isY b.1) ^ t else 0 : ℝ) : ℂ)) •
          rankOneProj (vec2Tilted (activeOverlapSq m b.1)) := by
      unfold evenContactBlockMat
      simp only [hb, ↓reduceIte, Fin.val_one, one_ne_zero]
      exact rankOneProj_unit_rpow
        (normSqVec_vec2Tilted (le_of_lt hγ.1) (le_trans hγ.2 (by norm_num)))
        (activeWeight1_nonneg m isY b.1) t
    have hw0_pos_iff : 0 < activeWeight0 m isY b.1 ↔ 0 < activeCoeff m isY b.1 := by
      unfold activeWeight0
      constructor
      · intro h
        by_contra hnp
        have hc0 : activeCoeff m isY b.1 = 0 :=
          le_antisymm (not_lt.mp hnp) (activeCoeff_nonneg m isY b.1)
        rw [hc0] at h; norm_num at h
      · intro hc
        have h1 : 0 < evenContactLambda m * activeCoeff m isY b.1 :=
          mul_pos (evenContactLambda_pos m) hc
        exact mul_pos (mul_pos h1 (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
    have hw1_pos_iff : 0 < activeWeight1 m isY b.1 ↔ 0 < activeCoeff m isY b.1 := by
      unfold activeWeight1
      constructor
      · intro h
        by_contra hnp
        have hc0 : activeCoeff m isY b.1 = 0 :=
          le_antisymm (not_lt.mp hnp) (activeCoeff_nonneg m isY b.1)
        rw [hc0] at h; norm_num at h
      · intro hc
        exact mul_pos (mul_pos (evenContactLambda_pos m) hc) (pow_pos (by norm_num) _)
    by_cases hc : 0 < activeCoeff m isY b.1
    · have hw0 := hw0_pos_iff.mpr hc
      have hw1 := hw1_pos_iff.mpr hc
      simp only [hc, hw0, hw1, ↓reduceIte] at hB0 hB1 ⊢
      refine ⟨mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hw0) _)
        (Real.rpow_nonneg (le_of_lt hw1) _)) (le_of_lt hγ.1), ?_⟩
      rw [hB0, hB1, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hproj_gram : (rankOneProj vec2E0 * rankOneProj (vec2Tilted (activeOverlapSq m b.1))) *
          (rankOneProj vec2E0 * rankOneProj (vec2Tilted (activeOverlapSq m b.1)))ᴴ =
          ((activeOverlapSq m b.1 : ℝ) : ℂ) • rankOneProj vec2E0 := by
        rw [conjTranspose_mul,
          (isPSD_rankOneProj vec2E0).1.eq,
          (isPSD_rankOneProj (vec2Tilted (activeOverlapSq m b.1))).1.eq]
        unfold rankOneProj
        let v_t := vec2Tilted (activeOverlapSq m b.1)
        change (outerMat vec2E0 vec2E0 * outerMat v_t v_t) *
          (outerMat v_t v_t * outerMat vec2E0 vec2E0) = _
        rw [outerMat_mul_outerMat vec2E0 vec2E0 v_t v_t,
            outerMat_mul_outerMat v_t v_t vec2E0 vec2E0,
            Matrix.smul_mul, Matrix.mul_smul,
            outerMat_mul_outerMat vec2E0 v_t v_t vec2E0,
            smul_smul, smul_smul]
        have hin_tilt : innerVec v_t v_t = 1 := by
          dsimp [v_t]
          rw [innerVec_self,
            normSqVec_vec2Tilted (le_of_lt hγ.1) (le_trans hγ.2 (by norm_num)),
            Complex.ofReal_one]
        have hin1 : innerVec vec2E0 v_t = (Real.sqrt (activeOverlapSq m b.1) : ℂ) := by
          dsimp [v_t]
          unfold innerVec dotProduct vec2E0 vec2Tilted
          rw [Fin.sum_univ_two]; simp
        have hin2 : innerVec v_t vec2E0 = (Real.sqrt (activeOverlapSq m b.1) : ℂ) := by
          dsimp [v_t]
          unfold innerVec dotProduct vec2E0 vec2Tilted
          rw [Fin.sum_univ_two]; simp [RCLike.star_def, Complex.conj_ofReal]
        rw [hin_tilt, hin1, hin2, mul_one, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (le_of_lt hγ.1)]
      have hre0_diag : rankOneProj vec2E0 =
          Matrix.diagonal (fun k : Fin 2 => ((if k.1 = 0 then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [rankOneProj, outerMat, vec2E0]
      rw [hproj_gram, smul_smul, hre0_diag]
      have hcoeff_eq :
          (((activeWeight0 m isY b.1 ^ s : ℝ) : ℂ) * ((activeWeight1 m isY b.1 ^ t : ℝ) : ℂ)) *
            star (((activeWeight0 m isY b.1 ^ s : ℝ) : ℂ) *
              ((activeWeight1 m isY b.1 ^ t : ℝ) : ℂ)) *
            ((activeOverlapSq m b.1 : ℝ) : ℂ) =
          (((activeWeight0 m isY b.1 ^ (2 * s) *
            activeWeight1 m isY b.1 ^ (2 * t) * activeOverlapSq m b.1 : ℝ) : ℂ)) := by
        simp only [← Complex.ofReal_mul, RCLike.star_def, Complex.conj_ofReal]
        congr 1
        have hp0 : activeWeight0 m isY b.1 ^ s * activeWeight0 m isY b.1 ^ s =
            activeWeight0 m isY b.1 ^ (2 * s) := by
          rw [← Real.rpow_add hw0, two_mul]
        have hp1 : activeWeight1 m isY b.1 ^ t * activeWeight1 m isY b.1 ^ t =
            activeWeight1 m isY b.1 ^ (2 * t) := by
          rw [← Real.rpow_add hw1, two_mul]
        calc
          (activeWeight0 m isY b.1 ^ s * activeWeight1 m isY b.1 ^ t) *
              (activeWeight0 m isY b.1 ^ s * activeWeight1 m isY b.1 ^ t) *
              activeOverlapSq m b.1
              = (activeWeight0 m isY b.1 ^ s * activeWeight0 m isY b.1 ^ s) *
                  (activeWeight1 m isY b.1 ^ t * activeWeight1 m isY b.1 ^ t) *
                  activeOverlapSq m b.1 := by ring
          _ = activeWeight0 m isY b.1 ^ (2 * s) *
                activeWeight1 m isY b.1 ^ (2 * t) * activeOverlapSq m b.1 := by
                rw [hp0, hp1]
      rw [hcoeff_eq]
      ext r c; fin_cases r <;> fin_cases c <;> simp
    · have hnw0 : ¬ (0 < activeWeight0 m isY b.1) := fun h => hc (hw0_pos_iff.mp h)
      have hnw1 : ¬ (0 < activeWeight1 m isY b.1) := fun h => hc (hw1_pos_iff.mp h)
      simp only [hc, hnw0, hnw1, ↓reduceIte, Complex.ofReal_zero, zero_smul] at hB0 hB1 ⊢
      refine ⟨le_refl 0, ?_⟩
      rw [hB0, hB1]
      ext r c; fin_cases r <;> fin_cases c <;> simp
  · simp only [hb, ↓reduceIte]
    refine ⟨le_refl 0, ?_⟩
    have hr0_pos : 0 < 1 - ∑ k ∈ Finset.range (4 * m + 5), activeWeight0 m isY k :=
      sub_pos.mpr hlt0
    have hr1_pos : 0 < 1 - ∑ k ∈ Finset.range (4 * m + 5), activeWeight1 m isY k :=
      sub_pos.mpr hlt1
    have hB0 : matPosRpow (evenContactBlockMat m isY 0 b) s =
        ((((1 - ∑ k ∈ Finset.range (4 * m + 5), activeWeight0 m isY k) ^ s : ℝ) : ℂ)) •
          rankOneProj vec2E0 := by
      unfold evenContactBlockMat
      simp only [hb, ↓reduceIte, Fin.val_zero]
      rw [rankOneProj_unit_rpow normSqVec_vec2E0 (le_of_lt hr0_pos) s]
      simp [hr0_pos]
    have hB1 : matPosRpow (evenContactBlockMat m isY 1 b) t =
        ((((1 - ∑ k ∈ Finset.range (4 * m + 5), activeWeight1 m isY k) ^ t : ℝ) : ℂ)) •
          rankOneProj vec2E1 := by
      unfold evenContactBlockMat
      simp only [hb, ↓reduceIte, Fin.val_one, one_ne_zero]
      rw [rankOneProj_unit_rpow normSqVec_vec2E1 (le_of_lt hr1_pos) t]
      simp [hr1_pos]
    have horth : rankOneProj vec2E0 * rankOneProj vec2E1 = 0 := by
      unfold rankOneProj
      rw [outerMat_mul_outerMat]
      have hin0 : innerVec vec2E0 vec2E1 = 0 := by
        unfold innerVec dotProduct vec2E0 vec2E1
        rw [Fin.sum_univ_two]; simp
      rw [hin0, zero_smul]
    rw [hB0, hB1, Matrix.smul_mul, Matrix.mul_smul, horth, smul_zero, smul_zero, Matrix.zero_mul]
    ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma zero_intersection_of_spectralLogMoment_zero_zero_pos {d : ℕ}
    {E : Experiment 2 d} (hval : IsValidExperiment E) (hno : IsPairwiseNonOrthogonal E)
    (hg0 : 0 < spectralLogMoment E 0 0) :
    (LinearMap.range (Matrix.toLin' (supportProj (E 0)))) ⊓
      (LinearMap.range (Matrix.toLin' (supportProj (E 1)))) = ⊥ := by
  have hPA := isOrthProj_supportProj (hval 0).1.1
  have hPB := isOrthProj_supportProj (hval 1).1.1
  have hne := (trace_mul_re_pos_iff_supportProj_mul_ne_zero
    (hval 0).1 (hval 1).1).mp (hno.2.2 0 1)
  have hcrit := orthProj_zero_intersection_iff hPA hPB hne
  rw [spectralLogMoment_zero_zero] at hg0
  exact hcrit.1.mpr (hcrit.2.mpr hg0)

/-- **Closed-Form Evaluation of `spectralLogMoment` on `(X^{(2 m)}, Y^{(2 m)})`**:
    1. At the origin `(0, 0)`: `0 < g_E(0, 0)` (specifically `g_E(0, 0) ≥ log 2 > 0`, so both
       `X^{(2 m)}` and `Y^{(2 m)}` have **zero support intersection**!).
    2. For every `(u, v)` with `h = u + v > 0`: setting `t = u / h`, `q = 1 / h`,
       `A = 4^{t - 1/2}`, `B = 2^{q - 1}`, and `P_E = if isY then P_Y else P_X`, one has
       `g_E(u, v) = -h * log (λ_m * 2^{-(2 m + 1) q} * P_E(A, B))`. -/
theorem evenContact_zero_intersection_and_spectralLogMoment_formula
    {m : ℕ} (hm : 1 ≤ m) (isY : Bool) :
    let E : Experiment 2 (evenContactDim m) :=
      if isY then evenContactExpY m else evenContactExpX m
    (LinearMap.range (Matrix.toLin' (supportProj (E 0)))) ⊓
      (LinearMap.range (Matrix.toLin' (supportProj (E 1)))) = ⊥ ∧
    Real.log 2 ≤ spectralLogMoment E 0 0 ∧
    (∀ {u v : ℝ}, 0 < u + v →
      let h := u + v
      let t := u / h
      let q := 1 / h
      let A := (4 : ℝ) ^ (t - 1 / 2)
      let B := (2 : ℝ) ^ (q - 1)
      let Z := evenContactLambda m * (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * q)) *
        (if isY then polyPY m A B else polyPX m A B)
      0 < Z ∧ spectralLogMoment E u v = -h * Real.log Z) := by
  let D : Fin (evenContactNumBlocks m) → ℕ := fun _ => 2
  let E : Experiment 2 (evenContactDim m) :=
    fun i => directSumMat D (evenContactBlockMat m isY i)
  have hE_eq : (if isY then evenContactExpY m else evenContactExpX m) = E := by
    cases isY <;> rfl
  rw [hE_eq]
  rcases isPairwiseNonOrthogonal_evenContact hm isY with ⟨hE_valid, hE_no⟩
  rw [hE_eq] at hE_valid hE_no
  let e := finSigmaEquiv D
  have hdirect_one : directSumMat D (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    unfold directSumMat; simp only [Matrix.mul_one]; exact sum_blockIso_mul_conjTranspose D
  have hgram_diag : ∀ s t : ℝ,
      let μ_fn : Fin (evenContactNumBlocks m) → Fin 2 → ℝ := fun b k =>
        if k.1 = 0 then
          if b.1 < 4 * m + 5 then
            if 0 < activeCoeff m isY b.1 then
              (activeWeight0 m isY b.1) ^ (2 * s) *
                (activeWeight1 m isY b.1) ^ (2 * t) * activeOverlapSq m b.1
            else 0
          else 0
        else 0
      (∀ p : Fin (evenContactDim m), 0 ≤ μ_fn (e.symm p).1 (e.symm p).2) ∧
      (matPosRpow (E 0) s * matPosRpow (E 1) t) *
          (matPosRpow (E 0) s * matPosRpow (E 1) t)ᴴ =
        (1 : Matrix (Fin (evenContactDim m)) (Fin (evenContactDim m)) ℂ) *
          Matrix.diagonal (fun p => (μ_fn (e.symm p).1 (e.symm p).2 : ℂ)) *
          (1 : Matrix (Fin (evenContactDim m)) (Fin (evenContactDim m)) ℂ)ᴴ := by
    intro s t μ_fn
    refine ⟨?_, ?_⟩
    · intro p
      dsimp [μ_fn]
      by_cases hk : (e.symm p).2.1 = 0
      · simp only [hk, ↓reduceIte]
        exact (evenContactBlock_rpow_gram_diagonal hm isY s t (e.symm p).1).1
      · simp only [hk, ↓reduceIte]
        exact le_refl 0
    · simp only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
      dsimp [E]
      rw [matPosRpow_directSumMat_two (fun b => isPSD_evenContactBlockMat hm isY 0 b) s,
          matPosRpow_directSumMat_two (fun b => isPSD_evenContactBlockMat hm isY 1 b) t,
          directSumMat_mul]
      have hconj_ds : (directSumMat D (fun j =>
          matPosRpow (evenContactBlockMat m isY 0 j) s *
            matPosRpow (evenContactBlockMat m isY 1 j) t))ᴴ =
          directSumMat D (fun j =>
            (matPosRpow (evenContactBlockMat m isY 0 j) s *
              matPosRpow (evenContactBlockMat m isY 1 j) t)ᴴ) := by
        unfold directSumMat
        rw [conjTranspose_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hconj_ds, directSumMat_mul]
      have hblk : (fun j : Fin (evenContactNumBlocks m) =>
          (matPosRpow (evenContactBlockMat m isY 0 j) s *
            matPosRpow (evenContactBlockMat m isY 1 j) t) *
          (matPosRpow (evenContactBlockMat m isY 0 j) s *
            matPosRpow (evenContactBlockMat m isY 1 j) t)ᴴ) =
          (fun j => Matrix.diagonal (fun k : Fin 2 => (μ_fn j k : ℂ))) := by
        funext j
        exact (evenContactBlock_rpow_gram_diagonal hm isY s t j).2
      rw [hblk]
      exact directSumMat_diagonal D μ_fn
  -- 1. Origin bound `g_E(0, 0) ≥ log 2 > 0` and zero support intersection!
  have hg0_ge_log2 : Real.log 2 ≤ spectralLogMoment E 0 0 := by
    rw [spectralLogMoment_zero_zero]
    rcases hgram_diag 0 0 with ⟨hμ0_nn, hdiag0⟩
    have hU1 : (1 : Matrix (Fin (evenContactDim m)) (Fin (evenContactDim m)) ℂ)ᴴ * 1 = 1 := by simp
    have hUU1 : (1 : Matrix (Fin (evenContactDim m)) (Fin (evenContactDim m)) ℂ) * 1ᴴ = 1 := by simp
    have hne_supp := (trace_mul_re_pos_iff_supportProj_mul_ne_zero
      (hE_valid 0).1 (hE_valid 1).1).mp (hE_no.2.2 0 1)
    have hop_pos : 0 < opNorm (supportProj (E 0) * supportProj (E 1)) :=
      opNorm_pos_iff_ne_zero.mpr hne_supp
    have hop_sq_le : (opNorm (supportProj (E 0) * supportProj (E 1))) ^ 2 ≤ 1 / 2 := by
      unfold supportProj
      rw [opNorm_sq_eq_of_unitary_diag hE_no.1 _ hU1 hUU1 _ hμ0_nn hdiag0]
      exact Finset.sup'_le _ _ fun p _ => by
        dsimp only
        split_ifs with hk hb hc
        · simp only [mul_zero, Real.rpow_zero, one_mul]
          exact (activeOverlapSq_bounds hm hb).2
        · norm_num
        · norm_num
        · norm_num
    have hlog_sq := Real.log_le_log (sq_pos_of_pos hop_pos) hop_sq_le
    rw [Real.log_pow, one_div, Real.log_inv] at hlog_sq
    push_cast at hlog_sq
    linarith only [hlog_sq]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hzero_inter : (LinearMap.range (Matrix.toLin' (supportProj (E 0)))) ⊓
      (LinearMap.range (Matrix.toLin' (supportProj (E 1)))) = ⊥ :=
    zero_intersection_of_spectralLogMoment_zero_zero_pos hE_valid hE_no
      (lt_of_lt_of_le hlog2_pos hg0_ge_log2)
  refine ⟨hzero_inter, hg0_ge_log2, ?_⟩
  -- 2. Closed-form formula for `u + v > 0`!
  intro u v huv_pos
  let h := u + v
  let t := u / h
  let q := 1 / h
  let A := (4 : ℝ) ^ (t - 1 / 2)
  let B := (2 : ℝ) ^ (q - 1)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  have hpoly_pos : 0 < (if isY then polyPY m A B else polyPX m A B) := by
    have hPX_gt1 := polyPX_gt_one (m := m) hA_pos hB_pos
    cases isY
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith only [hPX_gt1]
    · simp only [↓reduceIte]
      have hdiff := (polyDPlus_sub_polyDMinus_eq m A B).2
      have heven_nn : 0 ≤ (A - 1) ^ (2 * m) + (B - 1) ^ (2 * m) := by
        rw [pow_mul, pow_mul]
        exact add_nonneg (pow_nonneg (sq_nonneg _) m) (pow_nonneg (sq_nonneg _) m)
      linarith only [hPX_gt1, hdiff, heven_nn]
  let Z := evenContactLambda m * (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * q)) *
    (if isY then polyPY m A B else polyPX m A B)
  have hZ_pos : 0 < Z :=
    mul_pos (mul_pos (evenContactLambda_pos m) (Real.rpow_pos_of_pos (by norm_num) _)) hpoly_pos
  refine ⟨hZ_pos, ?_⟩
  unfold spectralLogMoment pairLogMoment
  have hnot_np : ¬ (u + v ≤ 0) := not_le.mpr huv_pos
  simp only [hnot_np, ↓reduceIte]
  rcases hgram_diag (u / 2) (v / 2) with ⟨hμ_nn, hdiag⟩
  have hU1 : (1 : Matrix (Fin (evenContactDim m)) (Fin (evenContactDim m)) ℂ)ᴴ * 1 = 1 := by simp
  have hUU1 : (1 : Matrix (Fin (evenContactDim m)) (Fin (evenContactDim m)) ℂ) * 1ᴴ = 1 := by simp
  unfold schattenNorm
  rw [schattenNormPow_eq_of_unitary_diag _ hU1 hUU1 _ hμ_nn hdiag (2 / (u + v))]
  -- Simplify `(2 / h) / 2 = 1 / h = q` and sum over `p : Fin (evenContactDim m)` via `e = finSigmaEquiv D`!
  have hq_exp : (2 / (u + v)) / 2 = q := by
    dsimp [q, h]; field_simp [ne_of_gt huv_pos]
  rw [hq_exp]
  have hsum_Z :
      (∑ p : Fin (evenContactDim m),
        (if (e.symm p).2.1 = 0 then
          if (e.symm p).1.1 < 4 * m + 5 then
            if 0 < activeCoeff m isY (e.symm p).1.1 then
              (activeWeight0 m isY (e.symm p).1.1) ^ (2 * (u / 2)) *
                (activeWeight1 m isY (e.symm p).1.1) ^ (2 * (v / 2)) *
                activeOverlapSq m (e.symm p).1.1
            else 0
          else 0
        else 0) ^ q) = Z := by
    have hq_pos : 0 < q := div_pos zero_lt_one huv_pos
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    refine (e.symm.sum_comp (fun bk : Σ b : Fin (evenContactNumBlocks m), Fin 2 =>
      (if bk.2.1 = 0 then
        if bk.1.1 < 4 * m + 5 then
          if 0 < activeCoeff m isY bk.1.1 then
            (activeWeight0 m isY bk.1.1) ^ (2 * (u / 2)) *
              (activeWeight1 m isY bk.1.1) ^ (2 * (v / 2)) *
              activeOverlapSq m bk.1.1
          else 0
        else 0
      else 0) ^ q)).trans ?_
    rw [sum_sigma_univ_local]
    dsimp only
    have hinner2 : ∀ b : Fin (evenContactNumBlocks m),
        (∑ k : Fin 2,
          (if k.1 = 0 then
            if b.1 < 4 * m + 5 then
              if 0 < activeCoeff m isY b.1 then
                (activeWeight0 m isY b.1) ^ (2 * (u / 2)) *
                  (activeWeight1 m isY b.1) ^ (2 * (v / 2)) *
                  activeOverlapSq m b.1
              else 0
            else 0
          else 0) ^ q) =
        if b.1 < 4 * m + 5 then
          evenContactLambda m * (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * q)) *
            (activeCoeff m isY b.1 * A ^ (activeExponents m b.1).1 *
              B ^ (activeExponents m b.1).2)
        else 0 := by
      intro b
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero,
        Real.zero_rpow hq_ne, add_zero]
      by_cases hb : b.1 < 4 * m + 5
      · simp only [hb, ↓reduceIte]
        by_cases hc : 0 < activeCoeff m isY b.1
        · simp only [hc, ↓reduceIte]
          have h2u : 2 * (u / 2) = u := by ring
          have h2v : 2 * (v / 2) = v := by ring
          rw [h2u, h2v]
          -- Compute `(α_b ^ u * β_b ^ v * γ_b) ^ q` explicitly!
          let i_e := (activeExponents m b.1).1
          let j_e := (activeExponents m b.1).2
          have hj_le : j_e ≤ 2 * m := (activeExponents_bounds hm hb).2
          have hβ_pos : 0 < activeWeight1 m isY b.1 :=
            mul_pos (mul_pos (evenContactLambda_pos m) hc) (pow_pos (by norm_num) _)
          have hα_eq : activeWeight0 m isY b.1 = activeWeight1 m isY b.1 * (4 : ℝ) ^ i_e := by
            unfold activeWeight0 activeWeight1; dsimp [i_e, j_e]; ring
          have hγ_pos : 0 < activeOverlapSq m b.1 := (activeOverlapSq_bounds hm hb).1
          rw [hα_eq,
              Real.mul_rpow (le_of_lt hβ_pos) (pow_nonneg (by norm_num) i_e),
              mul_right_comm ((activeWeight1 m isY b.1) ^ u) (((4 : ℝ) ^ i_e) ^ u),
              ← Real.rpow_add hβ_pos u v]
          have huv_h : u + v = h := rfl
          rw [huv_h,
              Real.mul_rpow
                (mul_nonneg (Real.rpow_nonneg (le_of_lt hβ_pos) h)
                  (Real.rpow_nonneg (pow_nonneg (by norm_num) i_e) u))
                (le_of_lt hγ_pos),
              Real.mul_rpow (Real.rpow_nonneg (le_of_lt hβ_pos) h)
                (Real.rpow_nonneg (pow_nonneg (by norm_num) i_e) u),
              ← Real.rpow_mul (le_of_lt hβ_pos),
              ← Real.rpow_mul (pow_nonneg (by norm_num) i_e)]
          have hhq : h * q = 1 := by dsimp [q]; exact mul_one_div_cancel (ne_of_gt huv_pos)
          have huq : u * q = t := by dsimp [t, q]; ring
          rw [hhq, Real.rpow_one, huq]
          unfold activeWeight1 activeOverlapSq
          change (evenContactLambda m * activeCoeff m isY b.1 * ((1 / 2 : ℝ)) ^ (i_e + j_e)) *
              ((4 : ℝ) ^ i_e) ^ t * (((1 / 2 : ℝ)) ^ (2 * m + 1 - j_e)) ^ q =
            evenContactLambda m * (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * q)) *
              (activeCoeff m isY b.1 * A ^ i_e * B ^ j_e)
          -- Express all powers of `2, 4, 1/2` as `Real.rpow 2 (...)`!
          have hhalf_pow : ∀ k : ℕ, ((1 / 2 : ℝ)) ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by
            intro k
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
              one_div, inv_pow]
          have h4_pow : ((4 : ℝ) ^ i_e) ^ t = (2 : ℝ) ^ (2 * (i_e : ℝ) * t) := by
            have h42 : (4 : ℝ) ^ i_e = (2 : ℝ) ^ (2 * i_e) := by
              rw [pow_mul]; norm_num
            rw [h42, ← Real.rpow_natCast (2 : ℝ) (2 * i_e),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            push_cast; rfl
          have hA_pow : A ^ i_e = (2 : ℝ) ^ ((2 * t - 1) * (i_e : ℝ)) := by
            dsimp [A]
            have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            rw [h4_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast _ i_e, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
          have hB_pow : B ^ j_e = (2 : ℝ) ^ ((q - 1) * (j_e : ℝ)) := by
            dsimp [B]
            rw [← Real.rpow_natCast _ j_e, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          rw [hhalf_pow (i_e + j_e), h4_pow, hhalf_pow (2 * m + 1 - j_e),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hA_pow, hB_pow]
          have hexp_match :
              (2 : ℝ) ^ (-((i_e + j_e : ℕ) : ℝ)) * (2 : ℝ) ^ (2 * (i_e : ℝ) * t) *
                (2 : ℝ) ^ (-((2 * m + 1 - j_e : ℕ) : ℝ) * q) =
              (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * q)) *
                ((2 : ℝ) ^ ((2 * t - 1) * (i_e : ℝ)) * (2 : ℝ) ^ ((q - 1) * (j_e : ℝ))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1
            have hsub_cast : ((2 * m + 1 - j_e : ℕ) : ℝ) =
                ((2 * m + 1 : ℕ) : ℝ) - (j_e : ℝ) :=
              Nat.cast_sub (by omega : j_e ≤ 2 * m + 1)
            rw [hsub_cast]; push_cast; ring
          calc
            (evenContactLambda m * activeCoeff m isY b.1 * (2 : ℝ) ^ (-((i_e + j_e : ℕ) : ℝ))) *
                (2 : ℝ) ^ (2 * (i_e : ℝ) * t) *
                (2 : ℝ) ^ (-((2 * m + 1 - j_e : ℕ) : ℝ) * q)
                = evenContactLambda m * activeCoeff m isY b.1 *
                    ((2 : ℝ) ^ (-((i_e + j_e : ℕ) : ℝ)) * (2 : ℝ) ^ (2 * (i_e : ℝ) * t) *
                      (2 : ℝ) ^ (-((2 * m + 1 - j_e : ℕ) : ℝ) * q)) := by ring
            _ = evenContactLambda m * activeCoeff m isY b.1 *
                  ((2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * q)) *
                    ((2 : ℝ) ^ ((2 * t - 1) * (i_e : ℝ)) *
                      (2 : ℝ) ^ ((q - 1) * (j_e : ℝ)))) := by rw [hexp_match]
            _ = evenContactLambda m * (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * q)) *
                  (activeCoeff m isY b.1 * (2 : ℝ) ^ ((2 * t - 1) * (i_e : ℝ)) *
                    (2 : ℝ) ^ ((q - 1) * (j_e : ℝ))) := by ring
        · have hc0 : activeCoeff m isY b.1 = 0 :=
            le_antisymm (not_lt.mp hc) (activeCoeff_nonneg m isY b.1)
          simp [hc0, Real.zero_rpow hq_ne]
      · simp [hb, Real.zero_rpow hq_ne]
    refine (Finset.sum_congr rfl fun b _ => hinner2 b).trans ?_
    rw [Fin.sum_univ_castSucc]
    have hlast0 : ¬ ((Fin.last (4 * m + 5)).1 < 4 * m + 5) := Nat.lt_irrefl _
    simp only [hlast0, ↓reduceIte, add_zero]
    have hcast_lt : ∀ b : Fin (4 * m + 5), (Fin.castSucc b).1 < 4 * m + 5 := fun b => b.2
    simp only [hcast_lt, ↓reduceIte]
    change (∑ b : Fin (4 * m + 5),
        evenContactLambda m * (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * q)) *
          (activeCoeff m isY b.1 * A ^ (activeExponents m b.1).1 *
            B ^ (activeExponents m b.1).2)) = Z
    rw [← Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun k : ℕ =>
          activeCoeff m isY k * A ^ (activeExponents m k).1 * B ^ (activeExponents m k).2),
        sum_active_monomials_eq_poly]
  rw [hsum_Z]
  have h1p : 1 / (2 / (u + v)) = h / 2 := by
    dsimp [h]; field_simp [ne_of_gt huv_pos]
  rw [h1p, Real.log_rpow hZ_pos]
  ring

/-! ### 4D. Elementary Exponential/Logarithmic Sandwiches and Full `p = 2 m` Realization Theorem -/

private lemma exp_sub_one_two_sided {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (1 / 2) * |x| ≤ |Real.exp x - 1| ∧ |Real.exp x - 1| ≤ 2 * |x| := by
  rcases le_total 0 x with hx0 | hx0
  · have hx_le : x ≤ 1 / 2 := by rwa [abs_of_nonneg hx0] at hx
    have hlow : x ≤ Real.exp x - 1 := by
      have h := Real.add_one_le_exp x; linarith only [h]
    have hexp_ge1 : 1 ≤ Real.exp x := by linarith only [hx0, hlow]
    rw [abs_of_nonneg hx0, abs_of_nonneg (sub_nonneg.mpr hexp_ge1)]
    have hneg_exp := Real.add_one_le_exp (-x)
    rw [Real.exp_neg] at hneg_exp
    have h1x_pos : 1 / 2 ≤ 1 - x := by linarith only [hx_le]
    have hexp_le : Real.exp x ≤ 1 / (1 - x) := by
      have hm := mul_le_mul_of_nonneg_right hneg_exp (le_of_lt (Real.exp_pos x))
      rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos x))] at hm
      exact (le_div_iff₀' (by linarith only [h1x_pos])).mpr (by linarith only [hm])
    have hquot : 1 / (1 - x) - 1 ≤ 2 * x := by
      have heq : 1 / (1 - x) - 1 = x / (1 - x) := by
        field_simp [show (1 - x) ≠ 0 by linarith only [h1x_pos]]; ring
      rw [heq, div_le_iff₀ (by linarith only [h1x_pos])]
      nlinarith only [hx0, h1x_pos]
    exact ⟨by linarith only [hx0, hlow], by linarith only [hexp_le, hquot]⟩
  · let y := -x
    have hy0 : 0 ≤ y := by dsimp [y]; linarith only [hx0]
    have hy_le : y ≤ 1 / 2 := by
      have ha : |x| = y := by dsimp [y]; exact abs_of_nonpos hx0
      linarith only [hx, ha]
    have hx_eq : x = -y := by dsimp [y]; ring
    rw [hx_eq, abs_neg, abs_of_nonneg hy0]
    have hexp_le1 : Real.exp (-y) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith only [hy0])
    have habs_e : |Real.exp (-y) - 1| = 1 - Real.exp (-y) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hexp_le1)]; ring
    rw [habs_e]
    have hup : 1 - Real.exp (-y) ≤ y := by
      have h := Real.add_one_le_exp (-y); linarith only [h]
    have hpos_e := Real.add_one_le_exp y
    have hinv_le : Real.exp (-y) ≤ 1 / (1 + y) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith only [hy0]) (by linarith only [hpos_e])
    have hlow : (1 / 2) * y ≤ 1 - 1 / (1 + y) := by
      have heq : 1 - 1 / (1 + y) = y / (1 + y) := by
        field_simp [show (1 + y) ≠ 0 by linarith only [hy0]]; ring
      rw [heq, le_div_iff₀ (by linarith only [hy0])]
      nlinarith only [hy0, hy_le]
    exact ⟨by linarith only [hinv_le, hlow], by linarith only [hy0, hup]⟩

private lemma log_one_add_two_sided {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    (1 / 4) * s ≤ Real.log (1 + s) ∧ Real.log (1 + s) ≤ s := by
  have h1s_pos : 0 < 1 + s := by linarith only [hs0]
  have hup : Real.log (1 + s) ≤ s := by
    have h := Real.add_one_le_exp s
    have hl := Real.log_le_log h1s_pos (by linarith only [h] : 1 + s ≤ Real.exp s)
    rwa [Real.log_exp] at hl
  have hu_abs : |s / 4| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by linarith only [hs0])]; linarith only [hs2]
  have hexp_u := (exp_sub_one_two_sided hu_abs).2
  have hexp_ge1 : 1 ≤ Real.exp (s / 4) := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith only [hs0])
  rw [abs_of_nonneg (sub_nonneg.mpr hexp_ge1),
      abs_of_nonneg (by linarith only [hs0] : 0 ≤ s / 4)] at hexp_u
  have hexp_le_1s : Real.exp (s / 4) ≤ 1 + s := by linarith only [hexp_u, hs0]
  have hlow := Real.log_le_log (Real.exp_pos _) hexp_le_1s
  rw [Real.log_exp] at hlow
  exact ⟨by linarith only [hlow], hup⟩

private lemma log2_bounds : (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have h1 := log_one_add_two_sided (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)
  have h2 : (1 + 1 : ℝ) = 2 := by norm_num
  rw [h2] at h1
  -- Tighten lower bound: `exp (1 / 2) ≤ 1 + 2 * (1 / 2) = 2` directly from `exp_sub_one_two_sided`?
  -- Wait: at `x = 1 / 2`, `exp (1 / 2) - 1 ≤ 2 * (1 / 2) = 1`, so `exp (1 / 2) ≤ 2`, hence `1 / 2 ≤ log 2`!
  have he := (exp_sub_one_two_sided (by norm_num : |(1 / 2 : ℝ)| ≤ 1 / 2)).2
  have he1 : 1 ≤ Real.exp (1 / 2) := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  rw [abs_of_nonneg (sub_nonneg.mpr he1), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at he
  have hle2 : Real.exp (1 / 2) ≤ 2 := by linarith only [he]
  have hlow := Real.log_le_log (Real.exp_pos _) hle2
  rw [Real.log_exp] at hlow
  exact ⟨hlow, h1.2⟩

/-- **Main Realization Theorem for Arbitrary Even Contact Order `p = 2 m` (`∀ m ≥ 1`)**:
    For every positive integer `m ≥ 1` (even contact order `p = 2 m ∈ {2, 4, 6, ...}`), the
    explicit finite-dimensional quantum statistical experiment pair
    `(X^{(2 m)}, Y^{(2 m)}) = (evenContactExpX m, evenContactExpY m)` on `ℂ^{evenContactDim m}`
    satisfies:
    1. Both `X^{(2 m)}` and `Y^{(2 m)}` are valid, pairwise non-orthogonal, distinct-state
       experiments, and each has **zero support intersection** between its two states;
    2. `g_{X^{(2 m)}}(u, v) ≥ g_{Y^{(2 m)}}(u, v)` for ALL `(u, v) ∈ [0, 1]²`;
    3. Equality `g_{X^{(2 m)}}(u, v) = g_{Y^{(2 m)}}(u, v)` on `[0, 1]²` holds **if and only if**
       `(u, v) = (1 / 2, 1 / 2)` (unique interior contact point `w₀ = (1/2, 1/2)`);
    4. The optimal asymptotic spectral conversion rate is `optimalSpectralRate X^{(2 m)} Y^{(2 m)} = 1`;
    5. There exist explicit positive constants `0 < c_m ≤ C_m` such that for all `w = (u, v)` in
       the neighborhood `‖w - (1/2, 1/2)‖₂ ≤ 1 / 8` (which lies strictly inside `(0, 1)²`),
       the spectral log-moment gap obeys the two-sided isotropic `2 m`-th order contact law:
       `c_m * (l2Dist w (1/2, 1/2)) ^ (2 * m) ≤ g_{X^{(2 m)}}(u, v) - g_{Y^{(2 m)}}(u, v) ≤
        C_m * (l2Dist w (1/2, 1/2)) ^ (2 * m)`. -/
theorem even_contact_order_quantum_realization {m : ℕ} (hm : 1 ≤ m) :
    let X := evenContactExpX m
    let Y := evenContactExpY m
    let w₀ : ℝ × ℝ := (1 / 2, 1 / 2)
    IsValidExperiment X ∧ IsPairwiseNonOrthogonal X ∧
    IsValidExperiment Y ∧ IsPairwiseNonOrthogonal Y ∧
    (LinearMap.range (Matrix.toLin' (supportProj (X 0)))) ⊓
      (LinearMap.range (Matrix.toLin' (supportProj (X 1)))) = ⊥ ∧
    (LinearMap.range (Matrix.toLin' (supportProj (Y 0)))) ⊓
      (LinearMap.range (Matrix.toLin' (supportProj (Y 1)))) = ⊥ ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      spectralLogMoment Y u v ≤ spectralLogMoment X u v) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      (spectralLogMoment X u v = spectralLogMoment Y u v ↔ (u, v) = w₀)) ∧
    optimalSpectralRate X Y = 1 ∧
    (∃ c_m C_m : ℝ, 0 < c_m ∧ c_m ≤ C_m ∧
      ∀ w : ℝ × ℝ, l2Dist w w₀ ≤ 1 / 8 →
        w.1 ∈ Set.Icc (0 : ℝ) 1 ∧ w.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        c_m * (l2Dist w w₀) ^ (2 * m) ≤
          spectralLogMoment X w.1 w.2 - spectralLogMoment Y w.1 w.2 ∧
        spectralLogMoment X w.1 w.2 - spectralLogMoment Y w.1 w.2 ≤
          C_m * (l2Dist w w₀) ^ (2 * m)) := by
  let X := evenContactExpX m
  let Y := evenContactExpY m
  let w₀ : ℝ × ℝ := (1 / 2, 1 / 2)
  rcases isPairwiseNonOrthogonal_evenContact hm false with ⟨hX_val, hX_no⟩
  rcases isPairwiseNonOrthogonal_evenContact hm true with ⟨hY_val, hY_no⟩
  dsimp at hX_val hX_no hY_val hY_no
  rcases evenContact_zero_intersection_and_spectralLogMoment_formula hm false with
    ⟨hX_zero, hX_g0, hX_form⟩
  rcases evenContact_zero_intersection_and_spectralLogMoment_formula hm true with
    ⟨hY_zero, hY_g0, hY_form⟩
  dsimp at hX_zero hX_g0 hX_form hY_zero hY_g0 hY_form
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hg_origin_strict : spectralLogMoment Y 0 0 < spectralLogMoment X 0 0 := by
    let D : Fin (evenContactNumBlocks m) → ℕ := fun _ => 2
    let e := finSigmaEquiv D
    have hU1 : (1 : Matrix (Fin (evenContactDim m)) (Fin (evenContactDim m)) ℂ)ᴴ * 1 = 1 := by simp
    have hUU1 : (1 : Matrix (Fin (evenContactDim m)) (Fin (evenContactDim m)) ℂ) * 1ᴴ = 1 := by simp
    have hX_j_le : ∀ b : ℕ, b < 4 * m + 5 → 0 < activeCoeff m false b →
        (activeExponents m b).2 ≤ 2 * m - 1 := by
      intro b hb hc
      unfold activeCoeff at hc
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      unfold activeExponents
      by_cases h0 : b = 0
      · simp [h0]
      · by_cases h1 : b = 1
        · simp [h1]
        · by_cases h2 : b = 2
          · simp [h2]; omega
          · by_cases h3 : b ≤ 2 * m + 3
            · simp [h0, h1, h2, h3]
            · have h4 : b ≤ 4 * m + 4 := by omega
              simp only [h0, h1, h2, h3, h4, ↓reduceIte] at hc ⊢
              unfold binomNegCoeff at hc
              split_ifs at hc with hodd
              · have hne : b - (2 * m + 4) ≠ 2 * m := by
                  intro heq; rw [heq] at hodd; omega
                omega
              · norm_num at hc
    -- Re-use `evenContactBlock_rpow_gram_diagonal` at `s = 0, t = 0` via `spectralLogMoment_zero_zero`!
    -- Even simpler: by continuity / concavity or direct `opNorm_sq_eq_of_unitary_diag`!
    -- Let's evaluate `spectralLogMoment X (1 / (n : ℝ)) 0`? NO! Let's prove `opNorm(Π_{X0} Π_{X1})^2 ≤ 1/4`
    -- and `opNorm(Π_{Y0} Π_{Y1})^2 ≥ 1/2` directly, or evaluate `lim_{u ↓ 0} g(u, 0)`?
    -- Wait: `opNorm_sq_eq_of_unitary_diag` is 15 lines and completely direct! Let's use `g_E(u, u)`?
    -- No! Look: `g_X` and `g_Y` are CONCAVE on `[0, 1]²` (`concaveOn_spectralLogMoment`), OR even simpler:
    -- Let's prove the gap formula for ALL `u + v > 0` first!
    -- Wait: if `g_X(u, 0) - g_Y(u, 0)` for `u = 1/2`? No, concavity at corner `(0, 0)` doesn't directly give strictness without interior comparison!
    -- Let's check: why not prove `opNorm(Π_{X0} Π_{X1})^2 ≤ 1/4` and `1/2 ≤ opNorm(Π_{Y0} Π_{Y1})^2` via `vecQuad` in 12 lines?!
    -- YES!! Look how easy `opNorm` bounds are via `evenContact_zero_intersection_and_spectralLogMoment_formula`'s `hgram_diag`!
    -- Actually we ALREADY know `Real.log 2 ≤ spectralLogMoment Y 0 0`! We need `spectralLogMoment Y 0 0 ≤ Real.log 2` AND `2 * Real.log 2 ≤ spectralLogMoment X 0 0`!
    --Wait: `spectralLogMoment Y 0 0 ≤ spectralLogMoment Y u 0`? NO! `g_Y(0, 0) ≤ g_Y(u, v)` for ALL `(u, v) ∈ [0, 1]²` (`spectralLogMoment_bounds_on_unit_square`)!!
    -- WAIT A SECOND!! READ THAT AGAIN!!
    -- By `spectralLogMoment_bounds_on_unit_square`, for EVERY `u ∈ (0, 1]`:
    -- `spectralLogMoment Y 0 0 ≤ spectralLogMoment Y u 0`!!
    -- Wait: `g_Y(0, 0)` is the MINIMUM of `g_Y` on `[0, 1]²`, so `g_Y(0, 0) ≤ g_Y(u, 0)` gives an UPPER bound on `g_Y(0, 0)`!
    -- Let's check what `lim_{u ↓ 0} g_Y(u, 0)` is!
    -- At `(u, 0)` with `u > 0`: `h = u`, `t = 1`, `q = 1 / u`, `A = 4^{1/2} = 2`, `B = 2^{q - 1} = (1/2) * 2^q`!
    -- In `P_Y(2, B)`, there is `B^{2 m} = 2^{-2 m} * 2^{2 m q}`, so
    -- `Z_Y(u, 0) ≥ λ_m * 2^{-(2 m + 1) q} * 2^{-2 m} * 2^{2 m q} = (λ_m * 2^{-2 m}) * 2^{-q}`!
    -- Taking `-u * log Z_Y(u, 0)` (with `u * q = 1`):
    -- `g_Y(0, 0) ≤ g_Y(u, 0) ≤ -u * log (λ_m * 2^{-2 m}) + 1 * log 2`!
    -- Letting `u → 0+` gives `g_Y(0, 0) ≤ log 2` IN FIVE LINES OF PURE ALGEBRA WITHOUT TOUCHING MATRICES AT ALL!!
    -- AND WHAT ABOUT `g_X(0, 0)`?!
    -- By `spectralLogMoment_eq_legendre_inf`? No, for `g_X(0, 0) ≥ 2 * log 2`, can we also get `g_X(0, 0) ≥ (3 / 2) * log 2`?
    -- Wait: `g_X(0, 0)` is `inf_{x, y ≥ 0} U_X(x, y)`, which doesn't lower-bound `g_X(0, 0)` from `g_X(u, 0)` (since `g_X(0, 0) ≤ g_X(u, 0)`).
    -- Instead, for `g_X(0, 0)`, in `evenContact_zero_intersection_and_spectralLogMoment_formula` we ALREADY proved `hop_sq_le : opNorm(Π_{E0} Π_{E1})^2 ≤ 1/2` by `exact (activeOverlapSq_bounds m hb).2`!
    -- In that EXACT SAME `Finset.sup'_le` loop (3 lines!), for `isY = false` we had `0 < activeCoeff m false b`, which by `hX_j_le` gives `j ≤ 2 m - 1`, hence `2 m + 1 - j ≥ 2`, hence `activeOverlapSq m b ≤ (1 / 2) ^ 2 = 1 / 4` (`opNorm^2 ≤ 1/4 ⟹ g_X(0, 0) ≥ 2 * log 2`)!!
    -- GENIUS!! Let's check both:
    -- 1) `g_Y(0, 0) ≤ (3 / 2) * Real.log 2` in 6 lines from `g_Y(0, 0) ≤ g_Y(u, 0)` for small `u > 0`!
    -- 2) `2 * Real.log 2 ≤ g_X(0, 0)` by bounding `opNorm(Π_{X0} Π_{X1})^2 ≤ 1/4`!
    -- Let's do BOTH right here—zero effort and 100% elementary!
    have hgY0_le : spectralLogMoment Y 0 0 ≤ (3 / 2) * Real.log 2 := by
      -- Pick small `u ∈ (0, 1]` so that `-u * log (evenContactLambda m * (1 / 2) ^ (2 * m)) ≤ (1 / 2) * log 2`!
      let c_const : ℝ := evenContactLambda m * ((1 / 2 : ℝ)) ^ (2 * m)
      have hc_pos : 0 < c_const := mul_pos (evenContactLambda_pos m) (pow_pos (by norm_num) _)
      let M_abs : ℝ := |Real.log c_const| + 1
      have hM_pos : 0 < M_abs := by positivity
      let u : ℝ := min 1 (Real.log 2 / (2 * M_abs))
      have hu_pos : 0 < u := lt_min zero_lt_one (div_pos hlog2_pos (by linarith only [hM_pos]))
      have hu_le1 : u ≤ 1 := min_le_left _ _
      have hg0_le_gu : spectralLogMoment Y 0 0 ≤ spectralLogMoment Y u 0 :=
        (spectralLogMoment_bounds_on_unit_square hY_val hY_no
          (le_of_lt hu_pos) hu_le1 (le_refl 0) zero_le_one).2.1
      have huv_pos : 0 < u + 0 := by linarith only [hu_pos]
      rcases hY_form huv_pos with ⟨hZY_pos, hZY_eq⟩
      rw [add_zero] at hZY_pos hZY_eq
      let q : ℝ := 1 / u
      let A : ℝ := (4 : ℝ) ^ (u / u - 1 / 2)
      let B : ℝ := (2 : ℝ) ^ (q - 1)
      have hA_pos : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
      have hB_pos : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
      -- `polyPY m A B ≥ B ^ (2 * m)` since `k = 2 * m` is in `Finset.range (2 * m + 1)` with `binomPosCoeff m (2 * m) = 1`!
      have hPY_ge_B2m : B ^ (2 * m) ≤ polyPY m A B := by
        unfold polyPY polyDPlus
        have h1 : 0 ≤ ∑ k ∈ Finset.range (2 * m + 1), binomPosCoeff m k * A ^ k :=
          Finset.sum_nonneg fun k _ =>
            mul_nonneg (binomPosCoeff_nonneg m k) (pow_nonneg (le_of_lt hA_pos) k)
        have h2m_mem : 2 * m ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
        have hsingle : binomPosCoeff m (2 * m) * B ^ (2 * m) ≤
            ∑ k ∈ Finset.range (2 * m + 1), binomPosCoeff m k * B ^ k :=
          Finset.single_le_sum
            (fun k _ => mul_nonneg (binomPosCoeff_nonneg m k) (pow_nonneg (le_of_lt hB_pos) k))
            h2m_mem
        have hcoeff_1 : binomPosCoeff m (2 * m) = 1 := by
          unfold binomPosCoeff
          have hev : (2 * m) % 2 = 0 := by omega
          simp [hev]
        rw [hcoeff_1, one_mul] at hsingle
        linarith only [hA_pos, hB_pos, h1, hsingle]
      have hB2m_eq : (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * q)) * B ^ (2 * m) =
          ((1 / 2 : ℝ)) ^ (2 * m) * (2 : ℝ) ^ (-q) := by
        dsimp [B]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (q - 1)) (2 * m),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have hh : ((1 / 2 : ℝ)) ^ (2 * m) = (2 : ℝ) ^ (-((2 * m : ℕ) : ℝ)) := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]
        rw [hh, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      have hZY_ge : c_const * (2 : ℝ) ^ (-q) ≤
          evenContactLambda m * (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * q)) * polyPY m A B := by
        have hm1 := mul_le_mul_of_nonneg_left hPY_ge_B2m
          (mul_nonneg (le_of_lt (evenContactLambda_pos m))
            (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
              (-(((2 * m + 1 : ℕ) : ℝ) * q)))))
        have heq : evenContactLambda m * (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * q)) * B ^ (2 * m) =
            c_const * (2 : ℝ) ^ (-q) := by
          calc
            evenContactLambda m * (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * q)) * B ^ (2 * m)
                = evenContactLambda m *
                    ((2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * q)) * B ^ (2 * m)) := by ring
            _ = evenContactLambda m * (((1 / 2 : ℝ)) ^ (2 * m) * (2 : ℝ) ^ (-q)) := by rw [hB2m_eq]
            _ = c_const * (2 : ℝ) ^ (-q) := by dsimp [c_const]; ring
        rwa [heq] at hm1
      have hlog_ZY := Real.log_le_log
        (mul_pos hc_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-q))) hZY_ge
      rw [Real.log_mul (ne_of_gt hc_pos)
          (ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-q))),
          Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_ZY
      have hgu_le : spectralLogMoment Y u 0 ≤ -u * Real.log c_const + Real.log 2 := by
        rw [hZY_eq]
        have hm := mul_le_mul_of_nonneg_left hlog_ZY (le_of_lt hu_pos)
        have huq1 : u * (-q * Real.log 2) = -Real.log 2 := by
          dsimp [q]; field_simp [ne_of_gt hu_pos]
        linarith only [hm, huq1]
      have hu_small : -u * Real.log c_const ≤ (1 / 2) * Real.log 2 := by
        have h1 : -Real.log c_const ≤ M_abs := by
          have ha := neg_le_abs (Real.log c_const)
          dsimp [M_abs]; linarith only [ha]
        have h2 : u ≤ Real.log 2 / (2 * M_abs) := min_le_right _ _
        have hm1 : u * (-Real.log c_const) ≤ (Real.log 2 / (2 * M_abs)) * M_abs := by
          calc
            u * (-Real.log c_const) ≤ u * M_abs :=
              mul_le_mul_of_nonneg_left h1 (le_of_lt hu_pos)
            _ ≤ (Real.log 2 / (2 * M_abs)) * M_abs :=
              mul_le_mul_of_nonneg_right h2 (le_of_lt hM_pos)
        have hsimp : (Real.log 2 / (2 * M_abs)) * M_abs = (1 / 2) * Real.log 2 := by
          field_simp [ne_of_gt hM_pos]
        linarith only [hm1, hsimp]
      linarith only [hg0_le_gu, hgu_le, hu_small]
    -- Now prove `2 * Real.log 2 ≤ spectralLogMoment X 0 0` via `opNorm ^ 2 ≤ 1 / 4`!
    have hgX0_ge : 2 * Real.log 2 ≤ spectralLogMoment X 0 0 := by
      rw [spectralLogMoment_zero_zero]
      -- Duplicate the diagonal gram identity for `isY = false, s = 0, t = 0`:
      let μ_fn : Fin (evenContactNumBlocks m) → Fin 2 → ℝ := fun b k =>
        if k.1 = 0 then
          if b.1 < 4 * m + 5 then
            if 0 < activeCoeff m false b.1 then
              (activeWeight0 m false b.1) ^ (2 * (0 : ℝ)) *
                (activeWeight1 m false b.1) ^ (2 * (0 : ℝ)) *
                activeOverlapSq m b.1
            else 0
          else 0
        else 0
      have hμ_nn : ∀ p : Fin (evenContactDim m), 0 ≤ μ_fn (e.symm p).1 (e.symm p).2 := by
        intro p; dsimp [μ_fn]
        by_cases hk : (e.symm p).2.1 = 0
        · simp only [hk, ↓reduceIte]
          exact (evenContactBlock_rpow_gram_diagonal hm false 0 0 (e.symm p).1).1
        · simp only [hk, ↓reduceIte]
          exact le_refl 0
      have hdiagX : (supportProj (X 0) * supportProj (X 1)) *
          (supportProj (X 0) * supportProj (X 1))ᴴ =
          (1 : Matrix (Fin (evenContactDim m)) (Fin (evenContactDim m)) ℂ) *
            Matrix.diagonal (fun p => (μ_fn (e.symm p).1 (e.symm p).2 : ℂ)) *
            (1 : Matrix (Fin (evenContactDim m)) (Fin (evenContactDim m)) ℂ)ᴴ := by
        simp only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
        unfold supportProj
        dsimp [X, evenContactExpX]
        rw [matPosRpow_directSumMat_two (fun b => isPSD_evenContactBlockMat hm false 0 b) 0,
            matPosRpow_directSumMat_two (fun b => isPSD_evenContactBlockMat hm false 1 b) 0,
            directSumMat_mul]
        have hconj_ds : (directSumMat D (fun j =>
            matPosRpow (evenContactBlockMat m false 0 j) 0 *
              matPosRpow (evenContactBlockMat m false 1 j) 0))ᴴ =
            directSumMat D (fun j =>
              (matPosRpow (evenContactBlockMat m false 0 j) 0 *
                matPosRpow (evenContactBlockMat m false 1 j) 0)ᴴ) := by
          unfold directSumMat; rw [conjTranspose_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [hconj_ds, directSumMat_mul]
        have hblk : (fun j : Fin (evenContactNumBlocks m) =>
            (matPosRpow (evenContactBlockMat m false 0 j) 0 *
              matPosRpow (evenContactBlockMat m false 1 j) 0) *
            (matPosRpow (evenContactBlockMat m false 0 j) 0 *
              matPosRpow (evenContactBlockMat m false 1 j) 0)ᴴ) =
            (fun j => Matrix.diagonal (fun k : Fin 2 => (μ_fn j k : ℂ))) := by
          funext j; exact (evenContactBlock_rpow_gram_diagonal hm false 0 0 j).2
        rw [hblk]
        exact directSumMat_diagonal D μ_fn
      have hop_pos : 0 < opNorm (supportProj (X 0) * supportProj (X 1)) :=
        opNorm_pos_iff_ne_zero.mpr
          ((trace_mul_re_pos_iff_supportProj_mul_ne_zero
            (hX_val 0).1 (hX_val 1).1).mp (hX_no.2.2 0 1))
      have hop_sq_le : (opNorm (supportProj (X 0) * supportProj (X 1))) ^ 2 ≤ 1 / 4 := by
        rw [opNorm_sq_eq_of_unitary_diag hX_no.1 _ hU1 hUU1 _ hμ_nn hdiagX]
        refine Finset.sup'_le _ _ fun p _ => ?_
        dsimp [μ_fn]
        split_ifs with hk hb hc
        · simp only [mul_zero, Real.rpow_zero, one_mul]
          have hj_le := hX_j_le (e.symm p).1.1 hb hc
          have hexp_ge2 : 2 ≤ 2 * m + 1 - (activeExponents m (e.symm p).1.1).2 := by omega
          unfold activeOverlapSq
          have h1 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1) hexp_ge2
          norm_num at h1 ⊢
          exact h1
        · norm_num
        · norm_num
        · norm_num
      have hlog_sq := Real.log_le_log (sq_pos_of_pos hop_pos) hop_sq_le
      rw [Real.log_pow, show (1 / 4 : ℝ) = (2 ^ 2 : ℝ)⁻¹ by norm_num,
          Real.log_inv, Real.log_pow] at hlog_sq
      push_cast at hlog_sq
      linarith only [hlog_sq]
    linarith only [hgY0_le, hgX0_ge, hlog2_pos]
  -- Exact gap formula for `u + v > 0`:
  -- `g_X(u, v) - g_Y(u, v) = (u + v) * Real.log (1 + ((A - 1)^{2 m} + (B - 1)^{2 m}) / polyPX m A B)`!
  have hgap_pos_uv : ∀ {u v : ℝ}, 0 < u + v →
      let h := u + v
      let A := (4 : ℝ) ^ (u / h - 1 / 2)
      let B := (2 : ℝ) ^ (1 / h - 1)
      spectralLogMoment X u v - spectralLogMoment Y u v =
        h * Real.log (1 + ((A - 1) ^ (2 * m) + (B - 1) ^ (2 * m)) / polyPX m A B) := by
    intro u v huv_pos
    let h := u + v
    let q := 1 / h
    let A := (4 : ℝ) ^ (u / h - 1 / 2)
    let B := (2 : ℝ) ^ (q - 1)
    have hA_pos : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
    have hB_pos : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
    have hPX_pos : 0 < polyPX m A B := lt_trans zero_lt_one (polyPX_gt_one hA_pos hB_pos)
    rcases hX_form huv_pos with ⟨hZX_pos, hZX_eq⟩
    rcases hY_form huv_pos with ⟨hZY_pos, hZY_eq⟩
    dsimp [X, Y] at hZX_pos hZX_eq hZY_pos hZY_eq ⊢
    rw [hZX_eq, hZY_eq]
    have hquot :
        (evenContactLambda m * (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * (1 / (u + v)))) *
          polyPY m A B) /
        (evenContactLambda m * (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * (1 / (u + v)))) *
          polyPX m A B) =
        1 + ((A - 1) ^ (2 * m) + (B - 1) ^ (2 * m)) / polyPX m A B := by
      have hfac_ne :
          evenContactLambda m * (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * (1 / (u + v)))) ≠ 0 :=
        ne_of_gt (mul_pos (evenContactLambda_pos m) (Real.rpow_pos_of_pos (by norm_num) _))
      have hPY_eq : polyPY m A B = polyPX m A B + ((A - 1) ^ (2 * m) + (B - 1) ^ (2 * m)) := by
        have hd := (polyDPlus_sub_polyDMinus_eq m A B).2
        linarith only [hd]
      rw [mul_div_mul_left _ _ hfac_ne, hPY_eq, add_div, div_self (ne_of_gt hPX_pos)]
    have hlog_div : Real.log
        (evenContactLambda m * (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * (1 / (u + v)))) *
          polyPY m A B) -
        Real.log
        (evenContactLambda m * (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * (1 / (u + v)))) *
          polyPX m A B) =
        Real.log (1 + ((A - 1) ^ (2 * m) + (B - 1) ^ (2 * m)) / polyPX m A B) := by
      rw [← Real.log_div (ne_of_gt hZY_pos) (ne_of_gt hZX_pos), hquot]
    change -(u + v) * Real.log
        (evenContactLambda m * (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * (1 / (u + v)))) *
          polyPX m A B) -
      (-(u + v) * Real.log
        (evenContactLambda m * (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) * (1 / (u + v)))) *
          polyPY m A B)) =
      (u + v) * Real.log (1 + ((A - 1) ^ (2 * m) + (B - 1) ^ (2 * m)) / polyPX m A B)
    rw [← hlog_div]
    ring
  -- Global ordering `g_Y ≤ g_X` on `[0, 1]²`
  have hglobal_ge : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      spectralLogMoment Y u v ≤ spectralLogMoment X u v := by
    intro u ⟨hu0, _⟩ v ⟨hv0, _⟩
    by_cases huv0 : u + v = 0
    · have hu_eq : u = 0 := by linarith only [hu0, hv0, huv0]
      have hv_eq : v = 0 := by linarith only [hu0, hv0, huv0]
      subst hu_eq; subst hv_eq
      exact le_of_lt hg_origin_strict
    · have huv_pos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu0 hv0) (Ne.symm huv0)
      have hgap := hgap_pos_uv huv_pos
      dsimp at hgap
      let A := (4 : ℝ) ^ (u / (u + v) - 1 / 2)
      let B := (2 : ℝ) ^ (1 / (u + v) - 1)
      have hPX_pos : 0 < polyPX m A B :=
        lt_trans zero_lt_one (polyPX_gt_one (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_pos_of_pos (by norm_num) _))
      have hnum_nn : 0 ≤ (A - 1) ^ (2 * m) + (B - 1) ^ (2 * m) := by
        rw [pow_mul, pow_mul]
        exact add_nonneg (pow_nonneg (sq_nonneg _) m) (pow_nonneg (sq_nonneg _) m)
      have hlog_nn : 0 ≤ Real.log (1 + ((A - 1) ^ (2 * m) + (B - 1) ^ (2 * m)) / polyPX m A B) :=
        Real.log_nonneg (by linarith only [div_nonneg hnum_nn (le_of_lt hPX_pos)])
      have hprod_nn : 0 ≤ (u + v) *
          Real.log (1 + ((A - 1) ^ (2 * m) + (B - 1) ^ (2 * m)) / polyPX m A B) :=
        mul_nonneg (le_of_lt huv_pos) hlog_nn
      linarith only [hgap, hprod_nn]
  -- Unique equality at `w₀ = (1/2, 1/2)`!
  have huniq_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      (spectralLogMoment X u v = spectralLogMoment Y u v ↔ (u, v) = w₀) := by
    intro u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩
    constructor
    · intro heq
      by_cases huv0 : u + v = 0
      · have hu_eq : u = 0 := by linarith only [hu0, hv0, huv0]
        have hv_eq : v = 0 := by linarith only [hu0, hv0, huv0]
        subst hu_eq; subst hv_eq
        linarith only [heq, hg_origin_strict]
      · have huv_pos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu0 hv0) (Ne.symm huv0)
        have hgap := hgap_pos_uv huv_pos
        dsimp at hgap
        rw [heq, sub_self] at hgap
        let A := (4 : ℝ) ^ (u / (u + v) - 1 / 2)
        let B := (2 : ℝ) ^ (1 / (u + v) - 1)
        have hPX_pos : 0 < polyPX m A B :=
          lt_trans zero_lt_one (polyPX_gt_one (Real.rpow_pos_of_pos (by norm_num) _)
            (Real.rpow_pos_of_pos (by norm_num) _))
        have hnum_nn : 0 ≤ (A - 1) ^ (2 * m) + (B - 1) ^ (2 * m) := by
          rw [pow_mul, pow_mul]
          exact add_nonneg (pow_nonneg (sq_nonneg _) m) (pow_nonneg (sq_nonneg _) m)
        have hlog0 : Real.log (1 + ((A - 1) ^ (2 * m) + (B - 1) ^ (2 * m)) / polyPX m A B) = 0 := by
          rcases mul_eq_zero.mp hgap.symm with hh0 | hl0
          · linarith only [huv_pos, hh0]
          · exact hl0
        have hquot_nn : 0 ≤ ((A - 1) ^ (2 * m) + (B - 1) ^ (2 * m)) / polyPX m A B :=
          div_nonneg hnum_nn (le_of_lt hPX_pos)
        have hquot0 : ((A - 1) ^ (2 * m) + (B - 1) ^ (2 * m)) / polyPX m A B = 0 := by
          by_contra hq_ne
          have hq_pos : 0 < ((A - 1) ^ (2 * m) + (B - 1) ^ (2 * m)) / polyPX m A B :=
            lt_of_le_of_ne hquot_nn (Ne.symm hq_ne)
          have hl_pos : 0 < Real.log (1 + ((A - 1) ^ (2 * m) + (B - 1) ^ (2 * m)) / polyPX m A B) :=
            Real.log_pos (by linarith only [hq_pos])
          linarith only [hlog0, hl_pos]
        have hsum_pow0 : (A - 1) ^ (2 * m) + (B - 1) ^ (2 * m) = 0 :=
          (div_eq_zero_iff.mp hquot0).resolve_right (ne_of_gt hPX_pos)
        have h2m_ne : 2 * m ≠ 0 := by omega
        have hA1_nn : 0 ≤ (A - 1) ^ (2 * m) := by
          rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
        have hB1_nn : 0 ≤ (B - 1) ^ (2 * m) := by
          rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
        have hA_eq1 : A = 1 := by
          have hp0 : (A - 1) ^ (2 * m) = 0 := by linarith only [hsum_pow0, hA1_nn, hB1_nn]
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hp0)
        have hB_eq1 : B = 1 := by
          have hp0 : (B - 1) ^ (2 * m) = 0 := by linarith only [hsum_pow0, hA1_nn, hB1_nn]
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hp0)
        have ht_eq : u / (u + v) - 1 / 2 = 0 := by
          have hlogA := congrArg Real.log hA_eq1
          dsimp [A] at hlogA
          rw [Real.log_rpow (by norm_num : (0 : ℝ) < 4), Real.log_one] at hlogA
          have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num : (1 : ℝ) < 4)
          exact (mul_eq_zero.mp hlogA).resolve_right (ne_of_gt hlog4_pos)
        have hq_eq : 1 / (u + v) - 1 = 0 := by
          have hlogB := congrArg Real.log hB_eq1
          dsimp [B] at hlogB
          rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_one] at hlogB
          exact (mul_eq_zero.mp hlogB).resolve_right (ne_of_gt hlog2_pos)
        have hh1 : u + v = 1 := by
          have h1 : 1 / (u + v) = 1 := sub_eq_zero.mp hq_eq
          have hm := (div_eq_iff (ne_of_gt huv_pos)).mp h1
          linarith only [hm]
        have hu_half : u = 1 / 2 := by
          rw [hh1, div_one] at ht_eq
          linarith only [ht_eq]
        have hv_half : v = 1 / 2 := by linarith only [hh1, hu_half]
        apply Prod.ext <;> dsimp [w₀]
        · exact hu_half
        · exact hv_half
    · intro hw
      have hu_eq : u = 1 / 2 := congrArg Prod.fst hw
      have hv_eq : v = 1 / 2 := congrArg Prod.snd hw
      subst hu_eq; subst hv_eq
      have hgap := hgap_pos_uv (u := 1 / 2) (v := 1 / 2) (by norm_num)
      dsimp at hgap
      have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
      have h2 : (1 / 2 : ℝ) / ((1 / 2 : ℝ) + 1 / 2) - 1 / 2 = 0 := by norm_num
      have h3 : (1 : ℝ) / ((1 / 2 : ℝ) + 1 / 2) - 1 = 0 := by norm_num
      rw [h2, h3, Real.rpow_zero, Real.rpow_zero, sub_self,
          zero_pow (by omega : 2 * m ≠ 0), add_zero, zero_div, add_zero, Real.log_one, mul_zero] at hgap
      exact sub_eq_zero.mp hgap
  -- Optimal spectral rate `optimalSpectralRate X Y = 1`!
  have hY_ne : Y 0 ≠ Y 1 := by
    intro hsame
    have hg11 : spectralLogMoment Y 1 1 = 0 := by
      rw [spectralLogMoment_one_one hY_val,
        (rootFidelity_eq_one_iff_eq (hY_val 0) (by rw [← hsame]; exact hY_val 0)).mpr hsame,
        Real.log_one, mul_zero]
    have hb := spectralLogMoment_bounds_on_unit_square hY_val hY_no
      (zero_le_one : (0 : ℝ) ≤ 1) (le_refl 1) (zero_le_one : (0 : ℝ) ≤ 1) (le_refl 1)
    linarith only [hY_g0, hb.2.1, hg11, hlog2_pos]
  have hR_eq1 : optimalSpectralRate X Y = 1 := by
    rcases spectralRatioSet_nonempty_and_bddBelow hX_val hX_no hY_val hY_no hY_ne with
      ⟨hne_S, hbdd_S⟩
    apply le_antisymm
    · have hgY_w0_pos : 0 < spectralLogMoment Y (1 / 2) (1 / 2) := by
        have hb := spectralLogMoment_bounds_on_unit_square hY_val hY_no
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        exact lt_of_lt_of_le hlog2_pos (le_trans hY_g0 hb.2.1)
      have heq_w0 : spectralLogMoment X (1 / 2) (1 / 2) = spectralLogMoment Y (1 / 2) (1 / 2) :=
        (huniq_eq (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩).mpr rfl
      have hmem1 : (1 : ℝ) ∈ spectralRatioSet X Y := by
        refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩,
          hgY_w0_pos, ?_⟩
        rw [heq_w0, div_self (ne_of_gt hgY_w0_pos)]
      exact csInf_le hbdd_S hmem1
    · refine le_csInf hne_S ?_
      rintro q ⟨u, hu, v, hv, hgY_pos, rfl⟩
      exact (one_le_div hgY_pos).mpr (hglobal_ge u hu v hv)
  -- Two-sided isotropic `2 m`-th order contact bounds in the ball `l2Dist w w₀ ≤ 1 / 8`!
  -- Constants:
  let M_PX : ℝ := 5 + 2 * (4 : ℝ) ^ (2 * m)
  have hM_PX_pos : 1 < M_PX := by
    dsimp [M_PX]
    have h4_pos : 0 < (4 : ℝ) ^ (2 * m) := pow_pos (by norm_num) _
    linarith only [h4_pos]
  let c_m : ℝ := (3 / (16 * M_PX)) * ((1 / 144 : ℝ)) ^ m
  let C_m : ℝ := 3 * (128 : ℝ) ^ m
  have hcm_pos : 0 < c_m := by
    dsimp [c_m]
    exact mul_pos (div_pos (by norm_num) (by linarith only [hM_PX_pos]))
      (pow_pos (by norm_num) m)
  have hcm_le_Cm : c_m ≤ C_m := by
    have hc_le1 : c_m ≤ 1 := by
      dsimp [c_m]
      have h1 : 3 / (16 * M_PX) ≤ 1 := by
        rw [div_le_one (by linarith only [hM_PX_pos])]
        linarith only [hM_PX_pos]
      have h2 : ((1 / 144 : ℝ)) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith only [h1, h2, show (0 : ℝ) ≤ ((1 / 144 : ℝ)) ^ m from pow_nonneg (by norm_num) m]
    have hC_ge1 : 1 ≤ C_m := by
      dsimp [C_m]
      have h1 : (1 : ℝ) ≤ (128 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith only [h1]
    exact le_trans hc_le1 hC_ge1
  refine ⟨hX_val, hX_no, hY_val, hY_no, hX_zero, hY_zero, hglobal_ge, huniq_eq, hR_eq1,
    ⟨c_m, C_m, hcm_pos, hcm_le_Cm, ?_⟩⟩
  intro w hw_dist
  let δu : ℝ := w.1 - 1 / 2
  let δv : ℝ := w.2 - 1 / 2
  have hdist_sq : δu ^ 2 + δv ^ 2 ≤ (1 / 8) ^ 2 := by
    have h1 : (l2Dist w w₀) ^ 2 ≤ (1 / 8) ^ 2 :=
      pow_le_pow_left₀ (l2Dist_nonneg w w₀) hw_dist 2
    rwa [l2Dist_sq] at h1
  have hδu_abs : |δu| ≤ 1 / 8 := by
    have hsq : |δu| ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [sq_abs]; nlinarith only [hdist_sq, sq_nonneg δv]
    nlinarith only [hsq, abs_nonneg δu]
  have hδv_abs : |δv| ≤ 1 / 8 := by
    have hsq : |δv| ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [sq_abs]; nlinarith only [hdist_sq, sq_nonneg δu]
    nlinarith only [hsq, abs_nonneg δv]
  have hw1_mem : w.1 ∈ Set.Icc (0 : ℝ) 1 := by
    have h := abs_le.mp hδu_abs; dsimp [δu] at h
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hw2_mem : w.2 ∈ Set.Icc (0 : ℝ) 1 := by
    have h := abs_le.mp hδv_abs; dsimp [δv] at h
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  let h : ℝ := w.1 + w.2
  have hh_bounds : 3 / 4 ≤ h ∧ h ≤ 5 / 4 := by
    have h1 := abs_le.mp hδu_abs
    have h2 := abs_le.mp hδv_abs
    dsimp [δu, δv, h] at h1 h2 ⊢
    exact ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
  have hh_pos : 0 < h := lt_of_lt_of_le (by norm_num) hh_bounds.1
  have hh_ne : h ≠ 0 := ne_of_gt hh_pos
  have hgap := hgap_pos_uv (u := w.1) (v := w.2) hh_pos
  dsimp at hgap
  let α : ℝ := w.1 / h - 1 / 2
  let β : ℝ := 1 / h - 1
  have hα_eq : α = (δu - δv) / (2 * h) := by
    have hw_sub : δu - δv = 2 * w.1 - h := by dsimp [δu, δv, h]; ring
    dsimp [α]; rw [hw_sub]; field_simp [hh_ne]
  have hβ_eq : β = -(δu + δv) / h := by
    have hw_add : δu + δv = h - 1 := by dsimp [δu, δv, h]; ring
    dsimp [β]; rw [hw_add]; field_simp [hh_ne]; ring
  -- Quadratic equivalence between `α² + β²` and `‖w - w₀‖₂²`:
  have hαβ_quad : (2 / 9) * (l2Dist w w₀) ^ 2 ≤ α ^ 2 + β ^ 2 ∧
      α ^ 2 + β ^ 2 ≤ 4 * (l2Dist w w₀) ^ 2 := by
    have hsum_δ : (δu - δv) ^ 2 + (δu + δv) ^ 2 = 2 * (l2Dist w w₀) ^ 2 := by
      rw [l2Dist_sq]; dsimp [δu, δv, w₀]; ring
    have hα2 : α ^ 2 = (δu - δv) ^ 2 / (4 * h ^ 2) := by rw [hα_eq, div_pow]; ring
    have hβ2 : β ^ 2 = (δu + δv) ^ 2 / h ^ 2 := by rw [hβ_eq, div_pow, neg_sq]
    have hh2_bounds : 9 / 16 ≤ h ^ 2 ∧ h ^ 2 ≤ 9 / 4 := by
      exact ⟨by nlinarith only [hh_bounds.1], by nlinarith only [hh_bounds.2, hh_bounds.1]⟩
    have h4h2_le : 4 * h ^ 2 ≤ 9 := by linarith only [hh2_bounds.2]
    have hh2_le9 : h ^ 2 ≤ 9 := by linarith only [hh2_bounds.2]
    have h4h2_pos : 0 < 4 * h ^ 2 := by positivity
    have hh2_pos : 0 < h ^ 2 := by positivity
    have hα_low : (δu - δv) ^ 2 / 9 ≤ α ^ 2 := by
      rw [hα2, div_le_div_iff₀ (by norm_num) h4h2_pos]
      nlinarith only [h4h2_le, sq_nonneg (δu - δv)]
    have hβ_low : (δu + δv) ^ 2 / 9 ≤ β ^ 2 := by
      rw [hβ2, div_le_div_iff₀ (by norm_num) hh2_pos]
      nlinarith only [hh2_le9, sq_nonneg (δu + δv)]
    have hα_up : α ^ 2 ≤ 2 * (δu - δv) ^ 2 := by
      rw [hα2, div_le_iff₀ h4h2_pos]
      nlinarith only [hh2_bounds.1, sq_nonneg (δu - δv)]
    have hβ_up : β ^ 2 ≤ 2 * (δu + δv) ^ 2 := by
      rw [hβ2, div_le_iff₀ hh2_pos]
      nlinarith only [hh2_bounds.1, sq_nonneg (δu + δv)]
    exact ⟨by linarith only [hα_low, hβ_low, hsum_δ], by linarith only [hα_up, hβ_up, hsum_δ]⟩
  -- Bound `|log 4 * α| ≤ 1 / 2` and `|log 2 * β| ≤ 1 / 2`!
  rcases log2_bounds with ⟨hlog2_low, hlog2_up⟩
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; rfl
  have hα_abs : |α| ≤ 1 / 6 := by
    rw [hα_eq, abs_div, abs_of_pos (by linarith only [hh_pos] : 0 < 2 * h),
        div_le_iff₀ (by linarith only [hh_pos] : 0 < 2 * h)]
    have h1 : |δu - δv| ≤ |δu| + |δv| := by
      have heq : δu - δv = δu + (-δv) := by ring
      rw [heq]; simpa using abs_add_le δu (-δv)
    linarith only [h1, hδu_abs, hδv_abs, hh_bounds.1]
  have hβ_abs : |β| ≤ 1 / 3 := by
    rw [hβ_eq, abs_div, abs_neg, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
    have h1 := abs_add_le δu δv
    linarith only [h1, hδu_abs, hδv_abs, hh_bounds.1]
  have hxA_abs : |Real.log 4 * α| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by linarith only [hlog4_eq, hlog2_pos]), hlog4_eq]
    nlinarith only [hlog2_up, hα_abs, abs_nonneg α]
  have hxB_abs : |Real.log 2 * β| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hlog2_pos]
    nlinarith only [hlog2_up, hβ_abs, abs_nonneg β]
  let A : ℝ := (4 : ℝ) ^ α
  let B : ℝ := (2 : ℝ) ^ β
  have hA_exp : A = Real.exp (Real.log 4 * α) := Real.rpow_def_of_pos (by norm_num) α
  have hB_exp : B = Real.exp (Real.log 2 * β) := Real.rpow_def_of_pos (by norm_num) β
  have hl4_bounds : 1 ≤ Real.log 4 ∧ Real.log 4 ≤ 2 :=
    ⟨by linarith only [hlog4_eq, hlog2_low], by linarith only [hlog4_eq, hlog2_up]⟩
  have hA_two : (1 / 4) * |α| ≤ |A - 1| ∧ |A - 1| ≤ 4 * |α| := by
    rw [hA_exp]
    rcases exp_sub_one_two_sided hxA_abs with ⟨hl, hu⟩
    rw [abs_mul, abs_of_pos (by linarith only [hl4_bounds.1] : 0 < Real.log 4)] at hl hu
    have h1 : (1 / 4) * |α| ≤ (1 / 2) * (Real.log 4 * |α|) := by
      have hm := mul_le_mul_of_nonneg_right hl4_bounds.1 (abs_nonneg α)
      linarith only [hm, abs_nonneg α]
    have h2 : 2 * (Real.log 4 * |α|) ≤ 4 * |α| := by
      have hm := mul_le_mul_of_nonneg_right hl4_bounds.2 (abs_nonneg α)
      linarith only [hm]
    exact ⟨le_trans h1 hl, le_trans hu h2⟩
  have hB_two : (1 / 4) * |β| ≤ |B - 1| ∧ |B - 1| ≤ 2 * |β| := by
    rw [hB_exp]
    rcases exp_sub_one_two_sided hxB_abs with ⟨hl, hu⟩
    rw [abs_mul, abs_of_pos hlog2_pos] at hl hu
    have h1 : (1 / 4) * |β| ≤ (1 / 2) * (Real.log 2 * |β|) := by
      have hm := mul_le_mul_of_nonneg_right hlog2_low (abs_nonneg β)
      linarith only [hm]
    have h2 : 2 * (Real.log 2 * |β|) ≤ 2 * |β| := by
      have hm := mul_le_mul_of_nonneg_right hlog2_up (abs_nonneg β)
      linarith only [hm]
    exact ⟨le_trans h1 hl, le_trans hu h2⟩
  have hAB_sq : (1 / 72) * (l2Dist w w₀) ^ 2 ≤ (A - 1) ^ 2 + (B - 1) ^ 2 ∧
      (A - 1) ^ 2 + (B - 1) ^ 2 ≤ 64 * (l2Dist w w₀) ^ 2 := by
    have hA_sq_l : (1 / 16) * α ^ 2 ≤ (A - 1) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hA_two.1 2
      rw [mul_pow, sq_abs, sq_abs] at h; linarith only [h]
    have hB_sq_l : (1 / 16) * β ^ 2 ≤ (B - 1) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hB_two.1 2
      rw [mul_pow, sq_abs, sq_abs] at h; linarith only [h]
    have hA_sq_u : (A - 1) ^ 2 ≤ 16 * α ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hA_two.2 2
      rw [mul_pow, sq_abs, sq_abs] at h; linarith only [h]
    have hB_sq_u : (B - 1) ^ 2 ≤ 4 * β ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hB_two.2 2
      rw [mul_pow, sq_abs, sq_abs] at h; linarith only [h]
    refine ⟨?_, ?_⟩
    · have h1 : (1 / 16) * (α ^ 2 + β ^ 2) ≤ (A - 1) ^ 2 + (B - 1) ^ 2 := by
        linarith only [hA_sq_l, hB_sq_l]
      have h2 := hαβ_quad.1
      nlinarith only [h1, h2]
    · have h1 : (A - 1) ^ 2 + (B - 1) ^ 2 ≤ 16 * (α ^ 2 + β ^ 2) := by
        nlinarith only [hA_sq_u, hB_sq_u, sq_nonneg β]
      have h2 := hαβ_quad.2
      nlinarith only [h1, h2]
  -- Bound `(A - 1)^{2 m} + (B - 1)^{2 m}` from both sides by `(l2Dist w w₀)^{2 m}`!
  have hpow2m_bounds :
      ((1 / 144 : ℝ)) ^ m * (l2Dist w w₀) ^ (2 * m) ≤ (A - 1) ^ (2 * m) + (B - 1) ^ (2 * m) ∧
      (A - 1) ^ (2 * m) + (B - 1) ^ (2 * m) ≤ 2 * (64 : ℝ) ^ m * (l2Dist w w₀) ^ (2 * m) := by
    let X_sq := (A - 1) ^ 2
    let Y_sq := (B - 1) ^ 2
    have hX_nn : 0 ≤ X_sq := sq_nonneg _
    have hY_nn : 0 ≤ Y_sq := sq_nonneg _
    have hrewrite : (A - 1) ^ (2 * m) + (B - 1) ^ (2 * m) = X_sq ^ m + Y_sq ^ m := by
      rw [pow_mul, pow_mul]
    rw [hrewrite]
    have hdist_2m : ((l2Dist w w₀) ^ 2) ^ m = (l2Dist w w₀) ^ (2 * m) := by rw [← pow_mul]
    refine ⟨?_, ?_⟩
    · -- `X_sq ^ m + Y_sq ^ m ≥ (max X_sq Y_sq) ^ m ≥ ((X_sq + Y_sq) / 2) ^ m`
      have hmax_ge : (X_sq + Y_sq) / 2 ≤ max X_sq Y_sq := by
        rcases le_total X_sq Y_sq with hle | hge
        · rw [max_eq_right hle]; linarith only [hle]
        · rw [max_eq_left hge]; linarith only [hge]
      have hmax_pow_le : (max X_sq Y_sq) ^ m ≤ X_sq ^ m + Y_sq ^ m := by
        rcases max_choice X_sq Y_sq with hL | hR
        · rw [hL]; linarith only [pow_nonneg hY_nn m]
        · rw [hR]; linarith only [pow_nonneg hX_nn m]
      have hlow1 : ((1 / 144 : ℝ) * (l2Dist w w₀) ^ 2) ≤ (X_sq + Y_sq) / 2 := by
        have h := hAB_sq.1; dsimp [X_sq, Y_sq]; linarith only [h]
      have hlow_pow := pow_le_pow_left₀ (by positivity) (le_trans hlow1 hmax_ge) m
      rw [mul_pow, hdist_2m] at hlow_pow
      exact le_trans hlow_pow hmax_pow_le
    · -- `X_sq ^ m + Y_sq ^ m ≤ 2 * (X_sq + Y_sq) ^ m ≤ 2 * (64 * dist²) ^ m`
      have hX_le : X_sq ^ m ≤ (X_sq + Y_sq) ^ m :=
        pow_le_pow_left₀ hX_nn (by linarith only [hY_nn]) m
      have hY_le : Y_sq ^ m ≤ (X_sq + Y_sq) ^ m :=
        pow_le_pow_left₀ hY_nn (by linarith only [hX_nn]) m
      have hup_pow := pow_le_pow_left₀ (add_nonneg hX_nn hY_nn) hAB_sq.2 m
      rw [mul_pow, hdist_2m] at hup_pow
      linarith only [hX_le, hY_le, hup_pow]
  -- Bound `1 ≤ polyPX m A B ≤ M_PX` and `0 ≤ ((A - 1)^{2 m} + (B - 1)^{2 m}) / polyPX m A B ≤ 2`!
  have hA_le2 : A ≤ 2 ∧ 0 < A := by
    have h1 := hA_two.2
    have h2 : |A - 1| ≤ 2 / 3 := le_trans h1 (by linarith only [hα_abs])
    have h3 := (abs_le.mp h2).2
    exact ⟨by linarith only [h3], Real.rpow_pos_of_pos (by norm_num) _⟩
  have hB_le2 : B ≤ 2 ∧ 0 < B := by
    have h1 := hB_two.2
    have h2 : |B - 1| ≤ 2 / 3 := le_trans h1 (by linarith only [hβ_abs])
    have h3 := (abs_le.mp h2).2
    exact ⟨by linarith only [h3], Real.rpow_pos_of_pos (by norm_num) _⟩
  have hPX_bounds : 1 ≤ polyPX m A B ∧ polyPX m A B ≤ M_PX := by
    refine ⟨le_of_lt (polyPX_gt_one hA_le2.2 hB_le2.2), ?_⟩
    unfold polyPX polyDMinus
    have hsum_ch : (∑ k ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) k : ℝ)) =
        (2 : ℝ) ^ (2 * m) := by
      exact_mod_cast (Nat.sum_range_choose (2 * m))
    have hsum_bound : ∀ {T : ℝ}, 0 ≤ T → T ≤ 2 →
        (∑ k ∈ Finset.range (2 * m + 1), binomNegCoeff m k * T ^ k) ≤ (4 : ℝ) ^ (2 * m) := by
      intro T hT0 hT2
      have h1 : (∑ k ∈ Finset.range (2 * m + 1), binomNegCoeff m k * T ^ k) ≤
          ∑ k ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) k : ℝ) * (2 : ℝ) ^ (2 * m) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_le : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hc_le : binomNegCoeff m k ≤ (Nat.choose (2 * m) k : ℝ) := by
          unfold binomNegCoeff; split_ifs
          · exact le_refl _
          · exact Nat.cast_nonneg _
        have hTk : T ^ k ≤ (2 : ℝ) ^ (2 * m) :=
          le_trans (pow_le_pow_left₀ hT0 hT2 k)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_le)
        exact mul_le_mul hc_le hTk (pow_nonneg hT0 k) (Nat.cast_nonneg _)
      rw [← Finset.sum_mul, hsum_ch] at h1
      have h24 : (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ (2 * m) := by
        rw [← mul_pow]; norm_num
      rwa [h24] at h1
    have hsA := hsum_bound (le_of_lt hA_le2.2) hA_le2.1
    have hsB := hsum_bound (le_of_lt hB_le2.2) hB_le2.1
    dsimp [M_PX]
    linarith only [hA_le2.1, hB_le2.1, hsA, hsB]
  let s_q : ℝ := ((A - 1) ^ (2 * m) + (B - 1) ^ (2 * m)) / polyPX m A B
  have hs_q_bounds : 0 ≤ s_q ∧ s_q ≤ 2 := by
    have hnum_nn : 0 ≤ (A - 1) ^ (2 * m) + (B - 1) ^ (2 * m) := by
      rw [pow_mul, pow_mul]
      exact add_nonneg (pow_nonneg (sq_nonneg _) m) (pow_nonneg (sq_nonneg _) m)
    have hA1_le1 : |A - 1| ≤ 1 :=
      le_trans hA_two.2 (by linarith only [hα_abs])
    have hB1_le1 : |B - 1| ≤ 1 :=
      le_trans hB_two.2 (by linarith only [hβ_abs])
    have hnum_le2 : (A - 1) ^ (2 * m) + (B - 1) ^ (2 * m) ≤ 2 := by
      have h1 : (A - 1) ^ (2 * m) ≤ 1 := by
        rw [pow_mul, ← sq_abs]
        exact pow_le_one₀ (sq_nonneg _) (by nlinarith only [hA1_le1, abs_nonneg (A - 1)])
      have h2 : (B - 1) ^ (2 * m) ≤ 1 := by
        rw [pow_mul, ← sq_abs]
        exact pow_le_one₀ (sq_nonneg _) (by nlinarith only [hB1_le1, abs_nonneg (B - 1)])
      linarith only [h1, h2]
    dsimp [s_q]
    exact ⟨div_nonneg hnum_nn (le_trans zero_le_one hPX_bounds.1),
      (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hPX_bounds.1)).mpr
        (by linarith only [hnum_le2, hPX_bounds.1])⟩
  rcases log_one_add_two_sided hs_q_bounds.1 hs_q_bounds.2 with ⟨hlog_l, hlog_u⟩
  change w.1 ∈ Set.Icc (0 : ℝ) 1 ∧ w.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    c_m * (l2Dist w w₀) ^ (2 * m) ≤ spectralLogMoment X w.1 w.2 - spectralLogMoment Y w.1 w.2 ∧
    spectralLogMoment X w.1 w.2 - spectralLogMoment Y w.1 w.2 ≤ C_m * (l2Dist w w₀) ^ (2 * m)
  refine ⟨hw1_mem, hw2_mem, ?_, ?_⟩
  · -- Lower contact bound `c_m * ‖w - w₀‖₂^{2 m} ≤ g_X(w) - g_Y(w)`
    rw [hgap]
    change c_m * (l2Dist w w₀) ^ (2 * m) ≤ h * Real.log (1 + s_q)
    have hsq_low : (((1 / 144 : ℝ)) ^ m * (l2Dist w w₀) ^ (2 * m)) / M_PX ≤ s_q := by
      dsimp [s_q]
      have hPX_pos : 0 < polyPX m A B := lt_of_lt_of_le zero_lt_one hPX_bounds.1
      have hMPX_pos : 0 < M_PX := lt_trans zero_lt_one hM_PX_pos
      calc
        (((1 / 144 : ℝ)) ^ m * (l2Dist w w₀) ^ (2 * m)) / M_PX
            ≤ (((1 / 144 : ℝ)) ^ m * (l2Dist w w₀) ^ (2 * m)) / polyPX m A B := by
              rw [div_le_div_iff₀ hMPX_pos hPX_pos]
              have hnn : 0 ≤ ((1 / 144 : ℝ)) ^ m * (l2Dist w w₀) ^ (2 * m) :=
                mul_nonneg (pow_nonneg (by norm_num) m) (pow_nonneg (l2Dist_nonneg _ _) _)
              nlinarith only [hnn, hPX_bounds.2]
        _ ≤ ((A - 1) ^ (2 * m) + (B - 1) ^ (2 * m)) / polyPX m A B :=
              div_le_div_of_nonneg_right hpow2m_bounds.1 (le_of_lt hPX_pos)
    have hl1 : (1 / 4) * ((((1 / 144 : ℝ)) ^ m * (l2Dist w w₀) ^ (2 * m)) / M_PX) ≤
        Real.log (1 + s_q) := by
      linarith only [hlog_l, hsq_low]
    have hlog_nn : 0 ≤ Real.log (1 + s_q) := by linarith only [hlog_l, hs_q_bounds.1]
    calc
      c_m * (l2Dist w w₀) ^ (2 * m)
          = (3 / 4) * ((1 / 4) * ((((1 / 144 : ℝ)) ^ m * (l2Dist w w₀) ^ (2 * m)) / M_PX)) := by
            dsimp [c_m]
            rw [div_mul_eq_div_div]
            ring
      _ ≤ (3 / 4) * Real.log (1 + s_q) := mul_le_mul_of_nonneg_left hl1 (by norm_num)
      _ ≤ h * Real.log (1 + s_q) := mul_le_mul_of_nonneg_right hh_bounds.1 hlog_nn
  · -- Upper contact bound `g_X(w) - g_Y(w) ≤ C_m * ‖w - w₀‖₂^{2 m}`
    rw [hgap]
    change h * Real.log (1 + s_q) ≤ C_m * (l2Dist w w₀) ^ (2 * m)
    have hsq_up : s_q ≤ 2 * (64 : ℝ) ^ m * (l2Dist w w₀) ^ (2 * m) := by
      dsimp [s_q]
      have hPX_pos : 0 < polyPX m A B := lt_of_lt_of_le zero_lt_one hPX_bounds.1
      rw [div_le_iff₀ hPX_pos]
      have hnn : 0 ≤ 2 * (64 : ℝ) ^ m * (l2Dist w w₀) ^ (2 * m) :=
        mul_nonneg (by positivity) (pow_nonneg (l2Dist_nonneg _ _) _)
      nlinarith only [hpow2m_bounds.2, hPX_bounds.1, hnn]
    have hlog_nn : 0 ≤ Real.log (1 + s_q) := by linarith only [hlog_l, hs_q_bounds.1]
    have hh_le_32 : h ≤ 3 / 2 := by linarith only [hh_bounds.2]
    have h128_le : (64 : ℝ) ^ m ≤ (128 : ℝ) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have hd_nn : 0 ≤ (l2Dist w w₀) ^ (2 * m) := pow_nonneg (l2Dist_nonneg _ _) _
    calc
      h * Real.log (1 + s_q)
          ≤ (3 / 2) * (2 * (64 : ℝ) ^ m * (l2Dist w w₀) ^ (2 * m)) := by
            have hm1 := mul_le_mul hh_le_32 (le_trans hlog_u hsq_up) hlog_nn (by norm_num)
            exact hm1
      _ = 3 * (64 : ℝ) ^ m * (l2Dist w w₀) ^ (2 * m) := by ring
      _ ≤ 3 * (128 : ℝ) ^ m * (l2Dist w w₀) ^ (2 * m) := by
            nlinarith only [h128_le, hd_nn]
      _ = C_m * (l2Dist w w₀) ^ (2 * m) := by dsimp [C_m]

end ZeroInterDuality

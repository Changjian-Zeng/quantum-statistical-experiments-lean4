import PureBoundaryPower.QubitBoundaryPowerOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Dimension-Free Log-Trace Stability and Sharp Fourth-Order Pauli Qubit Asymptotics

This file establishes Pillar III of the library:
1. Dimension-free `1`-Lipschitz stability of `log Tr(exp X)` with respect to the L2 operator norm:
   `|log Tr(exp X) - log Tr(exp Y)| ≤ ‖X - Y‖` for all dimensions `d ≥ 1` and all Hermitian
   matrices `X, Y ∈ Matrix (Fin d) (Fin d) ℂ` (with Lipschitz constant identically `1`).
2. Dimension-free operator-norm error bounds for the weighted operator geometric mean
   `‖T log(e^(a H) #_θ e^(b K)) - (s H + q K)‖ ≤ C_{R, s} a b`
   (`T = s / a + q / b`, `θ = (q / b) / T`) and for the sandwiched exponential product
   `‖z log(e^(q K / (2 z)) e^(s H / z) e^(q K / (2 z))) - (s H + q K)‖ ≤ C'_{R, s} min(a^2, b^2)`
   (`z = max(s / a, q / b)`), yielding the dimension-free asymmetric two-sided stability sandwich
   `-C_{R, s} a b ≤ log ϕ(P, Q) - log Tr(exp(s log P + q log Q)) ≤ C'_{R, s} min(a^2, b^2)`
   for every reading `ϕ ∈ [G, F]` and all `P, Q ≻ 0` with `‖log P‖, ‖log Q‖ ≤ R / 2`.
3. Explicit hyperbolic closed forms on true `Matrix (Fin 2) (Fin 2) ℂ` for the noncommuting Pauli
   qubit input `P(ε) = exp(ε Z)`, `Q(ε) = exp(ε X)`:
   - `L(ε) = Tr(exp(s ε Z + q ε X)) = 2 cosh(ε √(s^2 + q^2))`;
   - `F(ε) = Tr((Q^(q / (2 z)) P^(s / z) Q^(q / (2 z)))^z) = 2 cosh(z r_F(ε))`
     with `cosh r_F(ε) = cosh(u s ε) cosh(u q ε)` (`u = 1 / z = min(a / s, b / q)`);
   - `P^a #_θ Q^b = (sinh((1 - θ) r_G) P^a + sinh(θ r_G) Q^b) / sinh r_G` for `ε ≠ 0`
     where `cosh r_G(ε) = cosh(a ε) cosh(b ε)`, and `G(ε) = Tr((P^a #_θ Q^b)^T) = 2 cosh(T ρ_G(ε))`;
   together with the exact fourth-order asymptotic limits as `ε → 0`:
   - `(log G(ε) - log L(ε)) / ε^4 → -(1 / 3) s q a b`;
   - `(log F(ε) - log L(ε)) / ε^4 → (1 / 6) u^2 s^2 q^2 = (1 / 6) min(q^2 a^2, s^2 b^2)`.
-/

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal Topology
open Matrix Filter Set

namespace PureBoundaryPower

/-! ## Part 1: Dimension-Free 1-Lipschitz Log-Trace Stability and Operator-Norm Bounds -/

private lemma isHermitian_smul_real {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (c : ℝ) : ((c : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  have hij : (Aᴴ) i j = A i j := congrFun (congrFun hA.eq i) j
  simp only [Matrix.conjTranspose_apply] at hij
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul', hij]
  have hc : star (c : ℂ) = (c : ℂ) := by simp
  rw [hc]

private lemma norm_real_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℝ) (x : E) : ‖(c : ℂ) • x‖ = |c| * ‖x‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private lemma one_div_le_one_div_of_le' {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    1 / b ≤ 1 / a :=
  div_le_div_of_nonneg_left zero_le_one ha hab

private lemma div_le_div_both {a b c d : ℝ} (hc : 0 ≤ c) (hac : a ≤ c)
    (hd : 0 < d) (hdb : d ≤ b) : a / b ≤ c / d :=
  le_trans (div_le_div_of_nonneg_right hac (lt_of_lt_of_le hd hdb).le)
    (div_le_div_of_nonneg_left hc hd hdb)

private lemma mul_le_of_le_one_left' {a b : ℝ} (hb : 0 ≤ b) (ha : a ≤ 1) :
    a * b ≤ b := by
  simpa using mul_le_mul_of_nonneg_right ha hb

private lemma pow_le_one' {x : ℝ} (n : ℕ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x ^ n ≤ 1 := by
  simpa using pow_le_pow_left₀ h0 h1 n

private lemma one_le_pow' {x : ℝ} (n : ℕ) (h1 : 1 ≤ x) :
    1 ≤ x ^ n := by
  simpa using pow_le_pow_left₀ zero_le_one h1 n

private lemma realTrace_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    realTrace (A + B) = realTrace A + realTrace B := by
  simp only [realTrace, Matrix.trace_add, Complex.add_re]

private lemma realTrace_real_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    realTrace ((c : ℂ) • A) = c * realTrace A := by
  simp only [realTrace, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma realTrace_one_fin_two :
    realTrace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
  norm_num [realTrace, Matrix.trace_fin_two]

/-! ### Hermitian L2 operator norm via continuous functional calculus -/

/-- Spectral operator-norm bound: for any Hermitian matrix `A ∈ Matrix (Fin d) (Fin d) ℂ`, if
`|f(λ_i)| ≤ C` (`C ≥ 0`) on all eigenvalues of `A`, then `‖hA.cfc f‖ ≤ C`. -/
lemma norm_hermitian_cfc_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i : Fin d, |f (hA.eigenvalues i)| ≤ C) :
    ‖hA.cfc f‖ ≤ C := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hC).mpr fun i => ?_
  simpa [Function.comp_apply] using hf i

/-- Every eigenvalue of a Hermitian matrix `A` has absolute value bounded by the L2 operator norm
`‖A‖`. -/
lemma abs_eigenvalues_le_norm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (i : Fin d) : |hA.eigenvalues i| ≤ ‖A‖ := by
  have h_norm : ‖hA.cfc (fun x => x)‖ =
      ‖(RCLike.ofReal (K := ℂ) ∘ (fun x => x) ∘ hA.eigenvalues)‖ := by
    simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  rw [hermitian_cfc_id] at h_norm
  rw [h_norm]
  have h_le := norm_le_pi_norm (RCLike.ofReal (K := ℂ) ∘ (fun x => x) ∘ hA.eigenvalues) i
  simpa [Function.comp_apply] using h_le

/-- Conversely, if `-c I ≤ A ≤ c I` (`c ≥ 0`) for Hermitian `A`, then `‖A‖ ≤ c`. -/
lemma norm_le_of_smul_one_sandwich {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c)
    (h_low : ((-c : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ A)
    (h_high : A ≤ ((c : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    ‖A‖ ≤ c := by
  have h_eigs : ∀ i : Fin d, |hA.eigenvalues i| ≤ c := by
    intro i
    have h1_eq : A - ((-c : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        hA.cfc (fun x => x + c) := by
      have hsub : A - ((-c : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
          hA.cfc (fun x => x) + (c : ℂ) • hA.cfc (fun _ => 1) := by
        rw [hermitian_cfc_id, hermitian_cfc_one, sub_eq_add_neg, ← neg_smul]
        norm_cast
        simp
      rw [hsub, hermitian_cfc_smul, hermitian_cfc_add]
      refine hermitian_cfc_congr hA fun j => by ring
    have h2_eq : ((c : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A =
        hA.cfc (fun x => c - x) := by
      have hsub : ((c : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A =
          (c : ℂ) • hA.cfc (fun _ => 1) + ((-1 : ℝ) : ℂ) • hA.cfc (fun x => x) := by
        rw [hermitian_cfc_id, hermitian_cfc_one]
        simp [sub_eq_add_neg]
      rw [hsub, hermitian_cfc_smul, hermitian_cfc_smul, hermitian_cfc_add]
      refine hermitian_cfc_congr hA fun j => by ring
    have h_psd1 : (hA.cfc (fun x => x + c)).PosSemidef := h1_eq ▸ Matrix.le_iff.mp h_low
    have h_psd2 : (hA.cfc (fun x => c - x)).PosSemidef := h2_eq ▸ Matrix.le_iff.mp h_high
    have hU : IsUnit (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := Unitary.isUnit_coe
    rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      hU.posSemidef_star_right_conjugate_iff, Matrix.posSemidef_diagonal_iff] at h_psd1 h_psd2
    have hi1 := (RCLike.nonneg_iff.mp (h_psd1 i)).1
    have hi2 := (RCLike.nonneg_iff.mp (h_psd2 i)).1
    simp only [Function.comp_apply, RCLike.ofReal_re] at hi1 hi2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h_norm := norm_hermitian_cfc_le hA (fun x => x) hc h_eigs
  rwa [hermitian_cfc_id] at h_norm

/-- Every Hermitian matrix `H` satisfies `-‖H‖ • 1 ≤ H ≤ ‖H‖ • 1` in the Loewner partial order. -/
lemma hermitian_loewner_norm_bounds {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    ((-‖H‖ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ H ∧
      H ≤ ((‖H‖ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  constructor
  · rw [Matrix.le_iff]
    have h_eq : H - ((-‖H‖ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        hH.cfc (fun x => x + ‖H‖) := by
      have h1 : H - ((-‖H‖ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
          hH.cfc (fun x => x) + ((‖H‖ : ℝ) : ℂ) • hH.cfc (fun _ => 1) := by
        rw [hermitian_cfc_id, hermitian_cfc_one, sub_eq_add_neg, ← neg_smul]
        norm_cast
        simp
      rw [h1, hermitian_cfc_smul, hermitian_cfc_add]
      refine hermitian_cfc_congr hH fun i => by ring
    rw [h_eq]
    exact hermitian_cfc_posSemidef hH fun i => by
      linarith [(abs_le.mp (abs_eigenvalues_le_norm hH i)).1]
  · rw [Matrix.le_iff]
    have h_eq : ((‖H‖ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - H =
        hH.cfc (fun x => ‖H‖ - x) := by
      have h1 : ((‖H‖ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - H =
          ((‖H‖ : ℝ) : ℂ) • hH.cfc (fun _ => 1) + ((-1 : ℝ) : ℂ) • hH.cfc (fun x => x) := by
        rw [hermitian_cfc_id, hermitian_cfc_one]
        simp [sub_eq_add_neg]
      rw [h1, hermitian_cfc_smul, hermitian_cfc_smul, hermitian_cfc_add]
      refine hermitian_cfc_congr hH fun i => by ring
    rw [h_eq]
    exact hermitian_cfc_posSemidef hH fun i => by
      linarith [(abs_le.mp (abs_eigenvalues_le_norm hH i)).2]

lemma realTrace_matExp_pos {d : ℕ} (hd : 0 < d) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.IsHermitian) :
    0 < realTrace (matExp X) := by
  rw [matExp_eq_hermitian_cfc hX, realTrace_hermitian_cfc]
  let i₀ : Fin d := ⟨0, hd⟩
  exact Finset.sum_pos' (fun i _ => (Real.exp_pos _).le) ⟨i₀, Finset.mem_univ i₀, Real.exp_pos _⟩

lemma realTrace_matExp_add_smul_one {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.IsHermitian)
    (c : ℝ) :
    realTrace (matExp (Y + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) =
      Real.exp c * realTrace (matExp Y) := by
  have h_cfc_eq : Y + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = hY.cfc (fun y => y + c) := by
    conv_lhs => rw [← hermitian_cfc_id hY, ← hermitian_cfc_one hY]
    rw [hermitian_cfc_smul, hermitian_cfc_add]
    refine hermitian_cfc_congr hY fun i => by ring
  have hYc_herm : (Y + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
    rw [h_cfc_eq]
    exact hermitian_cfc_isHermitian hY _
  have h_exp_eq : matExp (Y + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      hY.cfc (fun y => Real.exp (y + c)) := by
    calc
      matExp (Y + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
          = cfc Real.exp (Y + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
              rw [matExp_eq_hermitian_cfc hYc_herm, ← hYc_herm.cfc_eq]
      _ = cfc Real.exp (cfc (fun y => y + c) Y) := by
            rw [h_cfc_eq, ← hY.cfc_eq]
      _ = hY.cfc (Real.exp ∘ (fun y => y + c)) := by
            rw [hermitian_cfc_comp hY, hY.cfc_eq]
      _ = hY.cfc (fun y => Real.exp (y + c)) := rfl
  rw [h_exp_eq, matExp_eq_hermitian_cfc hY, realTrace_hermitian_cfc, realTrace_hermitian_cfc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.exp_add, mul_comm]

/-- **Dimension-Free `1`-Lipschitz Stability of `log Tr(exp X)`**:
For every dimension `d ≥ 1` and all Hermitian matrices `X, Y ∈ Matrix (Fin d) (Fin d) ℂ`,
`|log Tr(exp X) - log Tr(exp Y)| ≤ ‖X - Y‖` (with Lipschitz constant identically `1`). -/
theorem abs_log_realTrace_matExp_sub_le {d : ℕ} (hd : 0 < d)
    {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    |Real.log (realTrace (matExp X)) - Real.log (realTrace (matExp Y))| ≤ ‖X - Y‖ := by
  let r := ‖X - Y‖
  have hXY_herm : (X - Y).IsHermitian := hX.sub hY
  obtain ⟨h_low0, h_high0⟩ := hermitian_loewner_norm_bounds hXY_herm
  have h_low : Y + ((-r : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ X := by
    rw [Matrix.le_iff]
    have heq : X - (Y + ((-r : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
        (X - Y) - ((-r : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by abel
    rw [heq]
    exact Matrix.le_iff.mp h_low0
  have h_high : X ≤ Y + ((r : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Matrix.le_iff]
    have heq : (Y + ((r : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) - X =
        ((r : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (X - Y) := by abel
    rw [heq]
    exact Matrix.le_iff.mp h_high0
  have hY_low_herm : (Y + ((-r : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian :=
    hY.add (isHermitian_smul_real Matrix.isHermitian_one (-r))
  have hY_high_herm : (Y + ((r : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian :=
    hY.add (isHermitian_smul_real Matrix.isHermitian_one r)
  have h_tr_low : Real.exp (-r) * realTrace (matExp Y) ≤ realTrace (matExp X) := by
    rw [← realTrace_matExp_add_smul_one hY (-r)]
    exact realTrace_matExp_mono hY_low_herm hX h_low
  have h_tr_high : realTrace (matExp X) ≤ Real.exp r * realTrace (matExp Y) := by
    rw [← realTrace_matExp_add_smul_one hY r]
    exact realTrace_matExp_mono hX hY_high_herm h_high
  have htrX_pos : 0 < realTrace (matExp X) := realTrace_matExp_pos hd hX
  have htrY_pos : 0 < realTrace (matExp Y) := realTrace_matExp_pos hd hY
  have h_log_low := Real.log_le_log (mul_pos (Real.exp_pos _) htrY_pos) h_tr_low
  have h_log_high := Real.log_le_log htrX_pos h_tr_high
  rw [Real.log_mul (Real.exp_pos _).ne' htrY_pos.ne', Real.log_exp] at h_log_low h_log_high
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Mean-value scalar Taylor helpers and Dimension-Free Strang-Splitting Bound -/

private lemma abs_le_of_hasDerivAt_zero {f f' : ℝ → ℝ} {B r : ℝ}
    (hr : 0 ≤ r) (hf0 : f 0 = 0)
    (hderiv : ∀ t ∈ Set.Icc (-r) r, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Set.Icc (-r) r, |f' t| ≤ B) :
    ∀ t ∈ Set.Icc (-r) r, |f t| ≤ B * r := by
  intro t ht
  have h0 : (0 : ℝ) ∈ Set.Icc (-r) r := ⟨by linarith, hr⟩
  have hmvt := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hderiv x hx).hasDerivWithinAt)
    (fun x hx => by simpa [Real.norm_eq_abs] using hbound x hx)
    h0 ht
  simp only [hf0, sub_zero, Real.norm_eq_abs] at hmvt
  have ht_abs : |t| ≤ r := abs_le.mpr ht
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbound 0 h0)
  exact le_trans hmvt (mul_le_mul_of_nonneg_left ht_abs hB)

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
  rw [← Real.exp_add, (by ring : (-1 / 2 : ℝ) + 1 / 2 = 0), Real.exp_zero] at hmul
  linarith

private lemma abs_exp_sub_one_le_two_mul {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  have h_mvt := abs_le_of_hasDerivAt_zero (r := |x|) (B := 2)
    (f := fun t => Real.exp t - 1) (f' := Real.exp)
    (abs_nonneg x) (by simp)
    (fun t _ => (Real.hasDerivAt_exp t).sub_const 1)
    (fun t ht => by
      rw [abs_of_pos (Real.exp_pos t)]
      exact le_trans (Real.exp_le_exp.mpr (le_trans ht.2 hx)) exp_half_le_two)
  exact h_mvt x (le_abs_self x |> fun _ => ⟨neg_abs_le x, le_abs_self x⟩)

private lemma abs_exp_half_sub_one_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp (x / 2) - 1| ≤ |x| := by
  have hdiv : |x / 2| = |x| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hx2 : |x / 2| ≤ 1 / 2 := by linarith
  have h1 := abs_exp_sub_one_le_two_mul hx2
  linarith

private def scalarLogSum (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (x ^ (k + 1)) / ((k : ℝ) + 1)

private lemma one_add_mul_geom_neg (N : ℕ) (x : ℝ) :
    (1 + x) * (∑ k ∈ Finset.range N, (-x) ^ k) = 1 - (-x) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring

private lemma hasDerivAt_scalarLogSum (N : ℕ) (x : ℝ) :
    HasDerivAt (scalarLogSum N) (∑ k ∈ Finset.range N, (-x) ^ k) x := by
  unfold scalarLogSum
  have h_each : ∀ k ∈ Finset.range N,
      HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ k * (t ^ (k + 1)) / ((k : ℝ) + 1)) ((-x) ^ k) x := by
    intro k _
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x :=
      hasDerivAt_pow (k + 1) x
    have h2 := (h1.const_mul ((-1 : ℝ) ^ k)).div_const ((k : ℝ) + 1)
    have h_val : (-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) * x ^ k) / ((k : ℝ) + 1) = (-x) ^ k := by
      push_cast
      have h3 : (-1 : ℝ) ^ k * ((k + 1 : ℝ) * x ^ k) / ((k : ℝ) + 1) = (-1 : ℝ) ^ k * x ^ k := by
        field_simp [hk_ne]
      rw [h3, ← mul_pow]
      ring_nf
    rwa [h_val] at h2
  exact HasDerivAt.fun_sum h_each

private lemma abs_log_one_add_sub_scalarLogSum_le (N : ℕ) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - scalarLogSum N x| ≤ (1 / 2 : ℝ) ^ N := by
  have h_mvt := abs_le_of_hasDerivAt_zero (r := (1 / 2 : ℝ)) (B := 2 * (1 / 2 : ℝ) ^ N)
    (f := fun t => Real.log (1 + t) - scalarLogSum N t)
    (f' := fun t => (-t) ^ N / (1 + t))
    (by norm_num) (by simp [scalarLogSum])
    (fun t ht => by
      have h1t : 0 < 1 + t := by linarith [ht.1]
      have hd_log : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log h1t.ne'
      have hd_sub := hd_log.sub (hasDerivAt_scalarLogSum N t)
      have h_alg : 1 / (1 + t) - (∑ k ∈ Finset.range N, (-t) ^ k) = (-t) ^ N / (1 + t) := by
        have hgeom := one_add_mul_geom_neg N t
        field_simp [h1t.ne']
        linarith
      rwa [h_alg] at hd_sub)
    (fun t ht => by
      have h1t : 1 / 2 ≤ 1 + t := by linarith [ht.1]
      have h1t_pos : 0 < 1 + t := by linarith
      rw [abs_div, abs_pow, abs_neg, abs_of_pos h1t_pos]
      have ht_pow : |t| ^ N ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) N
      calc
        |t| ^ N / (1 + t) ≤ (1 / 2 : ℝ) ^ N / (1 + t) :=
          div_le_div_of_nonneg_right ht_pow h1t_pos.le
        _ ≤ (1 / 2 : ℝ) ^ N / (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h1t
        _ = 2 * (1 / 2 : ℝ) ^ N := by ring)
  have h_res := h_mvt x (abs_le.mp hx)
  linarith

private lemma abs_log_one_add_sub_quad_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 * |x| ^ 3 := by
  have h_mvt := abs_le_of_hasDerivAt_zero (r := |x|) (B := 2 * |x| ^ 2)
    (f := fun t => Real.log (1 + t) - (t - t ^ 2 / 2))
    (f' := fun t => t ^ 2 / (1 + t))
    (abs_nonneg x) (by simp)
    (fun t ht => by
      have h1t : 0 < 1 + t := by linarith [ht.1, hx]
      have hd_log : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log h1t.ne'
      have hd_quad : HasDerivAt (fun u : ℝ => u - u ^ 2 / 2) (1 - t) t := by
        have h1 := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
        have h_eq : (1 : ℝ) - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = 1 - t := by
          push_cast; ring
        rwa [h_eq] at h1
      have hd_sub := hd_log.sub hd_quad
      have h_alg : 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by
        field_simp [h1t.ne']
        ring
      rwa [h_alg] at hd_sub)
    (fun t ht => by
      have h1t : 1 / 2 ≤ 1 + t := by linarith [ht.1, hx]
      have h1t_pos : 0 < 1 + t := by linarith
      rw [abs_div, abs_of_nonneg (sq_nonneg t), abs_of_pos h1t_pos]
      have ht_sq : t ^ 2 ≤ |x| ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) 2
      calc
        t ^ 2 / (1 + t) ≤ |x| ^ 2 / (1 + t) :=
          div_le_div_of_nonneg_right ht_sq h1t_pos.le
        _ ≤ |x| ^ 2 / (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) h1t
        _ = 2 * |x| ^ 2 := by ring)
  have h_res := h_mvt x ⟨neg_abs_le x, le_abs_self x⟩
  calc
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ (2 * |x| ^ 2) * |x| := h_res
    _ = 2 * |x| ^ 3 := by ring

private def matLogSum {d : ℕ} (N : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ k ∈ Finset.range N, (((-1 : ℝ) ^ k / ((k : ℝ) + 1) : ℝ) : ℂ) • (X ^ (k + 1))

private lemma hermitian_cfc_pow {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian)
    (n : ℕ) :
    X ^ n = hX.cfc (fun x => x ^ n) := by
  have h_id : X = hX.cfc (fun x => x) := (hermitian_cfc_id hX).symm
  induction n with
  | zero =>
      rw [pow_zero]
      exact (hermitian_cfc_one hX).symm
  | succ n ih =>
      calc
        X ^ (n + 1) = X ^ n * X := pow_succ X n
        _ = hX.cfc (fun x => x ^ n) * hX.cfc (fun x => x) := by
              rw [ih]
              exact congrArg (hX.cfc (fun x => x ^ n) * ·) h_id
        _ = hX.cfc (fun x => x ^ (n + 1)) := by
              rw [hermitian_cfc_mul]
              refine hermitian_cfc_congr hX fun i => (pow_succ _ n).symm

private lemma hermitian_cfc_zero {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) :
    hX.cfc (fun _ => 0) = 0 := by
  have h := hermitian_cfc_smul hX 0 (fun _ => 1)
  simp only [Complex.ofReal_zero, zero_smul, zero_mul] at h
  exact h.symm

private lemma hermitian_cfc_finset_range_sum {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.IsHermitian) (N : ℕ) (f : ℕ → ℝ → ℝ) :
    (∑ k ∈ Finset.range N, hX.cfc (f k)) =
      hX.cfc (fun x => ∑ k ∈ Finset.range N, f k x) := by
  induction N with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact (hermitian_cfc_zero hX).symm
  | succ N ih =>
      simp only [Finset.sum_range_succ]
      rw [ih, hermitian_cfc_add]

private lemma norm_matLog_one_add_sub_matLogSum_le {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.IsHermitian) (hX_norm : ‖X‖ ≤ 1 / 2) (N : ℕ) :
    ‖matLog (1 + X) - matLogSum N X‖ ≤ (1 / 2 : ℝ) ^ N := by
  have h1X_cfc : (1 : Matrix (Fin d) (Fin d) ℂ) + X = hX.cfc (fun x => 1 + x) := by
    have h_id : X = hX.cfc (fun x => x) := (hermitian_cfc_id hX).symm
    have h_one : (1 : Matrix (Fin d) (Fin d) ℂ) = hX.cfc (fun _ => 1) := (hermitian_cfc_one hX).symm
    calc
      (1 : Matrix (Fin d) (Fin d) ℂ) + X = hX.cfc (fun _ => 1) + hX.cfc (fun x => x) :=
        congrArg₂ (· + ·) h_one h_id
      _ = hX.cfc (fun x => 1 + x) := hermitian_cfc_add hX _ _
  have h1X_herm : ((1 : Matrix (Fin d) (Fin d) ℂ) + X).IsHermitian := by
    rw [h1X_cfc]; exact hermitian_cfc_isHermitian hX _
  have hlog_cfc : matLog (1 + X) = hX.cfc (fun x => Real.log (1 + x)) := by
    calc
      matLog (1 + X) = cfc Real.log (1 + X) := by
        rw [matLog_eq_hermitian_cfc h1X_herm, ← h1X_herm.cfc_eq]
      _ = cfc Real.log (cfc (fun x : ℝ => 1 + x) X) := by
        rw [h1X_cfc, ← hX.cfc_eq]
      _ = hX.cfc (Real.log ∘ (fun x : ℝ => 1 + x)) := by
        rw [hermitian_cfc_comp hX, hX.cfc_eq]
      _ = hX.cfc (fun x => Real.log (1 + x)) := rfl
  have hsum_cfc : matLogSum N X = hX.cfc (scalarLogSum N) := by
    unfold matLogSum scalarLogSum
    have h_terms : ∀ k : ℕ,
        (((-1 : ℝ) ^ k / ((k : ℝ) + 1) : ℝ) : ℂ) • (X ^ (k + 1)) =
          hX.cfc (fun x => (-1 : ℝ) ^ k * (x ^ (k + 1)) / ((k : ℝ) + 1)) := by
      intro k
      rw [hermitian_cfc_pow hX (k + 1), hermitian_cfc_smul]
      refine hermitian_cfc_congr hX fun i => by ring
    simp_rw [h_terms]
    exact hermitian_cfc_finset_range_sum hX N _
  have hdiff_cfc : matLog (1 + X) - matLogSum N X =
      hX.cfc (fun x => Real.log (1 + x) - scalarLogSum N x) := by
    rw [hlog_cfc, hsum_cfc, sub_eq_add_neg]
    have hneg : -hX.cfc (scalarLogSum N) = ((-1 : ℝ) : ℂ) • hX.cfc (scalarLogSum N) := by simp
    rw [hneg, hermitian_cfc_smul, hermitian_cfc_add]
    refine hermitian_cfc_congr hX fun i => by ring
  rw [hdiff_cfc]
  refine norm_hermitian_cfc_le hX _ (by positivity) fun i => ?_
  exact abs_log_one_add_sub_scalarLogSum_le N (le_trans (abs_eigenvalues_le_norm hX i) hX_norm)

private lemma ring_strang_W_decomp {R : Type*} [Ring R] (η α β : R)
    (hα : α = η + η + η * η) :
    let W := (1 + η) * (1 + β) * (1 + η) - 1
    let γ := η * β + β * η + η * β * η
    W = α + β + γ ∧
      (W * W - α * α - β * β) =
        (α * β + β * α) + ((α + β) * γ + γ * (α + β) + γ * γ) ∧
      (2 : ℤ) • γ - (α * β + β * α) =
        (2 : ℤ) • (η * β * η) - ((η * η) * β + β * (η * η)) := by
  intro W γ
  refine ⟨?_, ?_, ?_⟩
  · dsimp [W, γ]
    rw [hα]
    noncomm_ring
  · have hW : W = α + β + γ := by
      dsimp [W, γ]; rw [hα]; noncomm_ring
    rw [hW]
    noncomm_ring
  · dsimp [γ]
    rw [hα]
    noncomm_ring

private lemma ring_strang_D_succ {R : Type*} [Ring R] (W α β γ : R) (hW : W = α + β + γ)
    (n : ℕ) :
    W ^ (n + 2) - α ^ (n + 2) - β ^ (n + 2) =
      W * (W ^ (n + 1) - α ^ (n + 1) - β ^ (n + 1)) +
        (β + γ) * (α ^ (n + 1)) + (α + γ) * (β ^ (n + 1)) := by
  rw [pow_succ' W (n + 1), pow_succ' α (n + 1), pow_succ' β (n + 1)]
  generalize W ^ (n + 1) = Wk, α ^ (n + 1) = Ak, β ^ (n + 1) = Bk
  rw [hW]
  noncomm_ring

private lemma addCommGroup_four_way_split {G : Type*} [AddCommGroup G]
    (lw la lb sw sa sb : G) :
    lw - (la + lb) = (lw - sw) - (la - sa) - (lb - sb) + (sw - sa - sb) := by
  abel

private lemma strang_matLogSum_diff_bound {d : ℕ}
    (η α β W γ : Matrix (Fin d) (Fin d) ℂ) (u v : ℝ)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hu : u ≤ 1 / 10) (hv : v ≤ 1 / 10)
    (hη_norm : ‖η‖ ≤ u) (hα_norm : ‖α‖ ≤ 2 * u) (hβ_norm : ‖β‖ ≤ 2 * v)
    (hγ_def : γ = η * β + β * η + η * β * η)
    (hW_decomp : W = α + β + γ)
    (hD2_decomp : W * W - α * α - β * β =
      (α * β + β * α) + ((α + β) * γ + γ * (α + β) + γ * γ))
    (h_cancel0 : (2 : ℤ) • γ - (α * β + β * α) =
      (2 : ℤ) • (η * β * η) - ((η * η) * β + β * (η * η))) :
    ‖W‖ ≤ 1 / 2 ∧
      ∀ m : ℕ,
        ‖matLogSum (m + 2) W - matLogSum (m + 2) α - matLogSum (m + 2) β‖ ≤
          430 * u * v * (u + v) := by
  have huv_nn : 0 ≤ u * v := mul_nonneg hu0 hv0
  have hη_le_tenth : ‖η‖ ≤ 1 / 10 := le_trans hη_norm hu
  have hα_le_fifth : ‖α‖ ≤ 1 / 5 := by linarith
  have hβ_le_fifth : ‖β‖ ≤ 1 / 5 := by linarith
  have hγ_norm : ‖γ‖ ≤ 5 * u * v := by
    rw [hγ_def]
    have h1 : ‖η * β + β * η + η * β * η‖ ≤ ‖η * β‖ + ‖β * η‖ + ‖η * β * η‖ := by
      linarith [norm_add_le (η * β + β * η) (η * β * η), norm_add_le (η * β) (β * η)]
    have h2 : ‖η * β‖ ≤ ‖η‖ * ‖β‖ := norm_mul_le η β
    have h3 : ‖β * η‖ ≤ ‖η‖ * ‖β‖ := by rw [mul_comm]; exact norm_mul_le β η
    have h4 : ‖η * β * η‖ ≤ ‖η‖ * ‖β‖ * ‖η‖ :=
      le_trans (norm_mul_le (η * β) η) (mul_le_mul_of_nonneg_right h2 (norm_nonneg η))
    have h5 : ‖η‖ * ‖β‖ ≤ 2 * u * v := by
      have := mul_le_mul hη_norm hβ_norm (norm_nonneg β) hu0
      linarith
    have h6 : (‖η‖ * ‖β‖) * ‖η‖ ≤ (2 * u * v) * (1 / 10) :=
      mul_le_mul h5 hη_le_tenth (norm_nonneg η) (by positivity)
    linarith
  have hγ_le_20 : ‖γ‖ ≤ 1 / 20 := by
    have : u * v ≤ (1 / 10) * (1 / 10) := mul_le_mul hu hv hv0 (by norm_num)
    linarith
  have hW_norm_sum : ‖W‖ ≤ 3 * (u + v) := by
    rw [hW_decomp]
    have h1 : ‖α + β + γ‖ ≤ ‖α‖ + ‖β‖ + ‖γ‖ := by
      linarith [norm_add_le (α + β) γ, norm_add_le α β]
    have h2 : 5 * u * v ≤ (1 / 2) * v := by
      have := mul_le_mul_of_nonneg_right hu hv0
      linarith
    linarith
  have hW_le_half : ‖W‖ ≤ 1 / 2 := by
    rw [hW_decomp]
    have h1 : ‖α + β + γ‖ ≤ ‖α‖ + ‖β‖ + ‖γ‖ := by
      linarith [norm_add_le (α + β) γ, norm_add_le α β]
    linarith
  refine ⟨hW_le_half, ?_⟩
  let D : ℕ → Matrix (Fin d) (Fin d) ℂ := fun n => W ^ (n + 1) - α ^ (n + 1) - β ^ (n + 1)
  let E_err : ℝ := u * v * (u + v)
  have hE_nn : 0 ≤ E_err := by positivity
  have h_u2v_le : u ^ 2 * v ≤ E_err := by dsimp [E_err]; nlinarith
  have h_uv2_le : u * v ^ 2 ≤ E_err := by dsimp [E_err]; nlinarith
  have h_quad_term : ‖D 0 - ((1 / 2 : ℝ) : ℂ) • D 1‖ ≤ 30 * E_err := by
    have hD0 : D 0 = γ := by
      dsimp [D]
      simp only [pow_one, hW_decomp]
      abel
    have hD1 : D 1 = (α * β + β * α) + ((α + β) * γ + γ * (α + β) + γ * γ) := by
      dsimp [D]
      simpa [sq] using hD2_decomp
    have h_split : D 0 - ((1 / 2 : ℝ) : ℂ) • D 1 =
        ((1 / 2 : ℝ) : ℂ) • ((2 : ℤ) • γ - (α * β + β * α)) -
        ((1 / 2 : ℝ) : ℂ) • ((α + β) * γ + γ * (α + β) + γ * γ) := by
      have h2γ : ((1 / 2 : ℝ) : ℂ) • ((2 : ℤ) • γ) = γ := by
        rw [two_zsmul, ← two_smul ℂ γ, smul_smul]
        norm_num
      rw [hD0, hD1, smul_sub, h2γ, smul_add]
      abel
    rw [h_split, h_cancel0]
    have h_part1 : ‖((1 / 2 : ℝ) : ℂ) • ((2 : ℤ) • (η * β * η) - ((η * η) * β + β * (η * η)))‖ ≤
        4 * E_err := by
      rw [norm_real_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), two_zsmul]
      have hn1 : ‖(η * β * η + η * β * η) - ((η * η) * β + β * (η * η))‖ ≤
          ‖η * β * η‖ + ‖η * β * η‖ + ‖(η * η) * β‖ + ‖β * (η * η)‖ := by
        linarith [norm_sub_le (η * β * η + η * β * η) ((η * η) * β + β * (η * η)),
          norm_add_le (η * β * η) (η * β * η), norm_add_le ((η * η) * β) (β * (η * η))]
      have hb1 : ‖η * β * η‖ ≤ ‖η‖ ^ 2 * ‖β‖ := by
        have := le_trans (norm_mul_le (η * β) η)
          (mul_le_mul_of_nonneg_right (norm_mul_le η β) (norm_nonneg η))
        linarith [show ‖η‖ * ‖β‖ * ‖η‖ = ‖η‖ ^ 2 * ‖β‖ by ring]
      have hb2 : ‖(η * η) * β‖ ≤ ‖η‖ ^ 2 * ‖β‖ := by
        have := le_trans (norm_mul_le (η * η) β)
          (mul_le_mul_of_nonneg_right (norm_mul_le η η) (norm_nonneg β))
        linarith [show ‖η‖ * ‖η‖ * ‖β‖ = ‖η‖ ^ 2 * ‖β‖ by ring]
      have hb3 : ‖β * (η * η)‖ ≤ ‖η‖ ^ 2 * ‖β‖ := by
        have := le_trans (norm_mul_le β (η * η))
          (mul_le_mul_of_nonneg_left (norm_mul_le η η) (norm_nonneg β))
        linarith [show ‖β‖ * (‖η‖ * ‖η‖) = ‖η‖ ^ 2 * ‖β‖ by ring]
      have h_prod : ‖η‖ ^ 2 * ‖β‖ ≤ 2 * u ^ 2 * v := by
        have hsq : ‖η‖ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (norm_nonneg η) hη_norm 2
        have hm := mul_le_mul hsq hβ_norm (norm_nonneg β) (sq_nonneg _)
        linarith
      linarith
    have h_part2 : ‖((1 / 2 : ℝ) : ℂ) • ((α + β) * γ + γ * (α + β) + γ * γ)‖ ≤ 25 * E_err := by
      rw [norm_real_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hn1 : ‖(α + β) * γ + γ * (α + β) + γ * γ‖ ≤
          2 * (‖α‖ + ‖β‖) * ‖γ‖ + ‖γ‖ * ‖γ‖ := by
        have ha1 := norm_add_le ((α + β) * γ + γ * (α + β)) (γ * γ)
        have ha2 := norm_add_le ((α + β) * γ) (γ * (α + β))
        have hm1 := le_trans (norm_mul_le (α + β) γ)
          (mul_le_mul_of_nonneg_right (norm_add_le α β) (norm_nonneg γ))
        have hm2 := le_trans (norm_mul_le γ (α + β))
          (mul_le_mul_of_nonneg_left (norm_add_le α β) (norm_nonneg γ))
        have hm3 := norm_mul_le γ γ
        linarith
      have hab : ‖α‖ + ‖β‖ ≤ 2 * (u + v) := by linarith
      have hg_ab : ‖γ‖ ≤ 5 * (u + v) := by nlinarith
      have hm_ab : (‖α‖ + ‖β‖) * ‖γ‖ ≤ 10 * E_err := by
        have := mul_le_mul hab hγ_norm (norm_nonneg γ) (by positivity)
        dsimp [E_err]; linarith
      have hm_gg : ‖γ‖ * ‖γ‖ ≤ 25 * E_err := by
        have := mul_le_mul hg_ab hγ_norm (norm_nonneg γ) (by positivity)
        dsimp [E_err]; linarith
      linarith
    linarith [norm_sub_le
      (((1 / 2 : ℝ) : ℂ) • ((2 : ℤ) • (η * β * η) - ((η * η) * β + β * (η * η))))
      (((1 / 2 : ℝ) : ℂ) • ((α + β) * γ + γ * (α + β) + γ * γ))]
  have hD1_norm : ‖D 1‖ ≤ 13 * u * v := by
    have hD1 : D 1 = (α * β + β * α) + ((α + β) * γ + γ * (α + β) + γ * γ) := by
      dsimp [D]; simpa [sq] using hD2_decomp
    rw [hD1]
    have ha1 := norm_add_le (α * β + β * α) ((α + β) * γ + γ * (α + β) + γ * γ)
    have ha2 := norm_add_le (α * β) (β * α)
    have ha3 := norm_add_le ((α + β) * γ + γ * (α + β)) (γ * γ)
    have ha4 := norm_add_le ((α + β) * γ) (γ * (α + β))
    have hm_ab : ‖α * β‖ ≤ 4 * u * v := by
      have := le_trans (norm_mul_le α β) (mul_le_mul hα_norm hβ_norm (norm_nonneg β) (by positivity))
      linarith
    have hm_ba : ‖β * α‖ ≤ 4 * u * v := by
      have := le_trans (norm_mul_le β α) (mul_le_mul hβ_norm hα_norm (norm_nonneg α) (by positivity))
      linarith
    have hab_le : ‖α + β‖ ≤ 2 / 5 := le_trans (norm_add_le α β) (by linarith)
    have hm_abg : ‖(α + β) * γ‖ ≤ 2 * u * v := by
      have := le_trans (norm_mul_le (α + β) γ)
        (mul_le_mul hab_le hγ_norm (norm_nonneg γ) (by norm_num))
      linarith
    have hm_gab : ‖γ * (α + β)‖ ≤ 2 * u * v := by
      have := le_trans (norm_mul_le γ (α + β))
        (mul_le_mul hγ_norm hab_le (norm_nonneg _) (by positivity))
      linarith
    have hm_gg : ‖γ * γ‖ ≤ u * v := by
      have := le_trans (norm_mul_le γ γ) (mul_le_mul hγ_le_20 hγ_norm (norm_nonneg γ) (by norm_num))
      linarith
    linarith
  have hbg_bound : ‖β + γ‖ ≤ (5 / 2) * v := by
    have ha := norm_add_le β γ
    have hg : ‖γ‖ ≤ (1 / 2) * v := by
      have := mul_le_mul_of_nonneg_right hu hv0
      linarith
    linarith
  have hag_bound : ‖α + γ‖ ≤ (5 / 2) * u := by
    have ha := norm_add_le α γ
    have hg : ‖γ‖ ≤ (1 / 2) * u := by
      have := mul_le_mul_of_nonneg_left hv hu0
      linarith
    linarith
  have hDm_norm : ∀ m : ℕ, ‖D (m + 2)‖ ≤ 100 * ((3 / 4 : ℝ) ^ m) * E_err := by
    intro m
    induction m with
    | zero =>
        have hrec := ring_strang_D_succ W α β γ hW_decomp 1
        change ‖W ^ 3 - α ^ 3 - β ^ 3‖ ≤ _
        rw [hrec]
        change ‖W * D 1 + (β + γ) * (α ^ 2) + (α + γ) * (β ^ 2)‖ ≤ 100 * 1 * E_err
        have h1 : ‖W * D 1‖ ≤ 39 * E_err := by
          have hm := le_trans (norm_mul_le W (D 1))
            (mul_le_mul hW_norm_sum hD1_norm (norm_nonneg _) (by positivity))
          dsimp [E_err]; linarith
        have ha2 : ‖α ^ 2‖ ≤ 4 * u ^ 2 := by
          calc
            ‖α ^ 2‖ ≤ ‖α‖ ^ 2 := norm_pow_le' α (by norm_num)
            _ ≤ (2 * u) ^ 2 := pow_le_pow_left₀ (norm_nonneg α) hα_norm 2
            _ = 4 * u ^ 2 := by ring
        have hb2 : ‖β ^ 2‖ ≤ 4 * v ^ 2 := by
          calc
            ‖β ^ 2‖ ≤ ‖β‖ ^ 2 := norm_pow_le' β (by norm_num)
            _ ≤ (2 * v) ^ 2 := pow_le_pow_left₀ (norm_nonneg β) hβ_norm 2
            _ = 4 * v ^ 2 := by ring
        have h2 : ‖(β + γ) * (α ^ 2)‖ ≤ 10 * E_err := by
          have hm := le_trans (norm_mul_le (β + γ) (α ^ 2))
            (mul_le_mul hbg_bound ha2 (norm_nonneg _) (by positivity))
          linarith [mul_le_mul_of_nonneg_left h_u2v_le (by norm_num : (0 : ℝ) ≤ 10),
            show (5 / 2) * v * (4 * u ^ 2) = 10 * (u ^ 2 * v) by ring]
        have h3 : ‖(α + γ) * (β ^ 2)‖ ≤ 10 * E_err := by
          have hm := le_trans (norm_mul_le (α + γ) (β ^ 2))
            (mul_le_mul hag_bound hb2 (norm_nonneg _) (by positivity))
          linarith [mul_le_mul_of_nonneg_left h_uv2_le (by norm_num : (0 : ℝ) ≤ 10),
            show (5 / 2) * u * (4 * v ^ 2) = 10 * (u * v ^ 2) by ring]
        linarith [norm_add_le (W * D 1 + (β + γ) * (α ^ 2)) ((α + γ) * (β ^ 2)),
          norm_add_le (W * D 1) ((β + γ) * (α ^ 2))]
    | succ m ih =>
        have hrec := ring_strang_D_succ W α β γ hW_decomp (m + 2)
        change ‖W ^ (m + 4) - α ^ (m + 4) - β ^ (m + 4)‖ ≤ _
        rw [hrec]
        change ‖W * D (m + 2) + (β + γ) * (α ^ (m + 3)) + (α + γ) * (β ^ (m + 3))‖ ≤ _
        have h1 : ‖W * D (m + 2)‖ ≤ 50 * ((3 / 4 : ℝ) ^ m) * E_err := by
          have hm := le_trans (norm_mul_le W (D (m + 2)))
            (mul_le_mul hW_le_half ih (norm_nonneg _) (by norm_num))
          linarith
        have h_base : (1 / 5 : ℝ) ^ m ≤ (3 / 4 : ℝ) ^ m :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) m
        have ha_pow : ‖α ^ (m + 3)‖ ≤ (4 / 5) * ((3 / 4 : ℝ) ^ m) * u ^ 2 := by
          have h_idx : m + 3 = 2 + (m + 1) := by omega
          calc
            ‖α ^ (m + 3)‖ = ‖α ^ 2 * α ^ (m + 1)‖ := by rw [h_idx, pow_add]
            _ ≤ ‖α ^ 2‖ * ‖α ^ (m + 1)‖ := norm_mul_le _ _
            _ ≤ (‖α‖ ^ 2) * (‖α‖ ^ (m + 1)) :=
              mul_le_mul (norm_pow_le' α (by omega)) (norm_pow_le' α (by omega))
                (norm_nonneg _) (sq_nonneg _)
            _ ≤ ((2 * u) ^ 2) * ((1 / 5 : ℝ) ^ (m + 1)) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg α) hα_norm 2)
                (pow_le_pow_left₀ (norm_nonneg α) hα_le_fifth (m + 1))
                (pow_nonneg (norm_nonneg α) _) (sq_nonneg _)
            _ = (4 / 5) * ((1 / 5 : ℝ) ^ m) * u ^ 2 := by rw [pow_succ]; ring
            _ ≤ (4 / 5) * ((3 / 4 : ℝ) ^ m) * u ^ 2 := by
              have hm := mul_le_mul_of_nonneg_right h_base (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) (sq_nonneg u))
              linarith [show (1 / 5 : ℝ) ^ m * (4 / 5 * u ^ 2) = 4 / 5 * (1 / 5) ^ m * u ^ 2 by ring,
                show (3 / 4 : ℝ) ^ m * (4 / 5 * u ^ 2) = 4 / 5 * (3 / 4) ^ m * u ^ 2 by ring]
        have hb_pow : ‖β ^ (m + 3)‖ ≤ (4 / 5) * ((3 / 4 : ℝ) ^ m) * v ^ 2 := by
          have h_idx : m + 3 = 2 + (m + 1) := by omega
          calc
            ‖β ^ (m + 3)‖ = ‖β ^ 2 * β ^ (m + 1)‖ := by rw [h_idx, pow_add]
            _ ≤ ‖β ^ 2‖ * ‖β ^ (m + 1)‖ := norm_mul_le _ _
            _ ≤ (‖β‖ ^ 2) * (‖β‖ ^ (m + 1)) :=
              mul_le_mul (norm_pow_le' β (by omega)) (norm_pow_le' β (by omega))
                (norm_nonneg _) (sq_nonneg _)
            _ ≤ ((2 * v) ^ 2) * ((1 / 5 : ℝ) ^ (m + 1)) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg β) hβ_norm 2)
                (pow_le_pow_left₀ (norm_nonneg β) hβ_le_fifth (m + 1))
                (pow_nonneg (norm_nonneg β) _) (sq_nonneg _)
            _ = (4 / 5) * ((1 / 5 : ℝ) ^ m) * v ^ 2 := by rw [pow_succ]; ring
            _ ≤ (4 / 5) * ((3 / 4 : ℝ) ^ m) * v ^ 2 := by
              have hm := mul_le_mul_of_nonneg_right h_base (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) (sq_nonneg v))
              linarith [show (1 / 5 : ℝ) ^ m * (4 / 5 * v ^ 2) = 4 / 5 * (1 / 5) ^ m * v ^ 2 by ring,
                show (3 / 4 : ℝ) ^ m * (4 / 5 * v ^ 2) = 4 / 5 * (3 / 4) ^ m * v ^ 2 by ring]
        have h_pow_pos : 0 ≤ (3 / 4 : ℝ) ^ m := by positivity
        have h2 : ‖(β + γ) * (α ^ (m + 3))‖ ≤ 2 * ((3 / 4 : ℝ) ^ m) * E_err := by
          have hm := le_trans (norm_mul_le (β + γ) (α ^ (m + 3)))
            (mul_le_mul hbg_bound ha_pow (norm_nonneg _) (by positivity))
          have h_mul := mul_le_mul_of_nonneg_left h_u2v_le (show 0 ≤ 2 * (3 / 4 : ℝ) ^ m by positivity)
          linarith [show (5 / 2) * v * (4 / 5 * (3 / 4) ^ m * u ^ 2) = 2 * (3 / 4) ^ m * (u ^ 2 * v) by ring]
        have h3 : ‖(α + γ) * (β ^ (m + 3))‖ ≤ 2 * ((3 / 4 : ℝ) ^ m) * E_err := by
          have hm := le_trans (norm_mul_le (α + γ) (β ^ (m + 3)))
            (mul_le_mul hag_bound hb_pow (norm_nonneg _) (by positivity))
          have h_mul := mul_le_mul_of_nonneg_left h_uv2_le (show 0 ≤ 2 * (3 / 4 : ℝ) ^ m by positivity)
          linarith [show (5 / 2) * u * (4 / 5 * (3 / 4) ^ m * v ^ 2) = 2 * (3 / 4) ^ m * (u * v ^ 2) by ring]
        have h_step : 54 * ((3 / 4 : ℝ) ^ m) * E_err ≤ 100 * ((3 / 4 : ℝ) ^ (m + 1)) * E_err := by
          rw [pow_succ]
          have : 0 ≤ ((3 / 4 : ℝ) ^ m) * E_err := mul_nonneg h_pow_pos hE_nn
          linarith
        linarith [norm_add_le (W * D (m + 2) + (β + γ) * (α ^ (m + 3))) ((α + γ) * (β ^ (m + 3))),
          norm_add_le (W * D (m + 2)) ((β + γ) * (α ^ (m + 3)))]
  intro m
  have h_sum_D : ∀ k : ℕ,
      matLogSum k W - matLogSum k α - matLogSum k β =
        ∑ j ∈ Finset.range k, (((-1 : ℝ) ^ j / ((j : ℝ) + 1) : ℝ) : ℂ) • D j := by
    intro k
    unfold matLogSum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [D]
    rw [smul_sub, smul_sub]
  rw [h_sum_D (m + 2)]
  have h_split_range : ∀ k : ℕ,
      (∑ j ∈ Finset.range (k + 2), (((-1 : ℝ) ^ j / ((j : ℝ) + 1) : ℝ) : ℂ) • D j) =
        (D 0 - ((1 / 2 : ℝ) : ℂ) • D 1) +
        ∑ j ∈ Finset.range k,
          (((-1 : ℝ) ^ (j + 2) / (((j + 2 : ℕ) : ℝ) + 1) : ℝ) : ℂ) • D (j + 2) := by
    intro k
    induction k with
    | zero =>
        rw [Finset.range_zero, Finset.sum_empty, add_zero, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have h0 : (((-1 : ℝ) ^ 0 / (((0 : ℕ) : ℝ) + 1) : ℝ) : ℂ) • D 0 = D 0 := by norm_num
        have h1 : (((-1 : ℝ) ^ 1 / (((1 : ℕ) : ℝ) + 1) : ℝ) : ℂ) • D 1 =
            -(((1 / 2 : ℝ) : ℂ) • D 1) := by
          rw [← neg_smul]
          exact congrArg (· • D 1) (by norm_num)
        rw [h0, h1, ← sub_eq_add_neg]
    | succ k ih =>
        rw [Finset.sum_range_succ _ (k + 2), ih, Finset.sum_range_succ _ k, add_assoc]
  rw [h_split_range m]
  have h_tail : ‖∑ j ∈ Finset.range m,
      (((-1 : ℝ) ^ (j + 2) / (((j + 2 : ℕ) : ℝ) + 1) : ℝ) : ℂ) • D (j + 2)‖ ≤
      400 * E_err := by
    have h_geom : (∑ j ∈ Finset.range m, (3 / 4 : ℝ) ^ j) ≤ 4 := by
      have h_id : ∀ k : ℕ, (1 / 4 : ℝ) * (∑ j ∈ Finset.range k, (3 / 4 : ℝ) ^ j) =
          1 - (3 / 4 : ℝ) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
            rw [Finset.sum_range_succ, mul_add, ihk, pow_succ]
            ring
      have hk := h_id m
      have h_nn : 0 ≤ (3 / 4 : ℝ) ^ m := by positivity
      linarith
    calc
      ‖∑ j ∈ Finset.range m,
          (((-1 : ℝ) ^ (j + 2) / (((j + 2 : ℕ) : ℝ) + 1) : ℝ) : ℂ) • D (j + 2)‖
          ≤ ∑ j ∈ Finset.range m,
              ‖(((-1 : ℝ) ^ (j + 2) / (((j + 2 : ℕ) : ℝ) + 1) : ℝ) : ℂ) • D (j + 2)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range m, 100 * ((3 / 4 : ℝ) ^ j) * E_err := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_real_smul, abs_div, abs_pow, abs_neg, abs_one, one_pow]
            have hden : (1 : ℝ) ≤ |(↑(j + 2) : ℝ) + 1| := by
              rw [abs_of_pos (by positivity)]
              linarith [Nat.cast_nonneg (α := ℝ) j]
            have hcoef : (1 : ℝ) / |(↑(j + 2) : ℝ) + 1| ≤ 1 :=
              div_le_one_of_le₀ hden (abs_nonneg _)
            calc
              (1 / |(↑(j + 2) : ℝ) + 1|) * ‖D (j + 2)‖ ≤ 1 * ‖D (j + 2)‖ :=
                mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
              _ = ‖D (j + 2)‖ := one_mul _
              _ ≤ 100 * ((3 / 4 : ℝ) ^ j) * E_err := hDm_norm j
      _ = 100 * E_err * (∑ j ∈ Finset.range m, (3 / 4 : ℝ) ^ j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 100 * E_err * 4 := mul_le_mul_of_nonneg_left h_geom (by positivity)
      _ = 400 * E_err := by ring
  have hE_eq : 430 * E_err = 430 * u * v * (u + v) := by dsimp [E_err]; ring
  linarith [norm_add_le (D 0 - ((1 / 2 : ℝ) : ℂ) • D 1)
    (∑ j ∈ Finset.range m,
      (((-1 : ℝ) ^ (j + 2) / (((j + 2 : ℕ) : ℝ) + 1) : ℝ) : ℂ) • D (j + 2))]

/-- **Dimension-Free Bilinear-Cubic Strang-Splitting Operator-Norm Bound**:
For any dimension `d` and Hermitian matrices `U, V ∈ Matrix (Fin d) (Fin d) ℂ` satisfying
`‖U‖ ≤ 1 / 10` and `‖V‖ ≤ 1 / 10`,
`‖log(exp(U / 2) exp(V) exp(U / 2)) - (U + V)‖ ≤ 430 ‖U‖ ‖V‖ (‖U‖ + ‖V‖)`. -/
theorem norm_strang_matLog_sub_le {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℂ}
    (hU : U.IsHermitian) (hV : V.IsHermitian)
    (hU_norm : ‖U‖ ≤ 1 / 10) (hV_norm : ‖V‖ ≤ 1 / 10) :
    ‖matLog (matExp (((1 / 2 : ℝ) : ℂ) • U) * matExp V * matExp (((1 / 2 : ℝ) : ℂ) • U)) -
        (U + V)‖ ≤
      430 * ‖U‖ * ‖V‖ * (‖U‖ + ‖V‖) := by
  let Eu2 := matExp (((1 / 2 : ℝ) : ℂ) • U)
  let Eu := matExp U
  let Ev := matExp V
  let η := Eu2 - 1
  let α := Eu - 1
  let β := Ev - 1
  let W := Eu2 * Ev * Eu2 - 1
  let γ := η * β + β * η + η * β * η
  have hU_nn : 0 ≤ ‖U‖ := norm_nonneg U
  have hV_nn : 0 ≤ ‖V‖ := norm_nonneg V
  have hEu2_eq_rpow : Eu2 = matRpow Eu (1 / 2) := (matRpow_matExp hU (1 / 2)).symm
  have hEu2_sq : Eu2 * Eu2 = Eu := by
    rw [hEu2_eq_rpow, ← matRpow_add (matExp_posDef hU), (by ring : (1 / 2 : ℝ) + 1 / 2 = 1),
      matRpow_one (matExp_posDef hU).posSemidef]
  have hα_rel : α = η + η + η * η := by
    have h1 : (1 + η) * (1 + η) = 1 + α := by
      have he1 : 1 + η = Eu2 := by dsimp [η]; abel
      have he2 : 1 + α = Eu := by dsimp [α]; abel
      rw [he1, he2, hEu2_sq]
    have h2 : (1 + η) * (1 + η) - 1 = η + η + η * η := by noncomm_ring
    have h3 : (1 + α) - 1 = α := by abel
    rw [← h3, ← h1, h2]
  have hW_def : W = (1 + η) * (1 + β) * (1 + η) - 1 := by
    have he1 : 1 + η = Eu2 := by dsimp [η]; abel
    have he2 : 1 + β = Ev := by dsimp [β]; abel
    dsimp [W]
    rw [he1, he2]
  obtain ⟨hW_decomp0, hD2_decomp0, h_cancel0⟩ := ring_strang_W_decomp η α β hα_rel
  have hW_decomp : W = α + β + γ := hW_def.trans hW_decomp0
  have hD2_decomp : W * W - α * α - β * β =
      (α * β + β * α) + ((α + β) * γ + γ * (α + β) + γ * γ) := by
    simpa [← hW_def] using hD2_decomp0
  have hη_norm : ‖η‖ ≤ ‖U‖ := by
    have h_cfc : η = hU.cfc (fun x => Real.exp (x / 2) - 1) := by
      have hU2_cfc : ((1 / 2 : ℝ) : ℂ) • U = cfc (fun x : ℝ => (1 / 2) * x) U := by
        rw [hU.cfc_eq, ← hermitian_cfc_smul, hermitian_cfc_id]
      have hU2_herm : (((1 / 2 : ℝ) : ℂ) • U).IsHermitian :=
        isHermitian_smul_real hU (1 / 2)
      have hE_cfc : Eu2 = hU.cfc (fun x => Real.exp (x / 2)) := by
        calc
          Eu2 = cfc Real.exp (((1 / 2 : ℝ) : ℂ) • U) := by
            dsimp only [Eu2]
            rw [matExp_eq_hermitian_cfc hU2_herm, ← hU2_herm.cfc_eq]
          _ = cfc Real.exp (cfc (fun x : ℝ => (1 / 2) * x) U) := by rw [hU2_cfc]
          _ = hU.cfc (Real.exp ∘ (fun x : ℝ => (1 / 2) * x)) := by
            rw [hermitian_cfc_comp hU, hU.cfc_eq]
          _ = hU.cfc (fun x => Real.exp (x / 2)) :=
            hermitian_cfc_congr hU fun i => by simp [div_eq_inv_mul]
      dsimp [η]
      rw [hE_cfc, ← hermitian_cfc_one hU, sub_eq_add_neg]
      have hneg : -hU.cfc (fun _ => 1) = ((-1 : ℝ) : ℂ) • hU.cfc (fun _ => 1) := by simp
      rw [hneg, hermitian_cfc_smul, hermitian_cfc_add]
      refine hermitian_cfc_congr hU fun i => by ring
    rw [h_cfc]
    refine norm_hermitian_cfc_le hU _ hU_nn fun i => ?_
    have hi := abs_eigenvalues_le_norm hU i
    exact le_trans (abs_exp_half_sub_one_le (le_trans hi (by linarith))) hi
  have hα_norm : ‖α‖ ≤ 2 * ‖U‖ := by
    have h_cfc : α = hU.cfc (fun x => Real.exp x - 1) := by
      dsimp [α, Eu]
      rw [matExp_eq_hermitian_cfc hU, ← hermitian_cfc_one hU, sub_eq_add_neg]
      have hneg : -hU.cfc (fun _ => 1) = ((-1 : ℝ) : ℂ) • hU.cfc (fun _ => 1) := by simp
      rw [hneg, hermitian_cfc_smul, hermitian_cfc_add]
      refine hermitian_cfc_congr hU fun i => by ring
    rw [h_cfc]
    refine norm_hermitian_cfc_le hU _ (by positivity) fun i => ?_
    have hi := abs_eigenvalues_le_norm hU i
    exact le_trans (abs_exp_sub_one_le_two_mul (le_trans hi (by linarith))) (by linarith)
  have hβ_norm : ‖β‖ ≤ 2 * ‖V‖ := by
    have h_cfc : β = hV.cfc (fun x => Real.exp x - 1) := by
      dsimp [β, Ev]
      rw [matExp_eq_hermitian_cfc hV, ← hermitian_cfc_one hV, sub_eq_add_neg]
      have hneg : -hV.cfc (fun _ => 1) = ((-1 : ℝ) : ℂ) • hV.cfc (fun _ => 1) := by simp
      rw [hneg, hermitian_cfc_smul, hermitian_cfc_add]
      refine hermitian_cfc_congr hV fun i => by ring
    rw [h_cfc]
    refine norm_hermitian_cfc_le hV _ (by positivity) fun i => ?_
    have hi := abs_eigenvalues_le_norm hV i
    exact le_trans (abs_exp_sub_one_le_two_mul (le_trans hi (by linarith))) (by linarith)
  obtain ⟨hW_le_half, h_fin_sum_bound⟩ :=
    strang_matLogSum_diff_bound η α β W γ ‖U‖ ‖V‖ hU_nn hV_nn hU_norm hV_norm
      hη_norm hα_norm hβ_norm rfl hW_decomp hD2_decomp h_cancel0
  have h1_herm : (1 : Matrix (Fin d) (Fin d) ℂ).IsHermitian := Matrix.isHermitian_one
  have hα_herm : α.IsHermitian := (matExp_isHermitian hU).sub h1_herm
  have hβ_herm : β.IsHermitian := (matExp_isHermitian hV).sub h1_herm
  have hEu2_pos : Eu2.PosDef := matExp_posDef (isHermitian_smul_real hU (1 / 2))
  have hW_herm : W.IsHermitian :=
    (posDef_sandwich hEu2_pos.isHermitian hEu2_pos.isUnit (matExp_posDef hV)).isHermitian.sub h1_herm
  have h1W_eq : 1 + W = Eu2 * Ev * Eu2 := by dsimp [W]; abel
  have h1α_eq : 1 + α = Eu := by dsimp [α]; abel
  have h1β_eq : 1 + β = Ev := by dsimp [β]; abel
  have hlog1α : matLog (1 + α) = U := by rw [h1α_eq]; exact matLog_matExp hU
  have hlog1β : matLog (1 + β) = V := by rw [h1β_eq]; exact matLog_matExp hV
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / ε)
  have hm_pos : 0 < (m : ℝ) := lt_trans (div_pos (by norm_num) hε) hm
  have hm_lt_pow : (m : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
    have hnat : m < 2 ^ (m + 2) := lt_trans (Nat.lt_succ_self m)
      (lt_trans (Nat.lt_succ_self (m + 1)) Nat.lt_two_pow_self)
    exact_mod_cast hnat.le
  have h_trunc_lt : 3 * (1 / 2 : ℝ) ^ (m + 2) < ε := by
    have hp : (1 / 2 : ℝ) ^ (m + 2) = 1 / ((2 : ℝ) ^ (m + 2)) := one_div_pow 2 (m + 2)
    rw [hp]
    have h1 : 3 * (1 / ((2 : ℝ) ^ (m + 2))) ≤ 3 / (m : ℝ) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) hm_pos hm_lt_pow
    exact lt_of_le_of_lt h1 ((div_lt_iff₀ hm_pos).mpr
      ((div_lt_iff₀ hε).mp hm |>.trans_eq (mul_comm _ _)))
  have h_decomp_N :
      matLog (Eu2 * Ev * Eu2) - (U + V) =
        (matLog (1 + W) - matLogSum (m + 2) W) -
        (matLog (1 + α) - matLogSum (m + 2) α) -
        (matLog (1 + β) - matLogSum (m + 2) β) +
        (matLogSum (m + 2) W - matLogSum (m + 2) α - matLogSum (m + 2) β) := by
    rw [← h1W_eq, ← hlog1α, ← hlog1β]
    exact addCommGroup_four_way_split _ _ _ _ _ _
  rw [h_decomp_N]
  have htW := norm_matLog_one_add_sub_matLogSum_le hW_herm hW_le_half (m + 2)
  have htα := norm_matLog_one_add_sub_matLogSum_le hα_herm (by linarith : ‖α‖ ≤ 1 / 2) (m + 2)
  have htβ := norm_matLog_one_add_sub_matLogSum_le hβ_herm (by linarith : ‖β‖ ≤ 1 / 2) (m + 2)
  have hfin := h_fin_sum_bound m
  have h_tri1 := norm_add_le
    ((matLog (1 + W) - matLogSum (m + 2) W) -
      (matLog (1 + α) - matLogSum (m + 2) α) -
      (matLog (1 + β) - matLogSum (m + 2) β))
    (matLogSum (m + 2) W - matLogSum (m + 2) α - matLogSum (m + 2) β)
  have h_tri2 := norm_sub_le
    ((matLog (1 + W) - matLogSum (m + 2) W) - (matLog (1 + α) - matLogSum (m + 2) α))
    (matLog (1 + β) - matLogSum (m + 2) β)
  have h_tri3 := norm_sub_le
    (matLog (1 + W) - matLogSum (m + 2) W)
    (matLog (1 + α) - matLogSum (m + 2) α)
  linarith

/-! ### Dimension-Free Sandwiched and Geometric-Mean Operator-Norm Bounds -/

private lemma loewner_matExp_smul_bounds {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {B : ℝ} (hB : ‖H‖ ≤ B) (c : ℝ) :
    (Real.exp (-|c| * B) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ matExp ((c : ℂ) • H) ∧
      matExp ((c : ℂ) • H) ≤ (Real.exp (|c| * B) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg H) hB
  have hcH_cfc : (c : ℂ) • H = cfc (fun x : ℝ => c * x) H := by
    rw [hH.cfc_eq, ← hermitian_cfc_smul, hermitian_cfc_id]
  have hcH_herm : ((c : ℂ) • H).IsHermitian := isHermitian_smul_real hH c
  have hE_cfc : matExp ((c : ℂ) • H) = hH.cfc (fun x => Real.exp (c * x)) := by
    calc
      matExp ((c : ℂ) • H) = cfc Real.exp ((c : ℂ) • H) := by
        rw [matExp_eq_hermitian_cfc hcH_herm, ← hcH_herm.cfc_eq]
      _ = cfc Real.exp (cfc (fun x : ℝ => c * x) H) := by rw [hcH_cfc]
      _ = hH.cfc (Real.exp ∘ (fun x : ℝ => c * x)) := by rw [hermitian_cfc_comp hH, hH.cfc_eq]
      _ = hH.cfc (fun x => Real.exp (c * x)) := rfl
  constructor
  · rw [Matrix.le_iff]
    have h_eq : matExp ((c : ℂ) • H) -
        (Real.exp (-|c| * B) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        hH.cfc (fun x => Real.exp (c * x) - Real.exp (-|c| * B)) := by
      rw [hE_cfc, ← hermitian_cfc_one hH, sub_eq_add_neg]
      have hneg : -((Real.exp (-|c| * B) : ℂ) • hH.cfc (fun _ => 1)) =
          ((-Real.exp (-|c| * B) : ℝ) : ℂ) • hH.cfc (fun _ => 1) := by simp
      rw [hneg, hermitian_cfc_smul, hermitian_cfc_add]
      refine hermitian_cfc_congr hH fun i => by ring
    rw [h_eq]
    refine hermitian_cfc_posSemidef hH fun i => ?_
    have hi : |c * hH.eigenvalues i| ≤ |c| * B := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (le_trans (abs_eigenvalues_le_norm hH i) hB) (abs_nonneg c)
    linarith [Real.exp_le_exp.mpr (by linarith [(abs_le.mp hi).1] : -|c| * B ≤ c * hH.eigenvalues i)]
  · rw [Matrix.le_iff]
    have h_eq : (Real.exp (|c| * B) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        matExp ((c : ℂ) • H) =
        hH.cfc (fun x => Real.exp (|c| * B) - Real.exp (c * x)) := by
      rw [hE_cfc, ← hermitian_cfc_one hH, sub_eq_add_neg]
      have hneg : -hH.cfc (fun x => Real.exp (c * x)) =
          ((-1 : ℝ) : ℂ) • hH.cfc (fun x => Real.exp (c * x)) := by simp
      rw [hneg, hermitian_cfc_smul, hermitian_cfc_smul, hermitian_cfc_add]
      refine hermitian_cfc_congr hH fun i => by ring
    rw [h_eq]
    refine hermitian_cfc_posSemidef hH fun i => ?_
    have hi : |c * hH.eigenvalues i| ≤ |c| * B := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (le_trans (abs_eigenvalues_le_norm hH i) hB) (abs_nonneg c)
    linarith [Real.exp_le_exp.mpr ((abs_le.mp hi).2)]

private lemma loewner_smul_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    {c : ℝ} (hc : 0 ≤ c) (hAB : A ≤ B) :
    (c : ℂ) • A ≤ (c : ℂ) • B := by
  rw [Matrix.le_iff, ← smul_sub]
  have hc_c : (0 : ℂ) ≤ (c : ℂ) := RCLike.nonneg_iff.mpr ⟨by simpa using hc, by simp⟩
  exact (Matrix.le_iff.mp hAB).smul hc_c

private lemma loewner_scalar_mono {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosSemidef) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    (c₁ : ℂ) • X ≤ (c₂ : ℂ) • X := by
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  have h_nn : (0 : ℂ) ≤ ((c₂ - c₁ : ℝ) : ℂ) :=
    RCLike.nonneg_iff.mpr ⟨by simpa using sub_nonneg.mpr hc, by simp⟩
  exact hX.smul h_nn

private lemma posDef_smul_pos {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef)
    {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • X).PosDef :=
  hX.smul (Complex.pos_iff.mpr ⟨by simpa using hc, by simp⟩)

private lemma matLog_smul_posDef {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef)
    {c : ℝ} (hc : 0 < c) :
    matLog ((c : ℂ) • X) = (Real.log c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + matLog X := by
  have hcX_cfc : (c : ℂ) • X = cfc (fun x : ℝ => c * x) X := by
    rw [hX.isHermitian.cfc_eq, ← hermitian_cfc_smul, hermitian_cfc_id]
  have hcX_herm : ((c : ℂ) • X).IsHermitian := (posDef_smul_pos hX hc).isHermitian
  calc
    matLog ((c : ℂ) • X) = cfc Real.log ((c : ℂ) • X) := by
      rw [matLog_eq_hermitian_cfc hcX_herm, ← hcX_herm.cfc_eq]
    _ = cfc Real.log (cfc (fun x : ℝ => c * x) X) := by rw [hcX_cfc]
    _ = hX.isHermitian.cfc (Real.log ∘ (fun x : ℝ => c * x)) := by
      rw [hermitian_cfc_comp hX.isHermitian, hX.isHermitian.cfc_eq]
    _ = hX.isHermitian.cfc (fun x => Real.log c * 1 + Real.log x) := by
      refine hermitian_cfc_congr hX.isHermitian fun i => ?_
      simp only [Function.comp_apply, mul_one]
      exact Real.log_mul hc.ne' (hX.eigenvalues_pos i).ne'
    _ = (Real.log c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + matLog X := by
      rw [← hermitian_cfc_add, ← hermitian_cfc_smul, hermitian_cfc_one,
        ← matLog_eq_hermitian_cfc hX.isHermitian]

private lemma matRpow_smul_one {d : ℕ} {c : ℝ} (hc : 0 < c) (p : ℝ) :
    matRpow ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) p =
      ((c ^ p : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ).IsHermitian := Matrix.isHermitian_one
  have hc1_pos : ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
    posDef_smul_pos Matrix.PosDef.one hc
  have hc1_cfc : (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = cfc (fun _ : ℝ => c * 1) 1 := by
    rw [h1.cfc_eq, ← hermitian_cfc_smul, hermitian_cfc_one]
  calc
    matRpow ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) p
        = cfc (fun x => x ^ p) ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
            rw [matRpow_eq_hermitian_cfc hc1_pos.posSemidef, ← hc1_pos.isHermitian.cfc_eq]
    _ = h1.cfc ((fun x => x ^ p) ∘ (fun _ : ℝ => c * 1)) := by
          rw [hc1_cfc, hermitian_cfc_comp h1, h1.cfc_eq]
    _ = h1.cfc (fun _ => c ^ p * 1) :=
          hermitian_cfc_congr h1 fun _ => by simp
    _ = ((c ^ p : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          rw [← hermitian_cfc_smul, hermitian_cfc_one]

/-- Explicit dimension-free constant `C'_{R, s}` for the upper sandwiched exponential error bound. -/
def sandwichedErrorConst (R s : ℝ) : ℝ :=
  (108 * R ^ 3 + 25 * R * (R + 1) ^ 2 + 1) / (min s (1 - s)) ^ 2

lemma sandwichedErrorConst_pos {R s : ℝ} (hR : 0 < R) (hs0 : 0 < s) (hs1 : s < 1) :
    0 < sandwichedErrorConst R s := by
  unfold sandwichedErrorConst
  have hms : 0 < min s (1 - s) := lt_min hs0 (sub_pos.mpr hs1)
  positivity

/-- **Dimension-Free Upper Sandwiched Operator-Norm Error Bound**:
For all dimensions `d`, `R > 0`, `0 < s < 1` (`q = 1 - s`), `a, b ∈ (0, 1]`,
`z = max(s / a, q / b)`, and all Hermitian `H, K ∈ Matrix (Fin d) (Fin d) ℂ` with
`‖H‖ ≤ R / 2` and `‖K‖ ≤ R / 2`,
`‖z log(e^(q K / (2 z)) e^(s H / z) e^(q K / (2 z))) - (s H + q K)‖ ≤ sandwichedErrorConst R s * min(a^2, b^2)`. -/
theorem sandwiched_log_error_bound {d : ℕ}
    {R s a b : ℝ} (hR : 0 < R) (hs0 : 0 < s) (hs1 : s < 1)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1)
    {H K : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hH_norm : ‖H‖ ≤ R / 2) (hK_norm : ‖K‖ ≤ R / 2) :
    let q := 1 - s
    let z := max (s / a) (q / b)
    ‖(z : ℂ) • matLog
        (matExp (((q / (2 * z) : ℝ) : ℂ) • K) *
          matExp (((s / z : ℝ) : ℂ) • H) *
          matExp (((q / (2 * z) : ℝ) : ℂ) • K)) -
        ((s : ℂ) • H + (q : ℂ) • K)‖ ≤
      sandwichedErrorConst R s * min (a ^ 2) (b ^ 2) := by
  intro q z
  have ha0 : 0 < a := ha.1
  have ha1 : a ≤ 1 := ha.2
  have hb0 : 0 < b := hb.1
  have hb1 : b ≤ 1 := hb.2
  have hq : 0 < q := sub_pos.mpr hs1
  have hz : 0 < z := lt_max_of_lt_left (div_pos hs0 ha0)
  let u := 1 / z
  have hu : 0 < u := one_div_pos.mpr hz
  have hms : 0 < min s q := lt_min hs0 hq
  have hu_le_min : u ^ 2 ≤ min (a ^ 2) (b ^ 2) / (min s q) ^ 2 := by
    have hua : u ≤ a / s := by
      dsimp [u]
      rw [div_le_div_iff₀ hz hs0, one_mul, mul_comm]
      exact (div_le_iff₀ ha0).mp (le_max_left (s / a) (q / b))
    have hub : u ≤ b / q := by
      dsimp [u]
      rw [div_le_div_iff₀ hz hq, one_mul, mul_comm]
      exact (div_le_iff₀ hb0).mp (le_max_right (s / a) (q / b))
    have h1 : u ≤ a / min s q :=
      le_trans hua (div_le_div_of_nonneg_left ha0.le hms (min_le_left s q))
    have h2 : u ≤ b / min s q :=
      le_trans hub (div_le_div_of_nonneg_left hb0.le hms (min_le_right s q))
    have hu_min : u ≤ min a b / min s q := by
      rcases min_cases a b with ⟨hab_eq, _⟩ | ⟨hab_eq, _⟩ <;> rw [hab_eq]
      · exact h1
      · exact h2
    have h_sq := pow_le_pow_left₀ hu.le hu_min 2
    have h_min_sq : (min a b) ^ 2 = min (a ^ 2) (b ^ 2) := by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, min_eq_left (pow_le_pow_left₀ ha0.le hab 2)]
      · rw [min_eq_right hba, min_eq_right (pow_le_pow_left₀ hb0.le hba 2)]
    have h_rhs : (min a b / min s q) ^ 2 = min (a ^ 2) (b ^ 2) / (min s q) ^ 2 := by
      rw [div_pow, h_min_sq]
    rwa [h_rhs] at h_sq
  let Ek := matExp (((q / (2 * z) : ℝ) : ℂ) • K)
  let Eh := matExp (((s / z : ℝ) : ℂ) • H)
  let u₀ : ℝ := 1 / (5 * (R + 1))
  have hu₀ : 0 < u₀ := by positivity
  by_cases hu_small : u ≤ u₀
  · -- Small-step Strang-splitting regime `u ≤ 1 / (5 (R + 1))`
    let U := ((u * q : ℝ) : ℂ) • K
    let V := ((u * s : ℝ) : ℂ) • H
    have hU_herm : U.IsHermitian := isHermitian_smul_real hK _
    have hV_herm : V.IsHermitian := isHermitian_smul_real hH _
    have hq1 : q ≤ 1 := by dsimp [q]; linarith only [hs0]
    have huq_le : u * q ≤ u₀ :=
      le_trans (mul_le_of_le_one_right hu.le hq1) hu_small
    have hus_le : u * s ≤ u₀ :=
      le_trans (mul_le_of_le_one_right hu.le hs1.le) hu_small
    have hU_norm : ‖U‖ ≤ u * q * (R / 2) := by
      rw [norm_real_smul, abs_of_pos (mul_pos hu hq)]
      exact mul_le_mul_of_nonneg_left hK_norm (by positivity)
    have hV_norm : ‖V‖ ≤ u * s * (R / 2) := by
      rw [norm_real_smul, abs_of_pos (mul_pos hu hs0)]
      exact mul_le_mul_of_nonneg_left hH_norm (by positivity)
    have hU_tenth : ‖U‖ ≤ 1 / 10 := by
      calc
        ‖U‖ ≤ u₀ * (R / 2) := le_trans hU_norm (mul_le_mul_of_nonneg_right huq_le (by positivity))
        _ = R / (10 * (R + 1)) := by
          dsimp [u₀]; field_simp [(by positivity : R + 1 ≠ 0)]; ring
        _ ≤ 1 / 10 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith only [hR]
    have hV_tenth : ‖V‖ ≤ 1 / 10 := by
      calc
        ‖V‖ ≤ u₀ * (R / 2) := le_trans hV_norm (mul_le_mul_of_nonneg_right hus_le (by positivity))
        _ = R / (10 * (R + 1)) := by
          dsimp [u₀]; field_simp [(by positivity : R + 1 ≠ 0)]; ring
        _ ≤ 1 / 10 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith only [hR]
    have h_strang := norm_strang_matLog_sub_le hU_herm hV_herm hU_tenth hV_tenth
    have hU_half : ((1 / 2 : ℝ) : ℂ) • U = ((q / (2 * z) : ℝ) : ℂ) • K := by
      dsimp [U, u]
      rw [smul_smul]
      exact congrArg (· • K) (by field_simp [hz.ne'])
    have hV_eq : V = ((s / z : ℝ) : ℂ) • H := by
      dsimp [V, u]
      exact congrArg (· • H) (by field_simp [hz.ne'])
    have h_lhs_eq :
        matExp (((1 / 2 : ℝ) : ℂ) • U) * matExp V * matExp (((1 / 2 : ℝ) : ℂ) • U) =
          Ek * Eh * Ek := by
      dsimp only [Ek, Eh]
      rw [hU_half, hV_eq]
    rw [h_lhs_eq] at h_strang
    have h_scale :
        (z : ℂ) • matLog (Ek * Eh * Ek) - ((s : ℂ) • H + (q : ℂ) • K) =
          (z : ℂ) • (matLog (Ek * Eh * Ek) - (U + V)) := by
      rw [smul_sub]
      refine congrArg ((z : ℂ) • matLog (Ek * Eh * Ek) - ·) ?_
      have hzq : (z : ℂ) • U = (q : ℂ) • K := by
        dsimp [U, u]; rw [smul_smul]; exact congrArg (· • K) (by field_simp [hz.ne'])
      have hzs : (z : ℂ) • V = (s : ℂ) • H := by
        dsimp [V, u]; rw [smul_smul]; exact congrArg (· • H) (by field_simp [hz.ne'])
      rw [smul_add, hzq, hzs, add_comm]
    rw [h_scale, norm_real_smul, abs_of_pos hz]
    have h_cubic : 430 * ‖U‖ * ‖V‖ * (‖U‖ + ‖V‖) ≤ 108 * R ^ 3 * u ^ 3 := by
      have hsq1 : q + s = 1 := by dsimp [q]; ring
      have hsum : ‖U‖ + ‖V‖ ≤ u * (R / 2) := by
        have halg : u * q * (R / 2) + u * s * (R / 2) = (q + s) * (u * (R / 2)) := by ring
        have h1 : ‖U‖ + ‖V‖ ≤ u * q * (R / 2) + u * s * (R / 2) := add_le_add hU_norm hV_norm
        rw [halg, hsq1, one_mul] at h1
        exact h1
      have hU1 : ‖U‖ ≤ u * (R / 2) :=
        le_trans hU_norm (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hu.le hq1) (by positivity))
      have hV1 : ‖V‖ ≤ u * (R / 2) :=
        le_trans hV_norm (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hu.le hs1.le) (by positivity))
      have hUV : ‖U‖ * ‖V‖ ≤ (u * (R / 2)) * (u * (R / 2)) :=
        mul_le_mul hU1 hV1 (norm_nonneg V) (by positivity)
      have hprod : (‖U‖ * ‖V‖) * (‖U‖ + ‖V‖) ≤ ((u * (R / 2)) * (u * (R / 2))) * (u * (R / 2)) :=
        mul_le_mul hUV hsum (add_nonneg (norm_nonneg U) (norm_nonneg V)) (by positivity)
      have h430 := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 430)
      have halg1 : 430 * (‖U‖ * ‖V‖ * (‖U‖ + ‖V‖)) = 430 * ‖U‖ * ‖V‖ * (‖U‖ + ‖V‖) := by ring
      have halg2 : 430 * ((u * (R / 2)) * (u * (R / 2)) * (u * (R / 2))) =
          (215 / 4) * (R ^ 3 * u ^ 3) := by ring
      rw [halg1, halg2] at h430
      have hRu_nn : 0 ≤ R ^ 3 * u ^ 3 := by positivity
      have halg3 : 108 * R ^ 3 * u ^ 3 = 108 * (R ^ 3 * u ^ 3) := by ring
      rw [halg3]
      linarith only [h430, hRu_nn]
    have h_zu3 : z * (108 * R ^ 3 * u ^ 3) = 108 * R ^ 3 * u ^ 2 := by
      dsimp [u]
      field_simp [hz.ne']
    calc
      z * ‖matLog (Ek * Eh * Ek) - (U + V)‖
          ≤ z * (108 * R ^ 3 * u ^ 3) :=
            mul_le_mul_of_nonneg_left (le_trans h_strang h_cubic) hz.le
      _ = 108 * R ^ 3 * u ^ 2 := h_zu3
      _ ≤ (108 * R ^ 3) * (min (a ^ 2) (b ^ 2) / (min s q) ^ 2) :=
            mul_le_mul_of_nonneg_left hu_le_min (by positivity)
      _ ≤ sandwichedErrorConst R s * min (a ^ 2) (b ^ 2) := by
            unfold sandwichedErrorConst
            dsimp [q]
            have h_min_nn : 0 ≤ min (a ^ 2) (b ^ 2) / (min s (1 - s)) ^ 2 := by positivity
            have h_num : 108 * R ^ 3 ≤ 108 * R ^ 3 + 25 * R * (R + 1) ^ 2 + 1 := by
              have : 0 ≤ 25 * R * (R + 1) ^ 2 + 1 := by positivity
              linarith
            calc
              (108 * R ^ 3) * (min (a ^ 2) (b ^ 2) / (min s (1 - s)) ^ 2)
                  ≤ (108 * R ^ 3 + 25 * R * (R + 1) ^ 2 + 1) *
                      (min (a ^ 2) (b ^ 2) / (min s (1 - s)) ^ 2) :=
                    mul_le_mul_of_nonneg_right h_num h_min_nn
              _ = (108 * R ^ 3 + 25 * R * (R + 1) ^ 2 + 1) / (min s (1 - s)) ^ 2 *
                    min (a ^ 2) (b ^ 2) := by ring
  · -- Global Loewner spectrum bound when `u > u₀`
    have hu_gt : u₀ < u := lt_of_not_ge hu_small
    have hEh_bounds := loewner_matExp_smul_bounds hH hH_norm (s / z)
    have hEk_sq : Ek * Ek = matExp (((q / z : ℝ) : ℂ) • K) := by
      have hK_herm : (((q / z : ℝ) : ℂ) • K).IsHermitian := isHermitian_smul_real hK _
      have hEk_rpow : Ek = matRpow (matExp (((q / z : ℝ) : ℂ) • K)) (1 / 2) := by
        rw [matRpow_matExp hK_herm (1 / 2), smul_smul]
        dsimp only [Ek]
        exact congrArg (fun c : ℂ => matExp (c • K)) (by push_cast; ring)
      rw [hEk_rpow, ← matRpow_add (matExp_posDef hK_herm), (by ring : (1 / 2 : ℝ) + 1 / 2 = 1),
        matRpow_one (matExp_posDef hK_herm).posSemidef]
    have hEk2_bounds := loewner_matExp_smul_bounds hK hK_norm (q / z)
    have hEk_pos : Ek.PosDef := matExp_posDef (isHermitian_smul_real hK _)
    have hEh_pos : Eh.PosDef := matExp_posDef (isHermitian_smul_real hH _)
    have hM_pos : (Ek * Eh * Ek).PosDef := posDef_sandwich hEk_pos.isHermitian hEk_pos.isUnit hEh_pos
    have h_abs_sz : |s / z| * (R / 2) = s * R / (2 * z) := by
      rw [abs_of_pos (div_pos hs0 hz)]
      ring
    have h_abs_qz : |q / z| * (R / 2) = q * R / (2 * z) := by
      rw [abs_of_pos (div_pos hq hz)]
      ring
    rw [neg_mul, h_abs_sz] at hEh_bounds
    rw [neg_mul, h_abs_qz] at hEk2_bounds
    have h_sand_low : (Real.exp (-(R / (2 * z))) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤
        Ek * Eh * Ek := by
      have h1 := hermitian_conj_mono hEk_pos.isHermitian hEh_bounds.1
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hEk_sq] at h1
      have h2 := loewner_smul_mono (Real.exp_pos (-(s * R / (2 * z)))).le hEk2_bounds.1
      rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add] at h2
      have hexp : -(s * R / (2 * z)) + -(q * R / (2 * z)) = -(R / (2 * z)) := by
        dsimp [q]; field_simp [hz.ne']; ring
      rw [hexp] at h2
      exact le_trans h2 h1
    have h_sand_high : Ek * Eh * Ek ≤
        (Real.exp (R / (2 * z)) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have h1 := hermitian_conj_mono hEk_pos.isHermitian hEh_bounds.2
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hEk_sq] at h1
      have h2 := loewner_smul_mono (Real.exp_pos (s * R / (2 * z))).le hEk2_bounds.2
      rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add] at h2
      have hexp : s * R / (2 * z) + q * R / (2 * z) = R / (2 * z) := by
        dsimp [q]; field_simp [hz.ne']; ring
      rw [hexp] at h2
      exact le_trans h1 h2
    have h_log_low := loewner_heinz_log (posDef_smul_pos Matrix.PosDef.one (Real.exp_pos _))
      hM_pos h_sand_low
    have h_log_high := loewner_heinz_log hM_pos
      (posDef_smul_pos Matrix.PosDef.one (Real.exp_pos _)) h_sand_high
    have hlog1 : matLog (1 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
      have h0 : (1 : Matrix (Fin d) (Fin d) ℂ) = matExp 0 := by simp [matExp]
      rw [h0, matLog_matExp Matrix.isHermitian_zero]
    rw [matLog_smul_posDef Matrix.PosDef.one (Real.exp_pos _), Real.log_exp, hlog1, add_zero]
      at h_log_low h_log_high
    have h_log_norm : ‖matLog (Ek * Eh * Ek)‖ ≤ R / (2 * z) :=
      norm_le_of_smul_one_sandwich (matLog_isHermitian hM_pos.isHermitian) (by positivity)
        h_log_low h_log_high
    have h_zlog_norm : ‖(z : ℂ) • matLog (Ek * Eh * Ek)‖ ≤ R / 2 := by
      rw [norm_real_smul, abs_of_pos hz]
      calc
        z * ‖matLog (Ek * Eh * Ek)‖ ≤ z * (R / (2 * z)) :=
          mul_le_mul_of_nonneg_left h_log_norm hz.le
        _ = R / 2 := by field_simp [hz.ne']
    have h_lin_norm : ‖(s : ℂ) • H + (q : ℂ) • K‖ ≤ R / 2 := by
      have h1 := norm_add_le ((s : ℂ) • H) ((q : ℂ) • K)
      rw [norm_real_smul, norm_real_smul, abs_of_pos hs0, abs_of_pos hq] at h1
      have hsH : s * ‖H‖ ≤ s * (R / 2) := mul_le_mul_of_nonneg_left hH_norm hs0.le
      have hqK : q * ‖K‖ ≤ q * (R / 2) := mul_le_mul_of_nonneg_left hK_norm hq.le
      have hsq : s * (R / 2) + q * (R / 2) = R / 2 := by dsimp [q]; ring
      linarith only [h1, hsH, hqK, hsq]
    have h_tot_R : ‖(z : ℂ) • matLog (Ek * Eh * Ek) - ((s : ℂ) • H + (q : ℂ) • K)‖ ≤ R := by
      have htri := norm_sub_le ((z : ℂ) • matLog (Ek * Eh * Ek)) ((s : ℂ) • H + (q : ℂ) • K)
      linarith only [htri, h_zlog_norm, h_lin_norm]
    have h1_lt : 1 ≤ 25 * (R + 1) ^ 2 * u ^ 2 := by
      have hu2 : u₀ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hu₀.le hu_gt.le 2
      have hu0_eq : 25 * (R + 1) ^ 2 * u₀ ^ 2 = 1 := by
        dsimp [u₀]
        field_simp [(by positivity : 5 * (R + 1) ≠ 0)]
        ring
      calc
        (1 : ℝ) = 25 * (R + 1) ^ 2 * u₀ ^ 2 := hu0_eq.symm
        _ ≤ 25 * (R + 1) ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_left hu2 (by positivity)
    calc
      ‖(z : ℂ) • matLog (Ek * Eh * Ek) - ((s : ℂ) • H + (q : ℂ) • K)‖
          ≤ R * 1 := by linarith only [h_tot_R]
      _ ≤ R * (25 * (R + 1) ^ 2 * u ^ 2) := mul_le_mul_of_nonneg_left h1_lt hR.le
      _ = 25 * R * (R + 1) ^ 2 * u ^ 2 := by ring
      _ ≤ (25 * R * (R + 1) ^ 2) * (min (a ^ 2) (b ^ 2) / (min s q) ^ 2) :=
            mul_le_mul_of_nonneg_left hu_le_min (by positivity)
      _ ≤ sandwichedErrorConst R s * min (a ^ 2) (b ^ 2) := by
            unfold sandwichedErrorConst
            dsimp [q]
            have h_min_nn : 0 ≤ min (a ^ 2) (b ^ 2) / (min s (1 - s)) ^ 2 := by positivity
            have h_num : 25 * R * (R + 1) ^ 2 ≤ 108 * R ^ 3 + 25 * R * (R + 1) ^ 2 + 1 := by
              have : 0 ≤ 108 * R ^ 3 := by positivity
              linarith
            calc
              (25 * R * (R + 1) ^ 2) * (min (a ^ 2) (b ^ 2) / (min s (1 - s)) ^ 2)
                  ≤ (108 * R ^ 3 + 25 * R * (R + 1) ^ 2 + 1) *
                      (min (a ^ 2) (b ^ 2) / (min s (1 - s)) ^ 2) :=
                    mul_le_mul_of_nonneg_right h_num h_min_nn
              _ = (108 * R ^ 3 + 25 * R * (R + 1) ^ 2 + 1) / (min s (1 - s)) ^ 2 *
                    min (a ^ 2) (b ^ 2) := by ring

/-- Explicit dimension-free constant `C_{R, s}` (symmetric under `s ↔ 1 - s`) for the lower
weighted operator geometric mean error bound. -/
def geomMeanErrorConst (R s : ℝ) : ℝ :=
  let δ := min (1 / (10 * (R + 1))) (1 / 4)
  let ms := min s (1 - s)
  let δ' := ms * δ / (20 * (R + 2) * Real.exp R)
  (430 * R * (R + 1) ^ 2 + 108 * R ^ 3) +
    (R / 2 + 4 * R * Real.exp R + 430 * R ^ 2 * (R + 2)) / (δ ^ 2) +
    (2 * R + 1) / (δ' * δ)

lemma geomMeanErrorConst_pos {R s : ℝ} (hR : 0 < R) (hs0 : 0 < s) (hs1 : s < 1) :
    0 < geomMeanErrorConst R s := by
  unfold geomMeanErrorConst
  dsimp only
  have hδ : 0 < min (1 / (10 * (R + 1))) (1 / 4 : ℝ) := lt_min (by positivity) (by norm_num)
  have hms : 0 < min s (1 - s) := lt_min hs0 (sub_pos.mpr hs1)
  have hδ' : 0 < min s (1 - s) * min (1 / (10 * (R + 1))) (1 / 4) /
      (20 * (R + 2) * Real.exp R) := by positivity
  positivity

lemma geomMeanErrorConst_symm (R s : ℝ) :
    geomMeanErrorConst R (1 - s) = geomMeanErrorConst R s := by
  unfold geomMeanErrorConst
  have h1 : 1 - (1 - s) = s := by ring
  rw [h1, min_comm (1 - s) s]

private lemma matrix_decomp_region1 {d : ℕ}
    (L H K W1 : Matrix (Fin d) (Fin d) ℂ) {T s q a b θ : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hTθ : T * θ = q / b) (hT1mθ : T * (1 - θ) = s / a) :
    (T : ℂ) • L - ((s : ℂ) • H + (q : ℂ) • K) =
      (T : ℂ) • (L - ((a : ℂ) • H + (θ : ℂ) • W1)) +
      ((T * θ : ℝ) : ℂ) • (W1 - (((-a : ℝ) : ℂ) • H + (b : ℂ) • K)) := by
  have hs_eq : s = (T * (1 - θ)) * a := by rw [hT1mθ, div_mul_cancel₀ _ ha]
  have hq_eq : q = (T * θ) * b := by rw [hTθ, div_mul_cancel₀ _ hb]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hs_eq, hq_eq]
  push_cast
  ring

private lemma matrix_decomp_region2 {d : ℕ}
    (L H K W1 : Matrix (Fin d) (Fin d) ℂ) {T s q a b θ : ℝ}
    (hb : b ≠ 0) (hTa : T * a = s + q * a / b) (hTθ : T * θ = q / b) :
    (T : ℂ) • L - ((s : ℂ) • H + (q : ℂ) • K) =
      (T : ℂ) • (L - ((a : ℂ) • H + (θ : ℂ) • W1)) +
      ((q * a / b : ℝ) : ℂ) • H +
      ((q / b : ℝ) : ℂ) • (W1 - (b : ℂ) • K) := by
  have hqa_eq : q * a / b = (T * θ) * a := by rw [hTθ]; ring
  have hs_eq : s = T * a - (T * θ) * a := by linarith only [hTa, hqa_eq]
  have hq_eq : q = (T * θ) * b := by rw [hTθ, div_mul_cancel₀ _ hb]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hqa_eq, ← hTθ, hs_eq, hq_eq]
  push_cast
  ring

set_option maxHeartbeats 800000 in
private lemma opGeomMean_log_error_bound_le_case {d : ℕ}
    {R s a b : ℝ} (hR : 0 < R) (hs0 : 0 < s) (hs1 : s < 1)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hab : a ≤ b)
    {H K : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hH_norm : ‖H‖ ≤ R / 2) (hK_norm : ‖K‖ ≤ R / 2) :
    let q := 1 - s
    let T := s / a + q / b
    let θ := (q / b) / T
    ‖(T : ℂ) • matLog
        (opGeomMean (matExp ((a : ℂ) • H)) (matExp ((b : ℂ) • K)) θ) -
        ((s : ℂ) • H + (q : ℂ) • K)‖ ≤
      geomMeanErrorConst R s * (a * b) := by
  intro q T θ
  have ha0 : 0 < a := ha.1
  have ha1 : a ≤ 1 := ha.2
  have hb0 : 0 < b := hb.1
  have hb1 : b ≤ 1 := hb.2
  have hq : 0 < q := sub_pos.mpr hs1
  have hT : 0 < T := add_pos (div_pos hs0 ha0) (div_pos hq hb0)
  have hθ0 : 0 < θ := div_pos (div_pos hq hb0) hT
  have hθ1 : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one hT]
    dsimp [T]
    linarith [div_pos hs0 ha0]
  have hTθ : T * θ = q / b := mul_div_cancel₀ (q / b) hT.ne'
  have hT1mθ : T * (1 - θ) = s / a := by
    have : T * (1 - θ) = T - T * θ := by ring
    rw [this, hTθ]
    dsimp [T]
    ring
  let δ := min (1 / (10 * (R + 1))) (1 / 4 : ℝ)
  let ms := min s q
  let δ' := ms * δ / (20 * (R + 2) * Real.exp R)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hms_pos : 0 < ms := lt_min hs0 hq
  have hδ'_pos : 0 < δ' := by positivity
  let Pa := matExp ((a : ℂ) • H)
  let Qb := matExp ((b : ℂ) • K)
  have haH_herm : ((a : ℂ) • H).IsHermitian := isHermitian_smul_real hH a
  have hbK_herm : ((b : ℂ) • K).IsHermitian := isHermitian_smul_real hK b
  have hPa : Pa.PosDef := matExp_posDef haH_herm
  have hQb : Qb.PosDef := matExp_posDef hbK_herm
  have hPa_half : matRpow Pa (1 / 2) = matExp (((a / 2 : ℝ) : ℂ) • H) := by
    rw [matRpow_matExp haH_herm (1 / 2), smul_smul]
    exact congrArg (fun c : ℂ => matExp (c • H)) (by push_cast; ring)
  have hPa_nhalf : matRpow Pa (-(1 / 2)) = matExp (((-(a / 2) : ℝ) : ℂ) • H) := by
    rw [matRpow_matExp haH_herm (-(1 / 2)), smul_smul]
    exact congrArg (fun c : ℂ => matExp (c • H)) (by push_cast; ring)
  let E_nh := matExp (((-(a / 2) : ℝ) : ℂ) • H)
  let E_ph := matExp (((a / 2 : ℝ) : ℂ) • H)
  have hEnh_pos : E_nh.PosDef := matExp_posDef (isHermitian_smul_real hH _)
  have hEph_pos : E_ph.PosDef := matExp_posDef (isHermitian_smul_real hH _)
  let M1 := E_nh * Qb * E_nh
  have hM1_pos : M1.PosDef := posDef_sandwich hEnh_pos.isHermitian hEnh_pos.isUnit hQb
  let W1 := matLog M1
  have hW1_herm : W1.IsHermitian := matLog_isHermitian hM1_pos.isHermitian
  have hGM_eq : opGeomMean Pa Qb θ = E_ph * matExp ((θ : ℂ) • W1) * E_ph := by
    unfold opGeomMean
    rw [hPa_half, hPa_nhalf, matRpow_eq_matExp_smul_matLog hM1_pos θ]
  have hlog1 : matLog (1 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
    have h0 : (1 : Matrix (Fin d) (Fin d) ℂ) = matExp 0 := by simp [matExp]
    rw [h0, matLog_matExp Matrix.isHermitian_zero]
  have hQb_bd := loewner_matExp_smul_bounds hK hK_norm b
  have hEnh_sq : E_nh * E_nh = matExp (((-a : ℝ) : ℂ) • H) := by
    have hEnh_rpow : E_nh = matRpow Pa (-(1 / 2)) := hPa_nhalf.symm
    rw [hEnh_rpow, ← matRpow_add hPa, (by ring : -(1 / 2 : ℝ) + -(1 / 2) = -1),
      matRpow_matExp haH_herm (-1), smul_smul]
    exact congrArg (fun c : ℂ => matExp (c • H)) (by push_cast; ring)
  have hEph_sq : E_ph * E_ph = Pa := by
    have hEph_rpow : E_ph = matRpow Pa (1 / 2) := hPa_half.symm
    rw [hEph_rpow, ← matRpow_add hPa, (by ring : (1 / 2 : ℝ) + 1 / 2 = 1),
      matRpow_one hPa.posSemidef]
  have hPa_inv_bd := loewner_matExp_smul_bounds hH hH_norm (-a)
  have hPa_bd := loewner_matExp_smul_bounds hH hH_norm a
  rw [abs_of_pos hb.1] at hQb_bd
  rw [abs_neg, abs_of_pos ha.1] at hPa_inv_bd
  rw [abs_of_pos ha.1] at hPa_bd
  have hM1_low : (Real.exp (-((a + b) * (R / 2))) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ M1 := by
    have h1 := hermitian_conj_mono hEnh_pos.isHermitian hQb_bd.1
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hEnh_sq] at h1
    have h2 := loewner_smul_mono (Real.exp_pos (-b * (R / 2))).le hPa_inv_bd.1
    rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add] at h2
    have hexp : -b * (R / 2) + -a * (R / 2) = -((a + b) * (R / 2)) := by ring
    rw [hexp] at h2
    exact le_trans h2 h1
  have hM1_high : M1 ≤ (Real.exp ((a + b) * (R / 2)) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have h1 := hermitian_conj_mono hEnh_pos.isHermitian hQb_bd.2
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hEnh_sq] at h1
    have h2 := loewner_smul_mono (Real.exp_pos (b * (R / 2))).le hPa_inv_bd.2
    rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add] at h2
    have hexp : b * (R / 2) + a * (R / 2) = (a + b) * (R / 2) := by ring
    rw [hexp] at h2
    exact le_trans h1 h2
  have hW1_norm_R : ‖W1‖ ≤ R := by
    have hl := loewner_heinz_log (posDef_smul_pos Matrix.PosDef.one (Real.exp_pos _)) hM1_pos hM1_low
    have hh := loewner_heinz_log hM1_pos (posDef_smul_pos Matrix.PosDef.one (Real.exp_pos _)) hM1_high
    rw [matLog_smul_posDef Matrix.PosDef.one (Real.exp_pos _), Real.log_exp, hlog1, add_zero]
      at hl hh
    have hn := norm_le_of_smul_one_sandwich hW1_herm (by positivity) hl hh
    have hab2 : (a + b) * (R / 2) ≤ R := by
      have hab_le2 : a + b ≤ 2 := by linarith only [ha1, hb1]
      have hm := mul_le_mul_of_nonneg_right hab_le2 (by positivity : 0 ≤ R / 2)
      linarith only [hm]
    exact le_trans hn hab2
  by_cases hb_small : b ≤ δ
  · -- Region 1: `a ≤ b ≤ δ`, apply two-stage Strang-splitting
    have ha_small : a ≤ δ := le_trans hab hb_small
    have hδ_le1 : δ ≤ 1 / (10 * (R + 1)) := min_le_left _ _
    have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
    let U1 := ((-a : ℝ) : ℂ) • H
    let V1 := (b : ℂ) • K
    have hU1_herm : U1.IsHermitian := isHermitian_smul_real hH (-a)
    have hV1_herm : V1.IsHermitian := hbK_herm
    have hU1_norm : ‖U1‖ ≤ a * (R / 2) := by
      rw [norm_real_smul, abs_neg, abs_of_pos ha0]
      exact mul_le_mul_of_nonneg_left hH_norm ha0.le
    have hV1_norm : ‖V1‖ ≤ b * (R / 2) := by
      rw [norm_real_smul, abs_of_pos hb0]
      exact mul_le_mul_of_nonneg_left hK_norm hb0.le
    have hbR_tenth : b * (R + 1) ≤ 1 / 10 := by
      have h1 : b * (R + 1) ≤ δ * (R + 1) := mul_le_mul_of_nonneg_right hb_small (by positivity)
      have h2 : δ * (R + 1) ≤ (1 / (10 * (R + 1))) * (R + 1) :=
        mul_le_mul_of_nonneg_right hδ_le1 (by positivity)
      have h3 : (1 / (10 * (R + 1))) * (R + 1) = 1 / 10 := by
        field_simp [(by positivity : R + 1 ≠ 0)]
      linarith only [h1, h2, h3]
    have haR_tenth : a * (R + 1) ≤ 1 / 10 :=
      le_trans (mul_le_mul_of_nonneg_right hab (by positivity)) hbR_tenth
    have hU1_tenth : ‖U1‖ ≤ 1 / 10 := by
      have h1 : a * (R / 2) ≤ a * (R + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hR]) ha0.le
      exact le_trans hU1_norm (le_trans h1 haR_tenth)
    have hV1_tenth : ‖V1‖ ≤ 1 / 10 := by
      have h1 : b * (R / 2) ≤ b * (R + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hR]) hb0.le
      exact le_trans hV1_norm (le_trans h1 hbR_tenth)
    have h_strang1 := norm_strang_matLog_sub_le hU1_herm hV1_herm hU1_tenth hV1_tenth
    have hU1_half : ((1 / 2 : ℝ) : ℂ) • U1 = ((-(a / 2) : ℝ) : ℂ) • H := by
      dsimp [U1]; rw [smul_smul]; exact congrArg (· • H) (by ring)
    have h_lhs1 :
        matExp (((1 / 2 : ℝ) : ℂ) • U1) * matExp V1 * matExp (((1 / 2 : ℝ) : ℂ) • U1) = M1 := by
      dsimp only [M1, E_nh, Qb, V1]
      rw [hU1_half]
    rw [h_lhs1] at h_strang1
    change ‖W1 - (U1 + V1)‖ ≤ 430 * ‖U1‖ * ‖V1‖ * (‖U1‖ + ‖V1‖) at h_strang1
    have hW1_err : ‖W1 - (U1 + V1)‖ ≤ 108 * R ^ 3 * (a * b ^ 2) := by
      have hsum : ‖U1‖ + ‖V1‖ ≤ b * R := by
        have haR_bR : a * (R / 2) ≤ b * (R / 2) :=
          mul_le_mul_of_nonneg_right hab (by positivity)
        linarith only [hU1_norm, hV1_norm, haR_bR]
      have hprod : ‖U1‖ * ‖V1‖ ≤ (a * (R / 2)) * (b * (R / 2)) :=
        mul_le_mul hU1_norm hV1_norm (norm_nonneg V1) (by positivity)
      have h1 := mul_le_mul hprod hsum (add_nonneg (norm_nonneg U1) (norm_nonneg V1)) (by positivity)
      have h430 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 430)
      have halg1 : 430 * (‖U1‖ * ‖V1‖ * (‖U1‖ + ‖V1‖)) =
          430 * ‖U1‖ * ‖V1‖ * (‖U1‖ + ‖V1‖) := by ring
      have halg2 : 430 * ((a * (R / 2)) * (b * (R / 2)) * (b * R)) =
          (215 / 2) * (R ^ 3 * (a * b ^ 2)) := by ring
      rw [halg1, halg2] at h430
      have hRab_nn : 0 ≤ R ^ 3 * (a * b ^ 2) := by positivity
      have halg3 : 108 * R ^ 3 * (a * b ^ 2) = 108 * (R ^ 3 * (a * b ^ 2)) := by ring
      rw [halg3]
      linarith only [h_strang1, h430, hRab_nn]
    have hW1_small : ‖W1‖ ≤ (R + 1) * b := by
      have hl := loewner_heinz_log (posDef_smul_pos Matrix.PosDef.one (Real.exp_pos _)) hM1_pos hM1_low
      have hh := loewner_heinz_log hM1_pos (posDef_smul_pos Matrix.PosDef.one (Real.exp_pos _)) hM1_high
      rw [matLog_smul_posDef Matrix.PosDef.one (Real.exp_pos _), Real.log_exp, hlog1, add_zero]
        at hl hh
      have hn := norm_le_of_smul_one_sandwich hW1_herm (by positivity) hl hh
      have hab_2b : (a + b) * (R / 2) ≤ (2 * b) * (R / 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hab]) (by positivity)
      have hRb_le : b * R ≤ (R + 1) * b := by
        have : 1 * R ≤ R + 1 := by linarith only [hR]
        have hm := mul_le_mul_of_nonneg_right this hb0.le
        linarith only [hm]
      have halg : (2 * b) * (R / 2) = b * R := by ring
      rw [halg] at hab_2b
      linarith only [hn, hab_2b, hRb_le]
    let U2 := (a : ℂ) • H
    let V2 := (θ : ℂ) • W1
    have hV2_herm : V2.IsHermitian := isHermitian_smul_real hW1_herm θ
    have hU2_norm : ‖U2‖ ≤ a * (R / 2) := by
      rw [norm_real_smul, abs_of_pos ha0]
      exact mul_le_mul_of_nonneg_left hH_norm ha0.le
    have hV2_norm : ‖V2‖ ≤ θ * ((R + 1) * b) := by
      rw [norm_real_smul, abs_of_pos hθ0]
      exact mul_le_mul_of_nonneg_left hW1_small hθ0.le
    have hU2_tenth : ‖U2‖ ≤ 1 / 10 := by
      have h1 : a * (R / 2) ≤ a * (R + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hR]) ha0.le
      exact le_trans hU2_norm (le_trans h1 haR_tenth)
    have hV2_tenth : ‖V2‖ ≤ 1 / 10 := by
      calc
        ‖V2‖ ≤ 1 * ((R + 1) * b) :=
          le_trans hV2_norm (mul_le_mul_of_nonneg_right hθ1.le (by positivity))
        _ = b * (R + 1) := by ring
        _ ≤ 1 / 10 := hbR_tenth
    have h_strang2 := norm_strang_matLog_sub_le haH_herm hV2_herm hU2_tenth hV2_tenth
    have hU2_half : ((1 / 2 : ℝ) : ℂ) • U2 = ((a / 2 : ℝ) : ℂ) • H := by
      dsimp [U2]; rw [smul_smul]; exact congrArg (· • H) (by ring)
    have h_lhs2 :
        matExp (((1 / 2 : ℝ) : ℂ) • U2) * matExp V2 * matExp (((1 / 2 : ℝ) : ℂ) • U2) =
          opGeomMean Pa Qb θ := by
      rw [hGM_eq]
      dsimp only [E_ph, V2]
      rw [hU2_half]
    rw [h_lhs2] at h_strang2
    have h_target_decomp :
        (T : ℂ) • matLog (opGeomMean Pa Qb θ) - ((s : ℂ) • H + (q : ℂ) • K) =
          (T : ℂ) • (matLog (opGeomMean Pa Qb θ) - (U2 + V2)) +
          ((T * θ : ℝ) : ℂ) • (W1 - (U1 + V1)) :=
      matrix_decomp_region1 (matLog (opGeomMean Pa Qb θ)) H K W1 ha0.ne' hb0.ne' hTθ hT1mθ
    rw [h_target_decomp]
    have h_sum_U2V2 : ‖U2‖ + ‖V2‖ ≤ 2 * (R + 1) * b := by
      have h1 : ‖V2‖ ≤ (R + 1) * b :=
        le_trans hV2_norm (mul_le_of_le_one_left' (by positivity) hθ1.le)
      have h2 : ‖U2‖ ≤ (R + 1) * b := by
        have ha_b : a * (R / 2) ≤ b * (R / 2) := mul_le_mul_of_nonneg_right hab (by positivity)
        have hb_R1 : b * (R / 2) ≤ (R + 1) * b := by
          have : R / 2 ≤ R + 1 := by linarith only [hR]
          have hm := mul_le_mul_of_nonneg_right this hb0.le
          linarith only [hm]
        exact le_trans hU2_norm (le_trans ha_b hb_R1)
      have halg : (R + 1) * b + (R + 1) * b = 2 * (R + 1) * b := by ring
      linarith only [h1, h2, halg]
    have h_term1 : ‖(T : ℂ) • (matLog (opGeomMean Pa Qb θ) - (U2 + V2))‖ ≤
        430 * R * (R + 1) ^ 2 * (a * b) := by
      rw [norm_real_smul, abs_of_pos hT]
      have h_st : 430 * ‖U2‖ * ‖V2‖ * (‖U2‖ + ‖V2‖) ≤
          430 * R * (R + 1) ^ 2 * θ * (a * b ^ 2) := by
        have hUV : ‖U2‖ * ‖V2‖ ≤ (a * (R / 2)) * (θ * ((R + 1) * b)) :=
          mul_le_mul hU2_norm hV2_norm (norm_nonneg V2) (by positivity)
        have hm := mul_le_mul hUV h_sum_U2V2 (add_nonneg (norm_nonneg U2) (norm_nonneg V2))
          (by positivity)
        have h430 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 430)
        have halg1 : 430 * (‖U2‖ * ‖V2‖ * (‖U2‖ + ‖V2‖)) =
            430 * ‖U2‖ * ‖V2‖ * (‖U2‖ + ‖V2‖) := by ring
        have halg2 : 430 * ((a * (R / 2)) * (θ * ((R + 1) * b)) * (2 * (R + 1) * b)) =
            430 * R * (R + 1) ^ 2 * θ * (a * b ^ 2) := by ring
        rw [halg1, halg2] at h430
        exact h430
      have hq1 : q ≤ 1 := by dsimp [q]; linarith only [hs0]
      calc
        T * ‖matLog (opGeomMean Pa Qb θ) - (U2 + V2)‖
            ≤ T * (430 * R * (R + 1) ^ 2 * θ * (a * b ^ 2)) :=
              mul_le_mul_of_nonneg_left (le_trans h_strang2 h_st) hT.le
        _ = (T * θ) * b * (430 * R * (R + 1) ^ 2 * (a * b)) := by ring
        _ = q * (430 * R * (R + 1) ^ 2 * (a * b)) := by
              rw [hTθ, div_mul_cancel₀ _ hb0.ne']
        _ ≤ 1 * (430 * R * (R + 1) ^ 2 * (a * b)) :=
              mul_le_mul_of_nonneg_right hq1 (by positivity)
        _ = 430 * R * (R + 1) ^ 2 * (a * b) := one_mul _
    have h_term2 : ‖((T * θ : ℝ) : ℂ) • (W1 - (U1 + V1))‖ ≤ 108 * R ^ 3 * (a * b) := by
      rw [norm_real_smul, hTθ, abs_of_pos (div_pos hq hb0)]
      have hq1 : q ≤ 1 := by dsimp [q]; linarith
      calc
        (q / b) * ‖W1 - (U1 + V1)‖
            ≤ (q / b) * (108 * R ^ 3 * (a * b ^ 2)) :=
              mul_le_mul_of_nonneg_left hW1_err (by positivity)
        _ = q * (108 * R ^ 3 * (a * b)) := by field_simp [hb0.ne']
        _ ≤ 1 * (108 * R ^ 3 * (a * b)) := mul_le_mul_of_nonneg_right hq1 (by positivity)
        _ = 108 * R ^ 3 * (a * b) := one_mul _
    have h_tri := norm_add_le
      ((T : ℂ) • (matLog (opGeomMean Pa Qb θ) - (U2 + V2)))
      (((T * θ : ℝ) : ℂ) • (W1 - (U1 + V1)))
    have h_const_ge : 430 * R * (R + 1) ^ 2 + 108 * R ^ 3 ≤ geomMeanErrorConst R s := by
      unfold geomMeanErrorConst
      dsimp only
      have hd1 : 0 < min (1 / (10 * (R + 1))) (1 / 4 : ℝ) := hδ_pos
      have hd2 : 0 < min s (1 - s) * min (1 / (10 * (R + 1))) (1 / 4) /
          (20 * (R + 2) * Real.exp R) := hδ'_pos
      have h_extra : 0 ≤ (R / 2 + 4 * R * Real.exp R + 430 * R ^ 2 * (R + 2)) / (hd1 |> fun _ =>
          (min (1 / (10 * (R + 1))) (1 / 4)) ^ 2) +
          (2 * R + 1) / ((min s (1 - s) * min (1 / (10 * (R + 1))) (1 / 4) /
            (20 * (R + 2) * Real.exp R)) * min (1 / (10 * (R + 1))) (1 / 4)) := by
        positivity
      linarith only [h_extra]
    have h_mul := mul_le_mul_of_nonneg_right h_const_ge (mul_pos ha.1 hb.1).le
    have h_add_ab : (430 * R * (R + 1) ^ 2 + 108 * R ^ 3) * (a * b) =
        430 * R * (R + 1) ^ 2 * (a * b) + 108 * R ^ 3 * (a * b) := by ring
    linarith only [h_tri, h_term1, h_term2, h_mul, h_add_ab]
  · -- `b > δ`: split into Region 2 (`a ≤ δ'`) and Region 3 (`a > δ'`)
    have hb_gt : δ < b := lt_of_not_ge hb_small
    by_cases ha_tiny : a ≤ δ'
    · -- Region 2: `a ≤ δ'` and `b > δ`
      -- First prove `‖W1 - b • K‖ ≤ 4 * R * Real.exp R * a` via Loewner comparison
      let η1 := E_nh - 1
      have ha_R_half : a * R ≤ 1 / 10 := by
        have h1 : δ' ≤ δ := by
          dsimp [δ']
          have hms1 : ms ≤ 1 := le_trans (min_le_left s q) hs1.le
          have hden1 : 1 ≤ 20 * (R + 2) * Real.exp R := by
            have he1 : 1 ≤ Real.exp R := Real.one_le_exp hR.le
            have hR2 : 1 ≤ 20 * (R + 2) := by linarith only [hR]
            exact one_le_mul_of_one_le_of_one_le hR2 he1
          calc
            ms * δ / (20 * (R + 2) * Real.exp R) ≤ (1 * δ) / 1 :=
              div_le_div_both (by positivity) (mul_le_mul_of_nonneg_right hms1 hδ_pos.le)
                zero_lt_one hden1
            _ = δ := by ring
        have h2 : a * (R + 1) ≤ (1 / (10 * (R + 1))) * (R + 1) :=
          mul_le_mul_of_nonneg_right (le_trans ha_tiny (le_trans h1 (min_le_left _ _)))
            (by positivity)
        have h3 : (1 / (10 * (R + 1))) * (R + 1) = 1 / 10 := by
          field_simp [(by positivity : R + 1 ≠ 0)]
        have haR_le : a * R ≤ a * (R + 1) :=
          mul_le_mul_of_nonneg_left (by linarith only [hR]) ha0.le
        linarith only [haR_le, h2, h3]
      have hη1_norm : ‖η1‖ ≤ a * (R / 2) := by
        have h_cfc : η1 = hH.cfc (fun x => Real.exp (-(a / 2) * x) - 1) := by
          have hc1 : ((-(a / 2) : ℝ) : ℂ) • H = cfc (fun x : ℝ => -(a / 2) * x) H := by
            rw [hH.cfc_eq, ← hermitian_cfc_smul, hermitian_cfc_id]
          have hh1 : (((-(a / 2) : ℝ) : ℂ) • H).IsHermitian :=
            isHermitian_smul_real hH (-(a / 2))
          have hE1 : E_nh = hH.cfc (fun x => Real.exp (-(a / 2) * x)) := by
            calc
              E_nh = cfc Real.exp (((-(a / 2) : ℝ) : ℂ) • H) := by
                dsimp only [E_nh]
                rw [matExp_eq_hermitian_cfc hh1, ← hh1.cfc_eq]
              _ = cfc Real.exp (cfc (fun x : ℝ => -(a / 2) * x) H) := by rw [hc1]
              _ = hH.cfc (Real.exp ∘ (fun x : ℝ => -(a / 2) * x)) := by
                rw [hermitian_cfc_comp hH, hH.cfc_eq]
              _ = hH.cfc (fun x => Real.exp (-(a / 2) * x)) := rfl
          dsimp [η1]
          rw [hE1, ← hermitian_cfc_one hH, sub_eq_add_neg]
          have hneg : -hH.cfc (fun _ => 1) = ((-1 : ℝ) : ℂ) • hH.cfc (fun _ => 1) := by simp
          rw [hneg, hermitian_cfc_smul, hermitian_cfc_add]
          refine hermitian_cfc_congr hH fun i => by ring
        rw [h_cfc]
        refine norm_hermitian_cfc_le hH _ (by positivity) fun i => ?_
        have hi := abs_eigenvalues_le_norm hH i
        have h_arg : |-(a / 2) * hH.eigenvalues i| ≤ 1 / 2 := by
          rw [abs_mul, abs_neg, abs_of_pos (half_pos ha.1)]
          have hm := mul_le_mul_of_nonneg_left (le_trans hi hH_norm) (half_pos ha.1).le
          have halg : a / 2 * (R / 2) = (1 / 4) * (a * R) := by ring
          linarith only [hm, halg, ha_R_half]
        have hex := abs_exp_sub_one_le_two_mul h_arg
        rw [abs_mul, abs_neg, abs_of_pos (half_pos ha.1)] at hex
        have hm := mul_le_mul_of_nonneg_left (le_trans hi hH_norm) ha.1.le
        have halg : 2 * (a / 2 * |hH.eigenvalues i|) = a * |hH.eigenvalues i| := by ring
        linarith only [hex, hm, halg]
      have hQb_norm : ‖Qb‖ ≤ Real.exp (R / 2) := by
        have h_cfc : Qb = hK.cfc (fun x => Real.exp (b * x)) := by
          have hc1 : (b : ℂ) • K = cfc (fun x : ℝ => b * x) K := by
            rw [hK.cfc_eq, ← hermitian_cfc_smul, hermitian_cfc_id]
          calc
            Qb = cfc Real.exp ((b : ℂ) • K) := by
              dsimp only [Qb]
              rw [matExp_eq_hermitian_cfc hbK_herm, ← hbK_herm.cfc_eq]
            _ = hK.cfc (Real.exp ∘ (fun x : ℝ => b * x)) := by
              rw [hc1, hermitian_cfc_comp hK, hK.cfc_eq]
            _ = hK.cfc (fun x => Real.exp (b * x)) := rfl
        rw [h_cfc]
        refine norm_hermitian_cfc_le hK _ (Real.exp_pos _).le fun i => ?_
        rw [abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        have hi := le_trans (abs_eigenvalues_le_norm hK i) hK_norm
        have hbx : b * hK.eigenvalues i ≤ b * (R / 2) :=
          mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hi) hb.1.le
        have hbR_le : b * (R / 2) ≤ 1 * (R / 2) :=
          mul_le_mul_of_nonneg_right hb1 (by positivity)
        linarith only [hbx, hbR_le]
      let Δ := M1 - Qb
      have hΔ_herm : Δ.IsHermitian := hM1_pos.isHermitian.sub hQb.isHermitian
      have hΔ_eq : Δ = η1 * Qb + Qb * η1 + η1 * Qb * η1 := by
        have hE : E_nh = 1 + η1 := by dsimp [η1]; abel
        dsimp [Δ, M1]
        rw [hE]
        noncomm_ring
      have hΔ_norm : ‖Δ‖ ≤ (3 / 2) * R * Real.exp (R / 2) * a := by
        rw [hΔ_eq]
        have ha1 := norm_add_le (η1 * Qb + Qb * η1) (η1 * Qb * η1)
        have ha2 := norm_add_le (η1 * Qb) (Qb * η1)
        have hm1 := le_trans (norm_mul_le η1 Qb)
          (mul_le_mul hη1_norm hQb_norm (norm_nonneg Qb) (by positivity))
        have hm2 := le_trans (norm_mul_le Qb η1)
          (mul_le_mul hQb_norm hη1_norm (norm_nonneg η1) (Real.exp_pos _).le)
        have hη1_half : ‖η1‖ ≤ 1 / 2 := by
          have halg0 : a * (R / 2) = (1 / 2) * (a * R) := by ring
          linarith only [hη1_norm, halg0, ha_R_half]
        have hm3 : ‖η1 * Qb * η1‖ ≤ (a * (R / 2)) * Real.exp (R / 2) * (1 / 2) :=
          le_trans (norm_mul_le (η1 * Qb) η1)
            (mul_le_mul hm1 hη1_half (norm_nonneg η1) (by positivity))
        have halg : (a * (R / 2)) * Real.exp (R / 2) + Real.exp (R / 2) * (a * (R / 2)) +
            (a * (R / 2)) * Real.exp (R / 2) * (1 / 2) =
            (5 / 4) * (R * Real.exp (R / 2) * a) := by ring
        have hRe_pos : 0 ≤ R * Real.exp (R / 2) * a := by positivity
        have halg2 : (3 / 2) * R * Real.exp (R / 2) * a =
            (3 / 2) * (R * Real.exp (R / 2) * a) := by ring
        linarith only [ha1, ha2, hm1, hm2, hm3, halg, hRe_pos, halg2]
      let c2 : ℝ := 2 * R * Real.exp R
      have hc2a_half : c2 * a ≤ 1 / 2 := by
        have h1 : c2 * a ≤ c2 * δ' := mul_le_mul_of_nonneg_left ha_tiny (by positivity)
        have h2 : c2 * δ' = (ms * δ * R) / (10 * (R + 2)) := by
          dsimp [c2, δ']
          field_simp [(Real.exp_pos R).ne', (by positivity : R + 2 ≠ 0)]
          ring
        have hms1 : ms ≤ 1 := le_trans (min_le_left s q) hs1.le
        have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
        have h3 : (ms * δ * R) / (10 * (R + 2)) ≤ (1 * (1 / 4) * (R + 2)) / (10 * (R + 2)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hm1 : ms * δ ≤ 1 * (1 / 4) := mul_le_mul hms1 hδ1 hδ_pos.le zero_le_one
          have hm2 : (ms * δ) * R ≤ (1 * (1 / 4)) * (R + 2) :=
            mul_le_mul hm1 (by linarith only [hR]) hR.le (by norm_num)
          linarith only [hm2]
        have h4 : (1 * (1 / 4 : ℝ) * (R + 2)) / (10 * (R + 2)) = 1 / 40 := by
          field_simp [(by positivity : R + 2 ≠ 0)]; ring
        linarith only [h1, h2, h3, h4]
      have h1_le_Qb : (1 : Matrix (Fin d) (Fin d) ℂ) ≤ (Real.exp (R / 2) : ℂ) • Qb := by
        have h1 := loewner_smul_mono (Real.exp_pos (R / 2)).le hQb_bd.1
        rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add] at h1
        have hexp : R / 2 + -b * (R / 2) ≥ 0 := by
          have hbR_le : b * (R / 2) ≤ 1 * (R / 2) :=
            mul_le_mul_of_nonneg_right hb1 (by positivity)
          linarith only [hbR_le]
        have h_one : (1 : Matrix (Fin d) (Fin d) ℂ) ≤
            (Real.exp (R / 2 + -b * (R / 2)) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          simpa using loewner_scalar_mono Matrix.PosDef.one.posSemidef (Real.one_le_exp hexp)
        exact le_trans h_one h1
      have hΔ_bd := hermitian_loewner_norm_bounds hΔ_herm
      have h_norm_Qb : ((‖Δ‖ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤
          ((c2 * a : ℝ) : ℂ) • Qb := by
        have h1 := loewner_smul_mono (norm_nonneg Δ) h1_le_Qb
        rw [smul_smul, ← Complex.ofReal_mul] at h1
        have h_le_c2 : ‖Δ‖ * Real.exp (R / 2) ≤ c2 * a := by
          have hm := mul_le_mul_of_nonneg_right hΔ_norm (Real.exp_pos (R / 2)).le
          have hexp2 : Real.exp (R / 2) * Real.exp (R / 2) = Real.exp R := by
            rw [← Real.exp_add]; congr 1; ring
          have h_rhs : ((3 / 2) * R * Real.exp (R / 2) * a) * Real.exp (R / 2) =
              (3 / 2) * R * Real.exp R * a := by
            calc
              ((3 / 2) * R * Real.exp (R / 2) * a) * Real.exp (R / 2)
                  = (3 / 2) * R * a * (Real.exp (R / 2) * Real.exp (R / 2)) := by ring
              _ = (3 / 2) * R * Real.exp R * a := by rw [hexp2]; ring
          rw [h_rhs] at hm
          dsimp [c2]
          have hRea : 0 < R * Real.exp R * a := by positivity
          linarith only [hm, hRea,
            (by ring : (3 / 2) * R * Real.exp R * a = (3 / 2) * (R * Real.exp R * a)),
            (by ring : 2 * R * Real.exp R * a = 2 * (R * Real.exp R * a))]
        have h2 : ((‖Δ‖ * Real.exp (R / 2) : ℝ) : ℂ) • Qb ≤ ((c2 * a : ℝ) : ℂ) • Qb :=
          loewner_scalar_mono hQb.posSemidef h_le_c2
        exact le_trans h1 h2
      have hM1_Qb_low : ((1 - c2 * a : ℝ) : ℂ) • Qb ≤ M1 := by
        have h1 : M1 = Qb + Δ := by dsimp [Δ]; abel
        rw [h1]
        have h2 : ((- (c2 * a) : ℝ) : ℂ) • Qb ≤ Δ := by
          have hneg : ((- (c2 * a) : ℝ) : ℂ) • Qb ≤ ((-‖Δ‖ : ℝ) : ℂ) • 1 := by
            rw [Matrix.le_iff]
            have heq : ((-‖Δ‖ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
                ((- (c2 * a) : ℝ) : ℂ) • Qb =
                ((c2 * a : ℝ) : ℂ) • Qb - ((‖Δ‖ : ℝ) : ℂ) • 1 := by
              ext i j; simp; ring
            rw [heq]
            exact Matrix.le_iff.mp h_norm_Qb
          exact le_trans hneg hΔ_bd.1
        have h3 := add_le_add_right h2 Qb
        have h4 : Qb + ((- (c2 * a) : ℝ) : ℂ) • Qb = ((1 - c2 * a : ℝ) : ℂ) • Qb := by
          ext i j; simp [sub_mul, one_mul]; ring
        rwa [h4] at h3
      have hM1_Qb_high : M1 ≤ ((1 + c2 * a : ℝ) : ℂ) • Qb := by
        have h1 : M1 = Qb + Δ := by dsimp [Δ]; abel
        rw [h1]
        have h2 : Δ ≤ ((c2 * a : ℝ) : ℂ) • Qb := le_trans hΔ_bd.2 h_norm_Qb
        have h3 := add_le_add_right h2 Qb
        have h4 : Qb + ((c2 * a : ℝ) : ℂ) • Qb = ((1 + c2 * a : ℝ) : ℂ) • Qb := by
          ext i j; simp [add_mul, one_mul]
        rwa [h4] at h3
      have hW1_bK_norm : ‖W1 - (b : ℂ) • K‖ ≤ 4 * R * Real.exp R * a := by
        have h_1mc : 0 < 1 - c2 * a := by linarith only [hc2a_half]
        have hl := loewner_heinz_log (posDef_smul_pos hQb h_1mc) hM1_pos hM1_Qb_low
        have hh := loewner_heinz_log hM1_pos (posDef_smul_pos hQb (by positivity)) hM1_Qb_high
        rw [matLog_smul_posDef hQb h_1mc, matLog_matExp hbK_herm] at hl
        rw [matLog_smul_posDef hQb (by positivity), matLog_matExp hbK_herm] at hh
        have hc_bound : 0 ≤ 2 * c2 * a := by positivity
        have hlog_low_le : -(2 * c2 * a) ≤ Real.log (1 - c2 * a) := by
          have hc2a_pos : 0 < c2 * a := by dsimp [c2]; positivity
          have habs_c2a : |-(c2 * a)| = c2 * a := by rw [abs_neg, abs_of_pos hc2a_pos]
          have habs : |- (c2 * a)| ≤ 1 / 2 := by rw [habs_c2a]; exact hc2a_half
          have hq_approx := abs_log_one_add_sub_quad_le habs
          rw [habs_c2a] at hq_approx
          have hc2a_nn : 0 ≤ c2 * a := hc2a_pos.le
          have h_cub : (c2 * a) ^ 3 ≤ (1 / 4) * (c2 * a) := by
            have hsq : (c2 * a) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hc2a_nn hc2a_half 2
            have hm := mul_le_mul_of_nonneg_right hsq hc2a_nn
            linarith only [hm, (by ring : (c2 * a) ^ 2 * (c2 * a) = (c2 * a) ^ 3),
              (by ring : (1 / 2 : ℝ) ^ 2 * (c2 * a) = (1 / 4) * (c2 * a))]
          have h1 := (abs_le.mp hq_approx).1
          have h_one_sub : 1 + -(c2 * a) = 1 - c2 * a := by ring
          rw [h_one_sub] at h1
          have halg : -(c2 * a) - (-(c2 * a)) ^ 2 / 2 = -(c2 * a) - (c2 * a) ^ 2 / 2 := by ring
          rw [halg] at h1
          have hsq_le : (c2 * a) ^ 2 ≤ (1 / 2) * (c2 * a) := by
            have hm := mul_le_mul_of_nonneg_right hc2a_half hc2a_nn
            linarith only [hm, (by ring : (c2 * a) * (c2 * a) = (c2 * a) ^ 2)]
          linarith only [h1, h_cub, hsq_le, hc2a_nn]
        have hlog_high_le : Real.log (1 + c2 * a) ≤ 2 * c2 * a := by
          have hpos : 0 < 1 + c2 * a := by positivity
          have h1 := Real.add_one_le_exp (Real.log (1 + c2 * a))
          rw [Real.exp_log hpos] at h1
          have hc2a_nn : 0 ≤ c2 * a := by positivity
          linarith only [h1, hc2a_nn]
        have h_sub_low : ((-(2 * c2 * a) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤
            W1 - (b : ℂ) • K := by
          have h1 : ((-(2 * c2 * a) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤
              (Real.log (1 - c2 * a) : ℂ) • 1 :=
            loewner_scalar_mono Matrix.PosDef.one.posSemidef hlog_low_le
          have h2 : (Real.log (1 - c2 * a) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤
              W1 - (b : ℂ) • K := by
            have h_sub := sub_le_sub_right hl ((b : ℂ) • K)
            rwa [add_sub_cancel_right] at h_sub
          exact le_trans h1 h2
        have h_sub_high : W1 - (b : ℂ) • K ≤
            ((2 * c2 * a : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          have h1 : W1 - (b : ℂ) • K ≤ (Real.log (1 + c2 * a) : ℂ) • 1 := by
            have h_sub := sub_le_sub_right hh ((b : ℂ) • K)
            rwa [add_sub_cancel_right] at h_sub
          have h2 : (Real.log (1 + c2 * a) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤
              ((2 * c2 * a : ℝ) : ℂ) • 1 :=
            loewner_scalar_mono Matrix.PosDef.one.posSemidef hlog_high_le
          exact le_trans h1 h2
        have hn := norm_le_of_smul_one_sandwich (hW1_herm.sub hbK_herm) hc_bound h_sub_low h_sub_high
        have heq : 2 * c2 * a = 4 * R * Real.exp R * a := by dsimp [c2]; ring
        rwa [heq] at hn
      -- Now apply Strang-splitting to `(a • H, θ • W1)`
      let U2 := (a : ℂ) • H
      let V2 := (θ : ℂ) • W1
      have hV2_herm : V2.IsHermitian := isHermitian_smul_real hW1_herm θ
      have hU2_norm : ‖U2‖ ≤ a * (R / 2) := by
        rw [norm_real_smul, abs_of_pos ha0]
        exact mul_le_mul_of_nonneg_left hH_norm ha0.le
      have hθ_small : θ ≤ 1 / (20 * (R + 2)) := by
        have hT_ge : s / a ≤ T := by dsimp [T]; linarith [div_pos hq hb0]
        have hθ_le : θ ≤ a / (s * δ) := by
          dsimp [θ]
          have hqb : q / b ≤ 1 / δ := by
            have hq1 : q ≤ 1 := by dsimp [q]; linarith only [hs0]
            exact le_trans (div_le_div_of_nonneg_right hq1 hb0.le)
              (one_div_le_one_div_of_le' hδ_pos hb_gt.le)
          calc
            (q / b) / T ≤ (1 / δ) / (s / a) :=
              div_le_div_both (by positivity) hqb (div_pos hs0 ha0) hT_ge
            _ = a / (s * δ) := by field_simp [hδ_pos.ne', hs0.ne', ha0.ne']
        have ha_le : a / (s * δ) ≤ δ' / (ms * δ) :=
          div_le_div_both hδ'_pos.le ha_tiny (mul_pos hms_pos hδ_pos)
            (mul_le_mul_of_nonneg_right (min_le_left s q) hδ_pos.le)
        have h_val : δ' / (ms * δ) = 1 / (20 * (R + 2) * Real.exp R) := by
          dsimp [δ']
          field_simp [hms_pos.ne', hδ_pos.ne', (by positivity : R + 2 ≠ 0), (Real.exp_pos R).ne']
        have hexp1 : 1 ≤ Real.exp R := Real.one_le_exp hR.le
        have h_exp_drop : 1 / (20 * (R + 2) * Real.exp R) ≤ 1 / (20 * (R + 2)) := by
          have hm := mul_le_mul_of_nonneg_left hexp1 (by positivity : 0 ≤ 20 * (R + 2))
          rw [mul_one] at hm
          exact one_div_le_one_div_of_le' (by positivity) hm
        exact le_trans hθ_le (le_trans ha_le (by rwa [h_val]))
      have hU2_tenth : ‖U2‖ ≤ 1 / 10 := by
        have halg0 : a * (R / 2) = (1 / 2) * (a * R) := by ring
        linarith only [hU2_norm, halg0, ha_R_half, (show 0 ≤ a * R by positivity)]
      have hV2_tenth : ‖V2‖ ≤ 1 / 10 := by
        rw [norm_real_smul, abs_of_pos hθ0]
        calc
          θ * ‖W1‖ ≤ (1 / (20 * (R + 2))) * R :=
            mul_le_mul hθ_small hW1_norm_R (norm_nonneg W1) (by positivity)
          _ ≤ (1 / (20 * (R + 2))) * (R + 2) :=
            mul_le_mul_of_nonneg_left (by linarith only [hR]) (by positivity)
          _ = 1 / 20 := by field_simp [(by positivity : R + 2 ≠ 0)]
          _ ≤ 1 / 10 := by norm_num
      have h_strang2 := norm_strang_matLog_sub_le haH_herm hV2_herm hU2_tenth hV2_tenth
      have hU2_half : ((1 / 2 : ℝ) : ℂ) • U2 = ((a / 2 : ℝ) : ℂ) • H := by
        dsimp [U2]; rw [smul_smul]; exact congrArg (· • H) (by ring)
      have h_lhs2 :
          matExp (((1 / 2 : ℝ) : ℂ) • U2) * matExp V2 * matExp (((1 / 2 : ℝ) : ℂ) • U2) =
            opGeomMean Pa Qb θ := by
        rw [hGM_eq]
        dsimp only [E_ph, V2]
        rw [hU2_half]
      rw [h_lhs2] at h_strang2
      have hTa : T * a = s + q * a / b := by
        dsimp [T]; field_simp [ha0.ne', hb0.ne']
      have h_decomp2 :
          (T : ℂ) • matLog (opGeomMean Pa Qb θ) - ((s : ℂ) • H + (q : ℂ) • K) =
            (T : ℂ) • (matLog (opGeomMean Pa Qb θ) - (U2 + V2)) +
            ((q * a / b : ℝ) : ℂ) • H +
            ((q / b : ℝ) : ℂ) • (W1 - (b : ℂ) • K) :=
        matrix_decomp_region2 (matLog (opGeomMean Pa Qb θ)) H K W1 hb0.ne' hTa hTθ
      rw [h_decomp2]
      have hq1 : q ≤ 1 := by dsimp [q]; linarith only [hs0]
      have ha_le_ab : a ≤ (a * b) / δ := by
        rw [le_div_iff₀ hδ_pos]
        exact mul_le_mul_of_nonneg_left hb_gt.le ha0.le
      have h_t1 : ‖(T : ℂ) • (matLog (opGeomMean Pa Qb θ) - (U2 + V2))‖ ≤
          (430 * R ^ 2 * (R + 2) / (δ ^ 2)) * (a * b) := by
        rw [norm_real_smul, abs_of_pos hT]
        have hsum_U2V2 : ‖U2‖ + ‖V2‖ ≤ R + 2 := by
          linarith only [hU2_tenth, hV2_tenth, hR]
        have hV2_bd : ‖V2‖ ≤ θ * R := by
          rw [norm_real_smul, abs_of_pos hθ0]
          exact mul_le_mul_of_nonneg_left hW1_norm_R hθ0.le
        have h_st : 430 * ‖U2‖ * ‖V2‖ * (‖U2‖ + ‖V2‖) ≤
            430 * R ^ 2 * (R + 2) * θ * a := by
          have hUV : ‖U2‖ * ‖V2‖ ≤ (a * (R / 2)) * (θ * R) :=
            mul_le_mul hU2_norm hV2_bd (norm_nonneg V2) (by positivity)
          have hm := mul_le_mul hUV hsum_U2V2 (add_nonneg (norm_nonneg U2) (norm_nonneg V2))
            (by positivity)
          have h430 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 430)
          have halg1 : 430 * (‖U2‖ * ‖V2‖ * (‖U2‖ + ‖V2‖)) =
              430 * ‖U2‖ * ‖V2‖ * (‖U2‖ + ‖V2‖) := by ring
          have halg2 : 430 * ((a * (R / 2)) * (θ * R) * (R + 2)) =
              215 * (R ^ 2 * (R + 2) * θ * a) := by ring
          rw [halg1, halg2] at h430
          have hpos_term : 0 ≤ R ^ 2 * (R + 2) * θ * a := by positivity
          have halg3 : 430 * R ^ 2 * (R + 2) * θ * a = 430 * (R ^ 2 * (R + 2) * θ * a) := by ring
          rw [halg3]
          linarith only [h430, hpos_term]
        have hqb_le : q / b ≤ 1 / δ :=
          le_trans (div_le_div_of_nonneg_right hq1 hb0.le)
            (one_div_le_one_div_of_le' hδ_pos hb_gt.le)
        calc
          T * ‖matLog (opGeomMean Pa Qb θ) - (U2 + V2)‖
              ≤ T * (430 * R ^ 2 * (R + 2) * θ * a) :=
                mul_le_mul_of_nonneg_left (le_trans h_strang2 h_st) hT.le
          _ = (T * θ) * (430 * R ^ 2 * (R + 2) * a) := by ring
          _ ≤ (1 / δ) * (430 * R ^ 2 * (R + 2) * ((a * b) / δ)) := by
                rw [hTθ]
                exact mul_le_mul hqb_le
                  (mul_le_mul_of_nonneg_left ha_le_ab (by positivity))
                  (by positivity) (by positivity)
          _ = (430 * R ^ 2 * (R + 2) / (δ ^ 2)) * (a * b) := by ring
      have h_t2 : ‖((q * a / b : ℝ) : ℂ) • H‖ ≤ ((R / 2) / (δ ^ 2)) * (a * b) := by
        rw [norm_real_smul, abs_of_pos (div_pos (mul_pos hq ha0) hb0)]
        have hqb_le : q / b ≤ 1 / δ :=
          le_trans (div_le_div_of_nonneg_right hq1 hb0.le)
            (one_div_le_one_div_of_le' hδ_pos hb_gt.le)
        calc
          (q * a / b) * ‖H‖ = (q / b) * a * ‖H‖ := by ring
          _ ≤ ((1 / δ) * ((a * b) / δ)) * (R / 2) :=
            mul_le_mul (mul_le_mul hqb_le ha_le_ab ha0.le (by positivity))
              hH_norm (norm_nonneg H) (by positivity)
          _ = ((R / 2) / (δ ^ 2)) * (a * b) := by ring
      have h_t3 : ‖((q / b : ℝ) : ℂ) • (W1 - (b : ℂ) • K)‖ ≤
          (4 * R * Real.exp R / (δ ^ 2)) * (a * b) := by
        rw [norm_real_smul, abs_of_pos (div_pos hq hb0)]
        have hqb_le : q / b ≤ 1 / δ :=
          le_trans (div_le_div_of_nonneg_right hq1 hb0.le)
            (one_div_le_one_div_of_le' hδ_pos hb_gt.le)
        calc
          (q / b) * ‖W1 - (b : ℂ) • K‖
              ≤ (1 / δ) * (4 * R * Real.exp R * ((a * b) / δ)) :=
                mul_le_mul hqb_le
                  (le_trans hW1_bK_norm (mul_le_mul_of_nonneg_left ha_le_ab (by positivity)))
                  (norm_nonneg _) (by positivity)
          _ = (4 * R * Real.exp R / (δ ^ 2)) * (a * b) := by ring
      have h_tri1 := norm_add_le
        ((T : ℂ) • (matLog (opGeomMean Pa Qb θ) - (U2 + V2)) + ((q * a / b : ℝ) : ℂ) • H)
        (((q / b : ℝ) : ℂ) • (W1 - (b : ℂ) • K))
      have h_tri2 := norm_add_le
        ((T : ℂ) • (matLog (opGeomMean Pa Qb θ) - (U2 + V2)))
        (((q * a / b : ℝ) : ℂ) • H)
      have h_const_ge :
          (R / 2 + 4 * R * Real.exp R + 430 * R ^ 2 * (R + 2)) / (δ ^ 2) ≤
            geomMeanErrorConst R s := by
        unfold geomMeanErrorConst
        dsimp only [q] at *
        have h_extra1 : 0 ≤ 430 * R * (R + 1) ^ 2 + 108 * R ^ 3 := by positivity
        have h_extra2 : 0 ≤ (2 * R + 1) / (δ' * δ) := by positivity
        linarith only [h_extra1, h_extra2]
      have h_sum_t : (430 * R ^ 2 * (R + 2) / (δ ^ 2)) * (a * b) +
          ((R / 2) / (δ ^ 2)) * (a * b) + (4 * R * Real.exp R / (δ ^ 2)) * (a * b) =
          ((R / 2 + 4 * R * Real.exp R + 430 * R ^ 2 * (R + 2)) / (δ ^ 2)) * (a * b) := by
        ring
      have h_mul := mul_le_mul_of_nonneg_right h_const_ge (mul_pos ha.1 hb.1).le
      linarith only [h_tri1, h_tri2, h_t1, h_t2, h_t3, h_sum_t, h_mul]
    · -- Region 3: `a > δ'` and `b > δ` (`a ≤ b`), global `2 R` Loewner bound
      have ha_gt : δ' < a := lt_of_not_ge ha_tiny
      have hM1_rpow_low :
          (Real.exp (-θ * ((a + b) * (R / 2))) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤
            matRpow M1 θ := by
        have h1 := loewner_heinz_rpow hθ0.le hθ1.le
          (posDef_smul_pos Matrix.PosDef.one (Real.exp_pos _)).posSemidef hM1_low
        rw [matRpow_smul_one (Real.exp_pos _) θ, ← Real.exp_mul] at h1
        have hexp : -((a + b) * (R / 2)) * θ = -θ * ((a + b) * (R / 2)) := by ring
        rwa [hexp] at h1
      have hM1_rpow_high :
          matRpow M1 θ ≤
            (Real.exp (θ * ((a + b) * (R / 2))) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        have h1 := loewner_heinz_rpow hθ0.le hθ1.le hM1_pos.posSemidef hM1_high
        rw [matRpow_smul_one (Real.exp_pos _) θ, ← Real.exp_mul] at h1
        have hexp : ((a + b) * (R / 2)) * θ = θ * ((a + b) * (R / 2)) := by ring
        rwa [hexp] at h1
      have hGM_pos : (opGeomMean Pa Qb θ).PosDef := opGeomMean_posDef hPa hQb θ
      have hGM_low :
          (Real.exp (-((a + θ * (a + b)) * (R / 2))) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤
            opGeomMean Pa Qb θ := by
        unfold opGeomMean
        rw [hPa_half, hPa_nhalf]
        have h1 := hermitian_conj_mono hEph_pos.isHermitian hM1_rpow_low
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hEph_sq] at h1
        have h2 := loewner_smul_mono (Real.exp_pos (-θ * ((a + b) * (R / 2)))).le hPa_bd.1
        rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add] at h2
        have hexp : -θ * ((a + b) * (R / 2)) + -a * (R / 2) =
            -((a + θ * (a + b)) * (R / 2)) := by ring
        rw [hexp] at h2
        exact le_trans h2 h1
      have hGM_high :
          opGeomMean Pa Qb θ ≤
            (Real.exp ((a + θ * (a + b)) * (R / 2)) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        unfold opGeomMean
        rw [hPa_half, hPa_nhalf]
        have h1 := hermitian_conj_mono hEph_pos.isHermitian hM1_rpow_high
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hEph_sq] at h1
        have h2 := loewner_smul_mono (Real.exp_pos (θ * ((a + b) * (R / 2)))).le hPa_bd.2
        rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add] at h2
        have hexp : θ * ((a + b) * (R / 2)) + a * (R / 2) =
            (a + θ * (a + b)) * (R / 2) := by ring
        rw [hexp] at h2
        exact le_trans h1 h2
      have h_logGM_norm : ‖matLog (opGeomMean Pa Qb θ)‖ ≤ (a + θ * (a + b)) * (R / 2) := by
        have hl := loewner_heinz_log (posDef_smul_pos Matrix.PosDef.one (Real.exp_pos _))
          hGM_pos hGM_low
        have hh := loewner_heinz_log hGM_pos
          (posDef_smul_pos Matrix.PosDef.one (Real.exp_pos _)) hGM_high
        rw [matLog_smul_posDef Matrix.PosDef.one (Real.exp_pos _), Real.log_exp, hlog1, add_zero]
          at hl hh
        exact norm_le_of_smul_one_sandwich (matLog_isHermitian hGM_pos.isHermitian)
          (by positivity) hl hh
      have hT_scale_le3 : T * (a + θ * (a + b)) ≤ 3 := by
        have h_id : T * (a + θ * (a + b)) = 1 + 2 * q * (a / b) := by
          have : T * (a + θ * (a + b)) = T * a + (T * θ) * (a + b) := by ring
          rw [this, hTθ]
          dsimp [T, q]
          field_simp [ha.1.ne', hb.1.ne']
          ring
        rw [h_id]
        have hab1 : a / b ≤ 1 := (div_le_one hb.1).mpr hab
        have hq1 : q ≤ 1 := by dsimp [q]; linarith only [hs0]
        have hqab : q * (a / b) ≤ 1 :=
          le_trans (mul_le_of_le_one_right hq.le hab1) hq1
        linarith only [hqab]
      have hTlog_norm : ‖(T : ℂ) • matLog (opGeomMean Pa Qb θ)‖ ≤ (3 / 2) * R := by
        rw [norm_real_smul, abs_of_pos hT]
        calc
          T * ‖matLog (opGeomMean Pa Qb θ)‖ ≤ T * ((a + θ * (a + b)) * (R / 2)) :=
            mul_le_mul_of_nonneg_left h_logGM_norm hT.le
          _ = (T * (a + θ * (a + b))) * (R / 2) := by ring
          _ ≤ 3 * (R / 2) := mul_le_mul_of_nonneg_right hT_scale_le3 (by positivity)
          _ = (3 / 2) * R := by ring
      have h_lin_norm : ‖(s : ℂ) • H + (q : ℂ) • K‖ ≤ R / 2 := by
        have h1 := norm_add_le ((s : ℂ) • H) ((q : ℂ) • K)
        rw [norm_real_smul, norm_real_smul, abs_of_pos hs0, abs_of_pos hq] at h1
        have hsH : s * ‖H‖ ≤ s * (R / 2) := mul_le_mul_of_nonneg_left hH_norm hs0.le
        have hqK : q * ‖K‖ ≤ q * (R / 2) := mul_le_mul_of_nonneg_left hK_norm hq.le
        have hsq : s * (R / 2) + q * (R / 2) = R / 2 := by dsimp [q]; ring
        linarith only [h1, hsH, hqK, hsq]
      have h_tot_2R :
          ‖(T : ℂ) • matLog (opGeomMean Pa Qb θ) - ((s : ℂ) • H + (q : ℂ) • K)‖ ≤ 2 * R := by
        have htri := norm_sub_le ((T : ℂ) • matLog (opGeomMean Pa Qb θ)) ((s : ℂ) • H + (q : ℂ) • K)
        linarith only [htri, hTlog_norm, h_lin_norm]
      have hab_gt : δ' * δ ≤ a * b := mul_le_mul ha_gt.le hb_gt.le hδ_pos.le ha.1.le
      have h_const_ge : (2 * R + 1) / (δ' * δ) ≤ geomMeanErrorConst R s := by
        unfold geomMeanErrorConst
        dsimp only [q] at *
        have h_e1 : 0 ≤ 430 * R * (R + 1) ^ 2 + 108 * R ^ 3 := by positivity
        have h_e2 : 0 ≤ (R / 2 + 4 * R * Real.exp R + 430 * R ^ 2 * (R + 2)) / (δ ^ 2) := by
          positivity
        linarith only [h_e1, h_e2]
      calc
        ‖(T : ℂ) • matLog (opGeomMean Pa Qb θ) - ((s : ℂ) • H + (q : ℂ) • K)‖
            ≤ 2 * R + 1 := by linarith only [h_tot_2R]
        _ = ((2 * R + 1) / (δ' * δ)) * (δ' * δ) := by
              field_simp [hδ'_pos.ne', hδ_pos.ne']
        _ ≤ ((2 * R + 1) / (δ' * δ)) * (a * b) :=
              mul_le_mul_of_nonneg_left hab_gt (by positivity)
        _ ≤ geomMeanErrorConst R s * (a * b) :=
              mul_le_mul_of_nonneg_right h_const_ge (mul_pos ha.1 hb.1).le

/-- **Dimension-Free Lower Operator Geometric Mean Error Bound**:
For all dimensions `d`, `R > 0`, `0 < s < 1` (`q = 1 - s`), `a, b ∈ (0, 1]`,
`T = s / a + q / b`, `θ = (q / b) / T`, and all Hermitian `H, K ∈ Matrix (Fin d) (Fin d) ℂ` with
`‖H‖ ≤ R / 2` and `‖K‖ ≤ R / 2`,
`‖T log(e^(a H) #_θ e^(b K)) - (s H + q K)‖ ≤ geomMeanErrorConst R s * (a * b)`. -/
theorem opGeomMean_log_error_bound {d : ℕ}
    {R s a b : ℝ} (hR : 0 < R) (hs0 : 0 < s) (hs1 : s < 1)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1)
    {H K : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hH_norm : ‖H‖ ≤ R / 2) (hK_norm : ‖K‖ ≤ R / 2) :
    let q := 1 - s
    let T := s / a + q / b
    let θ := (q / b) / T
    ‖(T : ℂ) • matLog
        (opGeomMean (matExp ((a : ℂ) • H)) (matExp ((b : ℂ) • K)) θ) -
        ((s : ℂ) • H + (q : ℂ) • K)‖ ≤
      geomMeanErrorConst R s * (a * b) := by
  rcases le_total a b with hab | hba
  · exact opGeomMean_log_error_bound_le_case hR hs0 hs1 ha hb hab hH hK hH_norm hK_norm
  · -- Reduce `b ≤ a` to `a ≤ b` via Kubo-Ando symmetry `P #_θ Q = Q #_(1 - θ) P`
    intro q T θ
    have hq0 : 0 < 1 - s := sub_pos.mpr hs1
    have hq1 : 1 - s < 1 := by linarith
    have h_swapped := opGeomMean_log_error_bound_le_case hR hq0 hq1 hb ha hba hK hH hK_norm hH_norm
    dsimp only at h_swapped
    have h1ms : 1 - (1 - s) = s := by ring
    have hT_eq : (1 - s) / b + (1 - (1 - s)) / a = T := by
      rw [h1ms]; dsimp [T, q]; ring
    have hT_pos : 0 < T := add_pos (div_pos hs0 ha.1) (div_pos hq0 hb.1)
    have hθ_swap : ((1 - (1 - s)) / a) / ((1 - s) / b + (1 - (1 - s)) / a) = 1 - θ := by
      rw [hT_eq, h1ms]
      have h_num : s / a = T - q / b := by dsimp [T]; ring
      dsimp [θ]
      rw [h_num]
      field_simp [hT_pos.ne']
    have hPa : (matExp ((a : ℂ) • H)).PosDef := matExp_posDef (isHermitian_smul_real hH a)
    have hQb : (matExp ((b : ℂ) • K)).PosDef := matExp_posDef (isHermitian_smul_real hK b)
    have hGM_symm : opGeomMean (matExp ((b : ℂ) • K)) (matExp ((a : ℂ) • H)) (1 - θ) =
        opGeomMean (matExp ((a : ℂ) • H)) (matExp ((b : ℂ) • K)) θ :=
      (opGeomMean_symm hPa hQb θ).symm
    rw [hθ_swap, hT_eq, hGM_symm, h1ms, add_comm (((1 - s : ℝ) : ℂ) • K) ((s : ℂ) • H),
      geomMeanErrorConst_symm R s, mul_comm b a] at h_swapped
    exact h_swapped

/-- Log-Euclidean baseline trace `L_s(P, Q) = Tr(exp(s log P + (1 - s) log Q))`. -/
def logEuclideanTrace {d : ℕ} (s : ℝ) (P Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  realTrace (matExp ((s : ℂ) • matLog P + ((1 - s : ℝ) : ℂ) • matLog Q))

/-- Lower extreme geometric-mean trace `G_{s, a, b}(P, Q) = Tr((P^a #_θ Q^b)^T)`
with `T = s / a + (1 - s) / b` and `θ = ((1 - s) / b) / T`. -/
def lowerGeomMeanTrace {d : ℕ} (s a b : ℝ) (P Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  let q := 1 - s
  let T := s / a + q / b
  let θ := (q / b) / T
  realTrace (matRpow (opGeomMean (matRpow P a) (matRpow Q b) θ) T)

/-- Upper extreme sandwiched-power trace
`F_{s, a, b}(P, Q) = Tr((Q^((1 - s) / (2 z)) P^(s / z) Q^((1 - s) / (2 z)))^z)`
with `z = max(s / a, (1 - s) / b)`. -/
def upperSandwichedTrace {d : ℕ} (s a b : ℝ) (P Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  let q := 1 - s
  let z := max (s / a) (q / b)
  realTrace (matRpow
    (matRpow Q (q / (2 * z)) * matRpow P (s / z) * matRpow Q (q / (2 * z))) z)

/-- **Dimension-Free Asymmetric Product/Square Stability Sandwich Theorem**:
For every dimension `d ≥ 1`, `R > 0`, `0 < s < 1`, `a, b ∈ (0, 1]`, strictly positive matrices
`P, Q ∈ Matrix (Fin d) (Fin d) ℂ` satisfying `‖log P‖ ≤ R / 2` and `‖log Q‖ ≤ R / 2`, and any
functional value `ϕ_val` sandwiched between `lowerGeomMeanTrace s a b P Q` and
`upperSandwichedTrace s a b P Q`,
`-geomMeanErrorConst R s * (a * b) ≤ log ϕ_val - log(logEuclideanTrace s P Q) ≤ sandwichedErrorConst R s * min(a^2, b^2)`. -/
theorem dimension_free_asymmetric_product_stability {d : ℕ} (hd : 0 < d)
    {R s a b : ℝ} (hR : 0 < R) (hs0 : 0 < s) (hs1 : s < 1)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1)
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hP_norm : ‖matLog P‖ ≤ R / 2) (hQ_norm : ‖matLog Q‖ ≤ R / 2)
    {ϕ_val : ℝ}
    (h_low : lowerGeomMeanTrace s a b P Q ≤ ϕ_val)
    (h_high : ϕ_val ≤ upperSandwichedTrace s a b P Q) :
    -(geomMeanErrorConst R s * (a * b)) ≤
        Real.log ϕ_val - Real.log (logEuclideanTrace s P Q) ∧
      Real.log ϕ_val - Real.log (logEuclideanTrace s P Q) ≤
        sandwichedErrorConst R s * min (a ^ 2) (b ^ 2) := by
  let H := matLog P
  let K := matLog Q
  let q := 1 - s
  let T := s / a + q / b
  let θ := (q / b) / T
  let z := max (s / a) (q / b)
  have hH : H.IsHermitian := matLog_isHermitian hP.isHermitian
  have hK : K.IsHermitian := matLog_isHermitian hQ.isHermitian
  have hD_herm : ((s : ℂ) • H + (q : ℂ) • K).IsHermitian :=
    (isHermitian_smul_real hH s).add (isHermitian_smul_real hK q)
  have hPa_eq : matRpow P a = matExp ((a : ℂ) • H) := matRpow_eq_matExp_smul_matLog hP a
  have hQb_eq : matRpow Q b = matExp ((b : ℂ) • K) := matRpow_eq_matExp_smul_matLog hQ b
  have hGM_pos : (opGeomMean (matRpow P a) (matRpow Q b) θ).PosDef :=
    opGeomMean_posDef (matRpow_posDef hP a) (matRpow_posDef hQ b) θ
  have hGM_exp_pos :
      (opGeomMean (matExp ((a : ℂ) • H)) (matExp ((b : ℂ) • K)) θ).PosDef :=
    opGeomMean_posDef (matExp_posDef (isHermitian_smul_real hH a))
      (matExp_posDef (isHermitian_smul_real hK b)) θ
  let X_G := (T : ℂ) • matLog (opGeomMean (matExp ((a : ℂ) • H)) (matExp ((b : ℂ) • K)) θ)
  have hXG_herm : X_G.IsHermitian :=
    isHermitian_smul_real (matLog_isHermitian hGM_exp_pos.isHermitian) T
  have hG_eq : lowerGeomMeanTrace s a b P Q = realTrace (matExp X_G) := by
    unfold lowerGeomMeanTrace
    dsimp only
    rw [matRpow_eq_matExp_smul_matLog hGM_pos, hPa_eq, hQb_eq]
  have hQ_half_eq : matRpow Q (q / (2 * z)) = matExp (((q / (2 * z) : ℝ) : ℂ) • K) :=
    matRpow_eq_matExp_smul_matLog hQ _
  have hP_sz_eq : matRpow P (s / z) = matExp (((s / z : ℝ) : ℂ) • H) :=
    matRpow_eq_matExp_smul_matLog hP _
  have hSand_pos :
      (matRpow Q (q / (2 * z)) * matRpow P (s / z) * matRpow Q (q / (2 * z))).PosDef :=
    posDef_sandwich (matRpow_isHermitian hQ.posSemidef _) (matRpow_posDef hQ _).isUnit
      (matRpow_posDef hP _)
  have hEk_exp_pos : (matExp (((q / (2 * z) : ℝ) : ℂ) • K)).PosDef :=
    matExp_posDef (isHermitian_smul_real hK _)
  have hEh_exp_pos : (matExp (((s / z : ℝ) : ℂ) • H)).PosDef :=
    matExp_posDef (isHermitian_smul_real hH _)
  have hSand_exp_pos :
      (matExp (((q / (2 * z) : ℝ) : ℂ) • K) * matExp (((s / z : ℝ) : ℂ) • H) *
        matExp (((q / (2 * z) : ℝ) : ℂ) • K)).PosDef :=
    posDef_sandwich hEk_exp_pos.isHermitian hEk_exp_pos.isUnit hEh_exp_pos
  let X_F := (z : ℂ) • matLog
    (matExp (((q / (2 * z) : ℝ) : ℂ) • K) * matExp (((s / z : ℝ) : ℂ) • H) *
      matExp (((q / (2 * z) : ℝ) : ℂ) • K))
  have hXF_herm : X_F.IsHermitian :=
    isHermitian_smul_real (matLog_isHermitian hSand_exp_pos.isHermitian) z
  have hF_eq : upperSandwichedTrace s a b P Q = realTrace (matExp X_F) := by
    unfold upperSandwichedTrace
    dsimp only
    rw [matRpow_eq_matExp_smul_matLog hSand_pos, hQ_half_eq, hP_sz_eq]
  have hG_pos : 0 < lowerGeomMeanTrace s a b P Q := by
    rw [hG_eq]; exact realTrace_matExp_pos hd hXG_herm
  have hϕ_pos : 0 < ϕ_val := lt_of_lt_of_le hG_pos h_low
  have hlog_G_le : Real.log (lowerGeomMeanTrace s a b P Q) ≤ Real.log ϕ_val :=
    Real.log_le_log hG_pos h_low
  have hlog_F_ge : Real.log ϕ_val ≤ Real.log (upperSandwichedTrace s a b P Q) :=
    Real.log_le_log hϕ_pos h_high
  have hlip_G := abs_log_realTrace_matExp_sub_le hd hXG_herm hD_herm
  have hlip_F := abs_log_realTrace_matExp_sub_le hd hXF_herm hD_herm
  have herr_G := opGeomMean_log_error_bound hR hs0 hs1 ha hb hH hK hP_norm hQ_norm
  have herr_F := sandwiched_log_error_bound hR hs0 hs1 ha hb hH hK hP_norm hQ_norm
  rw [← hG_eq] at hlip_G
  rw [← hF_eq] at hlip_F
  change |Real.log (lowerGeomMeanTrace s a b P Q) - Real.log (logEuclideanTrace s P Q)| ≤
    ‖X_G - ((s : ℂ) • H + (q : ℂ) • K)‖ at hlip_G
  change |Real.log (upperSandwichedTrace s a b P Q) - Real.log (logEuclideanTrace s P Q)| ≤
    ‖X_F - ((s : ℂ) • H + (q : ℂ) • K)‖ at hlip_F
  change ‖X_G - ((s : ℂ) • H + (q : ℂ) • K)‖ ≤ geomMeanErrorConst R s * (a * b) at herr_G
  change ‖X_F - ((s : ℂ) • H + (q : ℂ) • K)‖ ≤ sandwichedErrorConst R s * min (a ^ 2) (b ^ 2)
    at herr_F
  have hG_sub : -(geomMeanErrorConst R s * (a * b)) ≤
      Real.log (lowerGeomMeanTrace s a b P Q) - Real.log (logEuclideanTrace s P Q) :=
    (abs_le.mp (le_trans hlip_G herr_G)).1
  have hF_sub : Real.log (upperSandwichedTrace s a b P Q) - Real.log (logEuclideanTrace s P Q) ≤
      sandwichedErrorConst R s * min (a ^ 2) (b ^ 2) :=
    (abs_le.mp (le_trans hlip_F herr_F)).2
  exact ⟨by linarith, by linarith⟩

/-! ## Part 2: Noncommuting Pauli Qubit Hyperbolic Closed Forms and Sharp Fourth-Order Limits -/

/-- Pauli matrix `Z = diag(1, -1)` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, -1]

/-- Pauli matrix `X = ![![0, 1], ![1, 0]]` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 1; 1, 0]

/-- Noncommuting Pauli qubit positive-definite input `P(ε) = exp(ε Z)`. -/
def pauliP (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  matExp ((ε : ℂ) • pauliZ)

/-- Noncommuting Pauli qubit positive-definite input `Q(ε) = exp(ε X)`. -/
def pauliQ (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  matExp ((ε : ℂ) • pauliX)

/-- Inverse hyperbolic cosine `arcosh y = log(y + √(y^2 - 1))` on `[1, ∞)`. -/
def arcosh (y : ℝ) : ℝ :=
  Real.log (y + Real.sqrt (y ^ 2 - 1))

lemma arcosh_nonneg {y : ℝ} (hy : 1 ≤ y) : 0 ≤ arcosh y :=
  Real.log_nonneg (by linarith [Real.sqrt_nonneg (y ^ 2 - 1)])

lemma arcosh_pos {y : ℝ} (hy : 1 < y) : 0 < arcosh y := by
  unfold arcosh
  have hsq : 0 < Real.sqrt (y ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  exact Real.log_pos (by linarith)

@[simp]
lemma arcosh_one : arcosh 1 = 0 := by
  simp [arcosh]

lemma cosh_arcosh {y : ℝ} (hy : 1 ≤ y) : Real.cosh (arcosh y) = y := by
  unfold arcosh
  let s := Real.sqrt (y ^ 2 - 1)
  have hs_sq : s ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hys_pos : 0 < y + s := by dsimp [s]; linarith [Real.sqrt_nonneg (y ^ 2 - 1)]
  have h_inv : (y + s)⁻¹ = y - s := by
    have hmul : (y + s) * (y - s) = 1 := by nlinarith
    exact inv_eq_of_mul_eq_one_right hmul
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hys_pos]
  change (y + s + (y + s)⁻¹) / 2 = y
  rw [h_inv]
  ring

lemma arcosh_le_of_cosh_le {y r : ℝ} (hy : 1 ≤ y) (hr : 0 ≤ r) (h_le : y ≤ Real.cosh r) :
    arcosh y ≤ r := by
  unfold arcosh
  have h_mono_sqrt : Real.sqrt (y ^ 2 - 1) ≤ Real.sqrt ((Real.cosh r) ^ 2 - 1) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h_sinh : Real.sqrt ((Real.cosh r) ^ 2 - 1) = Real.sinh r := by
    have h1 : (Real.cosh r) ^ 2 - 1 = (Real.sinh r) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq r]
    have h_sinh_nn : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr hr
    rw [h1, Real.sqrt_sq h_sinh_nn]
  rw [h_sinh] at h_mono_sqrt
  have h_sum : y + Real.sqrt (y ^ 2 - 1) ≤ Real.exp r := by
    linarith [Real.cosh_add_sinh r]
  have h_pos : 0 < y + Real.sqrt (y ^ 2 - 1) := by linarith [Real.sqrt_nonneg (y ^ 2 - 1)]
  have h_log := Real.log_le_log h_pos h_sum
  rwa [Real.log_exp] at h_log

lemma pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]

lemma pauliX_isHermitian : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

lemma pauliZ_trace : pauliZ.trace = 0 := by
  simp [pauliZ, Matrix.trace_fin_two]

lemma pauliX_trace : pauliX.trace = 0 := by
  simp [pauliX, Matrix.trace_fin_two]

lemma pauliZX_trace : (pauliZ * pauliX).trace = 0 := by
  simp [pauliZ, pauliX, Matrix.trace_fin_two]

lemma pauli_lin_sq (u v : ℝ) :
    ((u : ℂ) • pauliZ + (v : ℂ) • pauliX) * ((u : ℂ) • pauliZ + (v : ℂ) • pauliX) =
      ((u ^ 2 + v ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- Matrix exponential of a traceless Hermitian involution `S ∈ Matrix (Fin 2) (Fin 2) ℂ`
(`S^2 = I_2`, `Tr S = 0`): `exp(r S) = cosh r • I_2 + sinh r • S`, `Tr(exp(r S)) = 2 cosh r`,
and `det(exp(r S)) = 1`. -/
lemma matExp_smul_traceless_involution {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS_herm : S.IsHermitian) (hS_sq : S * S = 1) (hS_tr : S.trace = 0) (r : ℝ) :
    matExp ((r : ℂ) • S) =
      (Real.cosh r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sinh r : ℂ) • S ∧
    realTrace (matExp ((r : ℂ) • S)) = 2 * Real.cosh r ∧
    (matExp ((r : ℂ) • S)).det = 1 := by
  have h_eigs_pm1 : ∀ i : Fin 2,
      hS_herm.eigenvalues i = 1 ∨ hS_herm.eigenvalues i = -1 := by
    intro i
    have hmul : hS_herm.cfc (fun x => x * x - 1) = 0 := by
      have hsub : hS_herm.cfc (fun x => x * x - 1) =
          hS_herm.cfc (fun x => x) * hS_herm.cfc (fun x => x) +
            ((-1 : ℝ) : ℂ) • hS_herm.cfc (fun _ => 1) := by
        rw [hermitian_cfc_mul, hermitian_cfc_smul, hermitian_cfc_add]
        refine hermitian_cfc_congr hS_herm fun j => by ring
      rw [hsub, hermitian_cfc_id, hermitian_cfc_one, hS_sq]
      simp
    let U : Matrix (Fin 2) (Fin 2) ℂ := hS_herm.eigenvectorUnitary
    let D := diagonal (RCLike.ofReal (K := ℂ) ∘ (fun x => x * x - 1) ∘ hS_herm.eigenvalues)
    have hUDU : U * D * star U = 0 := by
      simpa [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, U, D] using hmul
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hS_herm.eigenvectorUnitary
    have hD : D = 0 := by
      calc
        D = (star U * U) * D * (star U * U) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
        _ = star U * (U * D * star U) * U := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hUDU, Matrix.mul_zero, Matrix.zero_mul]
    have hi := congrFun (congrFun hD i) i
    simp only [D, Matrix.diagonal_apply_eq, Function.comp_apply, Matrix.zero_apply,
      RCLike.ofReal_eq_zero] at hi
    have hfac : (hS_herm.eigenvalues i - 1) * (hS_herm.eigenvalues i + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hrS_cfc : (r : ℂ) • S = cfc (fun x : ℝ => r * x) S := by
    rw [hS_herm.cfc_eq, ← hermitian_cfc_smul, hermitian_cfc_id]
  have hrS_herm : ((r : ℂ) • S).IsHermitian := isHermitian_smul_real hS_herm r
  have hE_cfc : matExp ((r : ℂ) • S) = hS_herm.cfc (fun x => Real.exp (r * x)) := by
    calc
      matExp ((r : ℂ) • S) = cfc Real.exp ((r : ℂ) • S) := by
        rw [matExp_eq_hermitian_cfc hrS_herm, ← hrS_herm.cfc_eq]
      _ = hS_herm.cfc (Real.exp ∘ (fun x : ℝ => r * x)) := by
        rw [hrS_cfc, hermitian_cfc_comp hS_herm, hS_herm.cfc_eq]
      _ = hS_herm.cfc (fun x => Real.exp (r * x)) := rfl
  have h_form : matExp ((r : ℂ) • S) =
      (Real.cosh r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sinh r : ℂ) • S := by
    have hrhs : (Real.cosh r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sinh r : ℂ) • S =
        hS_herm.cfc (fun x => Real.cosh r * 1 + Real.sinh r * x) := by
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = hS_herm.cfc (fun _ => 1) :=
        (hermitian_cfc_one hS_herm).symm
      have hid : S = hS_herm.cfc (fun x => x) := (hermitian_cfc_id hS_herm).symm
      calc
        (Real.cosh r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sinh r : ℂ) • S
            = (Real.cosh r : ℂ) • hS_herm.cfc (fun _ => 1) +
                (Real.sinh r : ℂ) • hS_herm.cfc (fun x => x) :=
              congrArg₂ (· + ·) (congrArg ((Real.cosh r : ℂ) • ·) h1)
                (congrArg ((Real.sinh r : ℂ) • ·) hid)
        _ = hS_herm.cfc (fun x => Real.cosh r * 1 + Real.sinh r * x) := by
              rw [hermitian_cfc_smul, hermitian_cfc_smul, hermitian_cfc_add]
    rw [hE_cfc, hrhs]
    refine hermitian_cfc_congr hS_herm fun i => ?_
    rcases h_eigs_pm1 i with h1 | hm1
    · simp only [h1, mul_one, Real.cosh_add_sinh]
    · simp only [hm1, mul_one, mul_neg, ← sub_eq_add_neg, Real.cosh_sub_sinh]
  have h_tr : realTrace (matExp ((r : ℂ) • S)) = 2 * Real.cosh r := by
    have htrS : realTrace S = 0 := by simp only [realTrace, hS_tr, Complex.zero_re]
    rw [h_form, realTrace_add, realTrace_real_smul, realTrace_real_smul, realTrace_one_fin_two,
      htrS]
    ring
  have h_sum_eigs : hS_herm.eigenvalues 0 + hS_herm.eigenvalues 1 = 0 := by
    have h1 := realTrace_hermitian_cfc hS_herm (fun x => x)
    rw [hermitian_cfc_id, Fin.sum_univ_two] at h1
    unfold realTrace at h1
    rw [hS_tr, Complex.zero_re] at h1
    exact h1.symm
  have h_det : (matExp ((r : ℂ) • S)).det = 1 := by
    rw [hE_cfc, det_hermitian_cfc, Fin.prod_univ_two, ← Complex.ofReal_mul, ← Real.exp_add]
    have hexp : r * hS_herm.eigenvalues 0 + r * hS_herm.eigenvalues 1 = 0 := by
      calc
        r * hS_herm.eigenvalues 0 + r * hS_herm.eigenvalues 1
            = r * (hS_herm.eigenvalues 0 + hS_herm.eigenvalues 1) := by ring
        _ = 0 := by rw [h_sum_eigs, mul_zero]
    rw [hexp, Real.exp_zero, Complex.ofReal_one]
  exact ⟨h_form, h_tr, h_det⟩

lemma pauliP_closed_form (t : ℝ) :
    matExp ((t : ℂ) • pauliZ) =
      (Real.cosh t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sinh t : ℂ) • pauliZ ∧
    (matExp ((t : ℂ) • pauliZ)).det = 1 := by
  have hsq : pauliZ * pauliZ = 1 := by
    simpa using pauli_lin_sq 1 0
  obtain ⟨h1, _, h3⟩ := matExp_smul_traceless_involution pauliZ_isHermitian hsq pauliZ_trace t
  exact ⟨h1, h3⟩

lemma pauliQ_closed_form (t : ℝ) :
    matExp ((t : ℂ) • pauliX) =
      (Real.cosh t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sinh t : ℂ) • pauliX ∧
    (matExp ((t : ℂ) • pauliX)).det = 1 := by
  have hsq : pauliX * pauliX = 1 := by
    simpa using pauli_lin_sq 0 1
  obtain ⟨h1, _, h3⟩ := matExp_smul_traceless_involution pauliX_isHermitian hsq pauliX_trace t
  exact ⟨h1, h3⟩

/-- **Hyperbolic Closed Form for the Pauli Log-Euclidean Baseline `L(ε)`**:
For all `s, ε ∈ ℝ` (`q = 1 - s`),
`Tr(exp(s ε Z + q ε X)) = 2 cosh(ε √(s^2 + q^2))` and
`logEuclideanTrace s (pauliP ε) (pauliQ ε) = 2 cosh(ε √(s^2 + (1 - s)^2))`. -/
theorem pauli_logEuclidean_closed_form (s ε : ℝ) :
    realTrace (matExp (((s * ε : ℝ) : ℂ) • pauliZ + (((1 - s) * ε : ℝ) : ℂ) • pauliX)) =
      2 * Real.cosh (ε * Real.sqrt (s ^ 2 + (1 - s) ^ 2)) ∧
    logEuclideanTrace s (pauliP ε) (pauliQ ε) =
      2 * Real.cosh (ε * Real.sqrt (s ^ 2 + (1 - s) ^ 2)) := by
  let u := s * ε
  let v := (1 - s) * ε
  let r := Real.sqrt (u ^ 2 + v ^ 2)
  have hr_eq : r = |ε| * Real.sqrt (s ^ 2 + (1 - s) ^ 2) := by
    dsimp [r, u, v]
    have h1 : (s * ε) ^ 2 + ((1 - s) * ε) ^ 2 = ε ^ 2 * (s ^ 2 + (1 - s) ^ 2) := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq_eq_abs]
  have hcosh_r : Real.cosh r = Real.cosh (ε * Real.sqrt (s ^ 2 + (1 - s) ^ 2)) := by
    rw [hr_eq]
    rcases le_or_gt 0 ε with hε0 | hε_neg
    · rw [abs_of_nonneg hε0]
    · rw [abs_of_neg hε_neg, neg_mul, Real.cosh_neg]
  have h_tr_lin :
      realTrace (matExp ((u : ℂ) • pauliZ + (v : ℂ) • pauliX)) = 2 * Real.cosh r := by
    by_cases hr0 : r = 0
    · have hu0 : u = 0 := by
        have hsq0 : u ^ 2 + v ^ 2 = 0 := by
          by_contra hne
          have hpos : 0 < u ^ 2 + v ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
          exact (Real.sqrt_pos.mpr hpos).ne' hr0
        nlinarith [sq_nonneg u, sq_nonneg v]
      have hv0 : v = 0 := by
        have hsq0 : u ^ 2 + v ^ 2 = 0 := by
          by_contra hne
          have hpos : 0 < u ^ 2 + v ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
          exact (Real.sqrt_pos.mpr hpos).ne' hr0
        nlinarith [sq_nonneg u, sq_nonneg v]
      rw [hr0, Real.cosh_zero, mul_one, hu0, hv0]
      simp [matExp, realTrace]
    · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      let S : Matrix (Fin 2) (Fin 2) ℂ :=
        ((u / r : ℝ) : ℂ) • pauliZ + ((v / r : ℝ) : ℂ) • pauliX
      have hS_herm : S.IsHermitian :=
        (isHermitian_smul_real pauliZ_isHermitian _).add
          (isHermitian_smul_real pauliX_isHermitian _)
      have hS_sq : S * S = 1 := by
        have h1 : (u / r) ^ 2 + (v / r) ^ 2 = 1 := by
          have hr2 : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
          field_simp [hr_pos.ne']
          linarith
        calc
          S * S = (((u / r) ^ 2 + (v / r) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
            pauli_lin_sq (u / r) (v / r)
          _ = 1 := by rw [h1, Complex.ofReal_one, one_smul]
      have hS_tr : S.trace = 0 := by
        change (((u / r : ℝ) : ℂ) • pauliZ + ((v / r : ℝ) : ℂ) • pauliX).trace = 0
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, pauliZ_trace, pauliX_trace,
          smul_zero, smul_zero, add_zero]
      have hrS : (r : ℂ) • S = (u : ℂ) • pauliZ + (v : ℂ) • pauliX := by
        change (r : ℂ) • (((u / r : ℝ) : ℂ) • pauliZ + ((v / r : ℝ) : ℂ) • pauliX) = _
        rw [smul_add, smul_smul, smul_smul]
        have hu_eq : (r : ℂ) * ((u / r : ℝ) : ℂ) = (u : ℂ) := by
          push_cast; field_simp [hr_pos.ne']
        have hv_eq : (r : ℂ) * ((v / r : ℝ) : ℂ) = (v : ℂ) := by
          push_cast; field_simp [hr_pos.ne']
        rw [hu_eq, hv_eq]
      rw [← hrS]
      exact (matExp_smul_traceless_involution hS_herm hS_sq hS_tr r).2.1
  rw [hcosh_r] at h_tr_lin
  refine ⟨h_tr_lin, ?_⟩
  unfold logEuclideanTrace pauliP pauliQ
  have hεZ_herm : ((ε : ℂ) • pauliZ).IsHermitian := isHermitian_smul_real pauliZ_isHermitian ε
  have hεX_herm : ((ε : ℂ) • pauliX).IsHermitian := isHermitian_smul_real pauliX_isHermitian ε
  rw [matLog_matExp hεZ_herm, matLog_matExp hεX_herm, smul_smul, smul_smul]
  have hs1 : (s : ℂ) * (ε : ℂ) = ((s * ε : ℝ) : ℂ) := by norm_cast
  have hq1 : ((1 - s : ℝ) : ℂ) * (ε : ℂ) = (((1 - s) * ε : ℝ) : ℂ) := by norm_cast
  rw [hs1, hq1]
  exact h_tr_lin

/-- **Determinant-1 `2 × 2` Positive-Definite Hyperbolic Spectral Interpolation Lemma**:
If `W ≻ 0` in `Matrix (Fin 2) (Fin 2) ℂ` has `det W = 1` and `Tr W = 2 cosh r` (`r ≥ 0`), then:
1. For all `α ∈ ℝ`, `Tr(W^α) = 2 cosh(α r)`;
2. When `r > 0`, for all `α ∈ ℝ`,
   `W^α = (sinh((1 - α) r) / sinh r) • I_2 + (sinh(α r) / sinh r) • W`. -/
lemma det_one_posDef_two_matRpow {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.PosDef)
    (hdet : W.det = 1) {r : ℝ} (_hr : 0 ≤ r) (htr : realTrace W = 2 * Real.cosh r) :
    (∀ α : ℝ, realTrace (matRpow W α) = 2 * Real.cosh (α * r)) ∧
    (0 < r → ∀ α : ℝ,
      matRpow W α =
        ((Real.sinh ((1 - α) * r) / Real.sinh r : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((Real.sinh (α * r) / Real.sinh r : ℝ) : ℂ) • W) := by
  let e₀ := hW.isHermitian.eigenvalues 0
  let e₁ := hW.isHermitian.eigenvalues 1
  have h_sum : e₀ + e₁ = Real.exp r + Real.exp (-r) := by
    have h1 := realTrace_hermitian_cfc hW.isHermitian (fun x => x)
    rw [hermitian_cfc_id, Fin.sum_univ_two, htr, Real.cosh_eq] at h1
    dsimp [e₀, e₁]
    linarith
  have h_prod : e₀ * e₁ = 1 := by
    have h1 := (posDef_det_eq_ofReal_re_and_pos hW).1
    rw [hdet, Complex.one_re, Fin.prod_univ_two] at h1
    exact h1.symm
  have h_eigs_exp : (e₀ = Real.exp r ∧ e₁ = Real.exp (-r)) ∨
      (e₀ = Real.exp (-r) ∧ e₁ = Real.exp r) := by
    have hfac : (e₀ - Real.exp r) * (e₀ - Real.exp (-r)) = 0 := by
      have hexp_prod : Real.exp r * Real.exp (-r) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        (e₀ - Real.exp r) * (e₀ - Real.exp (-r))
            = e₀ ^ 2 - (Real.exp r + Real.exp (-r)) * e₀ + Real.exp r * Real.exp (-r) := by ring
        _ = e₀ ^ 2 - (e₀ + e₁) * e₀ + 1 := by rw [← h_sum, hexp_prod]
        _ = 1 - e₀ * e₁ := by ring
        _ = 0 := by rw [h_prod, sub_self]
    rcases mul_eq_zero.mp hfac with he0 | he0
    · have h0 : e₀ = Real.exp r := sub_eq_zero.mp he0
      exact Or.inl ⟨h0, by linarith⟩
    · have h0 : e₀ = Real.exp (-r) := sub_eq_zero.mp he0
      exact Or.inr ⟨h0, by linarith⟩
  constructor
  · intro α
    rw [matRpow_eq_hermitian_cfc hW.posSemidef, realTrace_hermitian_cfc, Fin.sum_univ_two]
    change e₀ ^ α + e₁ ^ α = 2 * Real.cosh (α * r)
    rcases h_eigs_exp with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1, ← Real.exp_mul, ← Real.exp_mul, Real.cosh_eq]
      have p1 : r * α = α * r := mul_comm r α
      have p2 : -r * α = -(α * r) := by ring
      rw [p1, p2]; ring
    · rw [h0, h1, ← Real.exp_mul, ← Real.exp_mul, Real.cosh_eq]
      have p1 : r * α = α * r := mul_comm r α
      have p2 : -r * α = -(α * r) := by ring
      rw [p1, p2]; ring
  · intro hr_pos α
    have hsinh_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr_pos
    have h_rhs_cfc :
        ((Real.sinh ((1 - α) * r) / Real.sinh r : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((Real.sinh (α * r) / Real.sinh r : ℝ) : ℂ) • W =
        hW.isHermitian.cfc (fun x =>
          (Real.sinh ((1 - α) * r) / Real.sinh r) * 1 +
          (Real.sinh (α * r) / Real.sinh r) * x) := by
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = hW.isHermitian.cfc (fun _ => 1) :=
        (hermitian_cfc_one hW.isHermitian).symm
      have hid : W = hW.isHermitian.cfc (fun x => x) :=
        (hermitian_cfc_id hW.isHermitian).symm
      calc
        ((Real.sinh ((1 - α) * r) / Real.sinh r : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            ((Real.sinh (α * r) / Real.sinh r : ℝ) : ℂ) • W
            = ((Real.sinh ((1 - α) * r) / Real.sinh r : ℝ) : ℂ) • hW.isHermitian.cfc (fun _ => 1) +
                ((Real.sinh (α * r) / Real.sinh r : ℝ) : ℂ) • hW.isHermitian.cfc (fun x => x) :=
              congrArg₂ (· + ·)
                (congrArg (((Real.sinh ((1 - α) * r) / Real.sinh r : ℝ) : ℂ) • ·) h1)
                (congrArg (((Real.sinh (α * r) / Real.sinh r : ℝ) : ℂ) • ·) hid)
        _ = hW.isHermitian.cfc (fun x =>
              (Real.sinh ((1 - α) * r) / Real.sinh r) * 1 +
              (Real.sinh (α * r) / Real.sinh r) * x) := by
              rw [hermitian_cfc_smul, hermitian_cfc_smul, hermitian_cfc_add]
    rw [matRpow_eq_hermitian_cfc hW.posSemidef, h_rhs_cfc]
    have h_scalar_id : ∀ x : ℝ, (x = Real.exp r ∨ x = Real.exp (-r)) →
        x ^ α = (Real.sinh ((1 - α) * r) / Real.sinh r) * 1 +
          (Real.sinh (α * r) / Real.sinh r) * x := by
      intro x hx
      have hrhs_div : (Real.sinh ((1 - α) * r) / Real.sinh r) * 1 +
          (Real.sinh (α * r) / Real.sinh r) * x =
          (Real.sinh ((1 - α) * r) + Real.sinh (α * r) * x) / Real.sinh r := by ring
      rw [hrhs_div, eq_div_iff hsinh_pos.ne']
      have h_sub1 : Real.exp ((1 - α) * r) = Real.exp r * Real.exp (-(α * r)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h_sub2 : Real.exp (-((1 - α) * r)) = Real.exp (-r) * Real.exp (α * r) := by
        rw [← Real.exp_add]; congr 1; ring
      rcases hx with rfl | rfl
      · rw [← Real.exp_mul, show r * α = α * r from mul_comm r α]
        simp only [Real.sinh_eq]
        rw [h_sub1, h_sub2]
        ring
      · rw [← Real.exp_mul, show -r * α = -(α * r) by ring]
        simp only [Real.sinh_eq]
        rw [h_sub1, h_sub2]
        ring
    refine hermitian_cfc_congr hW.isHermitian fun i => ?_
    fin_cases i
    · refine h_scalar_id e₀ ?_
      rcases h_eigs_exp with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact Or.inl h0
      · exact Or.inr h0
    · refine h_scalar_id e₁ ?_
      rcases h_eigs_exp with ⟨_, h1⟩ | ⟨_, h1⟩
      · exact Or.inr h1
      · exact Or.inl h1

lemma pauliP_rpow (ε t : ℝ) :
    matRpow (pauliP ε) t = matExp (((t * ε : ℝ) : ℂ) • pauliZ) := by
  unfold pauliP
  have hεZ : ((ε : ℂ) • pauliZ).IsHermitian := isHermitian_smul_real pauliZ_isHermitian ε
  rw [matRpow_matExp hεZ t, smul_smul]
  congr 1
  norm_cast

lemma pauliQ_rpow (ε t : ℝ) :
    matRpow (pauliQ ε) t = matExp (((t * ε : ℝ) : ℂ) • pauliX) := by
  unfold pauliQ
  have hεX : ((ε : ℂ) • pauliX).IsHermitian := isHermitian_smul_real pauliX_isHermitian ε
  rw [matRpow_matExp hεX t, smul_smul]
  congr 1
  norm_cast

private lemma realTrace_pauliExp_mul_pauliExp (u v : ℝ) :
    realTrace (matExp ((u : ℂ) • pauliZ) * matExp ((v : ℂ) • pauliX)) =
      2 * Real.cosh u * Real.cosh v := by
  rw [(pauliP_closed_form u).1, (pauliQ_closed_form v).1]
  unfold realTrace
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul, Matrix.trace_add, Matrix.trace_smul, pauliZ_trace, pauliX_trace,
    pauliZX_trace, smul_zero, add_zero]
  simp
  ring

/-- **Hyperbolic Closed Form for the Pauli Upper Sandwiched Functional `F(ε)`**:
For `0 < s < 1`, `a, b > 0`, and all `ε ∈ ℝ`, with `q = 1 - s`, `z = max(s / a, q / b)`,
`u = 1 / z`, and `r_F = arcosh(cosh(u s ε) cosh(u q ε))`,
`cosh r_F = cosh(u s ε) cosh(u q ε)` and
`upperSandwichedTrace s a b (pauliP ε) (pauliQ ε) = 2 cosh(z r_F)`. -/
theorem pauli_upperSandwiched_closed_form
    {s a b : ℝ} (hs0 : 0 < s) (_hs1 : s < 1) (ha : 0 < a) (_hb : 0 < b) (ε : ℝ) :
    let q := 1 - s
    let z := max (s / a) (q / b)
    let u := 1 / z
    let r_F := arcosh (Real.cosh (u * s * ε) * Real.cosh (u * q * ε))
    Real.cosh r_F = Real.cosh (u * s * ε) * Real.cosh (u * q * ε) ∧
      upperSandwichedTrace s a b (pauliP ε) (pauliQ ε) = 2 * Real.cosh (z * r_F) := by
  intro q z u r_F
  have hz : 0 < z := lt_max_of_lt_left (div_pos hs0 ha)
  have h_prod_ge1 : 1 ≤ Real.cosh (u * s * ε) * Real.cosh (u * q * ε) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)
  have hcosh_rF : Real.cosh r_F = Real.cosh (u * s * ε) * Real.cosh (u * q * ε) :=
    cosh_arcosh h_prod_ge1
  refine ⟨hcosh_rF, ?_⟩
  unfold upperSandwichedTrace
  dsimp only
  let Qh := matRpow (pauliQ ε) (q / (2 * z))
  let Ps := matRpow (pauliP ε) (s / z)
  let WF := Qh * Ps * Qh
  have hP_pos : (pauliP ε).PosDef := matExp_posDef (isHermitian_smul_real pauliZ_isHermitian ε)
  have hQ_pos : (pauliQ ε).PosDef := matExp_posDef (isHermitian_smul_real pauliX_isHermitian ε)
  have hQh_pos : Qh.PosDef := matRpow_posDef hQ_pos _
  have hPs_pos : Ps.PosDef := matRpow_posDef hP_pos _
  have hWF_pos : WF.PosDef := posDef_sandwich hQh_pos.isHermitian hQh_pos.isUnit hPs_pos
  have hQh_eq : Qh = matExp (((q / (2 * z) * ε : ℝ) : ℂ) • pauliX) := pauliQ_rpow ε _
  have hPs_eq : Ps = matExp (((s / z * ε : ℝ) : ℂ) • pauliZ) := pauliP_rpow ε _
  have hWF_det : WF.det = 1 := by
    dsimp [WF]
    rw [Matrix.det_mul, Matrix.det_mul, hQh_eq, hPs_eq, (pauliQ_closed_form _).2,
      (pauliP_closed_form _).2, one_mul, one_mul]
  have hWF_tr : realTrace WF = 2 * Real.cosh r_F := by
    unfold realTrace
    have hcyc : WF.trace = (Ps * (Qh * Qh)).trace := by
      dsimp [WF]
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    have hQh_sq : Qh * Qh = matExp (((u * q * ε : ℝ) : ℂ) • pauliX) := by
      dsimp [Qh]
      rw [← matRpow_add hQ_pos, (by ring : q / (2 * z) + q / (2 * z) = q / z), pauliQ_rpow]
      exact congrArg (fun x : ℝ => matExp ((x : ℂ) • pauliX))
        (by dsimp [u]; field_simp [hz.ne'])
    have hPs_u : Ps = matExp (((u * s * ε : ℝ) : ℂ) • pauliZ) := by
      rw [hPs_eq]
      exact congrArg (fun x : ℝ => matExp ((x : ℂ) • pauliZ))
        (by dsimp [u]; field_simp [hz.ne'])
    change (WF.trace).re = _
    rw [hcyc, hQh_sq, hPs_u]
    change realTrace (matExp (((u * s * ε : ℝ) : ℂ) • pauliZ) *
      matExp (((u * q * ε : ℝ) : ℂ) • pauliX)) = _
    rw [realTrace_pauliExp_mul_pauliExp, hcosh_rF]
    ring
  exact (det_one_posDef_two_matRpow hWF_pos hWF_det (arcosh_nonneg h_prod_ge1) hWF_tr).1 z

/-- **Exact Hyperbolic Sine Interpolation Closed Form for the Pauli Operator Geometric Mean**:
For `a, b > 0`, `θ ∈ ℝ`, and `ε ≠ 0`, with `r_G = arcosh(cosh(a ε) cosh(b ε))`, we have `r_G > 0`,
`cosh r_G = cosh(a ε) cosh(b ε)`, and
`P(ε)^a #_θ Q(ε)^b = (sinh((1 - θ) r_G) / sinh r_G) • P(ε)^a + (sinh(θ r_G) / sinh r_G) • Q(ε)^b`. -/
theorem pauli_opGeomMean_closed_form
    {a b : ℝ} (ha : 0 < a) (_hb : 0 < b) (θ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    let r_G := arcosh (Real.cosh (a * ε) * Real.cosh (b * ε))
    0 < r_G ∧
      Real.cosh r_G = Real.cosh (a * ε) * Real.cosh (b * ε) ∧
      opGeomMean (matRpow (pauliP ε) a) (matRpow (pauliQ ε) b) θ =
        ((Real.sinh ((1 - θ) * r_G) / Real.sinh r_G : ℝ) : ℂ) • matRpow (pauliP ε) a +
        ((Real.sinh (θ * r_G) / Real.sinh r_G : ℝ) : ℂ) • matRpow (pauliQ ε) b := by
  intro r_G
  have haε_ne : a * ε ≠ 0 := mul_ne_zero ha.ne' hε
  have hcosh_a_gt1 : 1 < Real.cosh (a * ε) := by
    have h1 : 1 ≤ Real.cosh (a * ε) := Real.one_le_cosh _
    refine lt_of_le_of_ne h1 ?_
    intro heq
    have hsinh0 : Real.sinh (a * ε) = 0 := by
      have hsq := Real.cosh_sq_sub_sinh_sq (a * ε)
      rw [← heq] at hsq
      nlinarith [sq_nonneg (Real.sinh (a * ε))]
    exact haε_ne (Real.sinh_eq_zero.mp hsinh0)
  have h_prod_gt1 : 1 < Real.cosh (a * ε) * Real.cosh (b * ε) := by
    have hb1 : 1 ≤ Real.cosh (b * ε) := Real.one_le_cosh _
    nlinarith
  have hrG_pos : 0 < r_G := arcosh_pos h_prod_gt1
  have hcosh_rG : Real.cosh r_G = Real.cosh (a * ε) * Real.cosh (b * ε) :=
    cosh_arcosh h_prod_gt1.le
  refine ⟨hrG_pos, hcosh_rG, ?_⟩
  let Pa := matRpow (pauliP ε) a
  let Qb := matRpow (pauliQ ε) b
  have hP_pos : (pauliP ε).PosDef := matExp_posDef (isHermitian_smul_real pauliZ_isHermitian ε)
  have hQ_pos : (pauliQ ε).PosDef := matExp_posDef (isHermitian_smul_real pauliX_isHermitian ε)
  have hPa_pos : Pa.PosDef := matRpow_posDef hP_pos a
  have hQb_pos : Qb.PosDef := matRpow_posDef hQ_pos b
  let Ph := matRpow Pa (1 / 2)
  let Pnh := matRpow Pa (-(1 / 2))
  have hPnh_pos : Pnh.PosDef := matRpow_posDef hPa_pos (-(1 / 2))
  let WG := Pnh * Qb * Pnh
  have hWG_pos : WG.PosDef := posDef_sandwich hPnh_pos.isHermitian hPnh_pos.isUnit hQb_pos
  have hPnh_eq : Pnh = matExp (((-(a / 2) * ε : ℝ) : ℂ) • pauliZ) := by
    dsimp [Pnh, Pa]
    rw [matRpow_rpow hP_pos, pauliP_rpow]
    exact congrArg (fun x : ℝ => matExp ((x : ℂ) • pauliZ)) (by ring_nf; rfl)
  have hQb_eq : Qb = matExp (((b * ε : ℝ) : ℂ) • pauliX) := pauliQ_rpow ε b
  have hWG_det : WG.det = 1 := by
    dsimp [WG]
    rw [Matrix.det_mul, Matrix.det_mul, hPnh_eq, hQb_eq, (pauliP_closed_form _).2,
      (pauliQ_closed_form _).2, one_mul, one_mul]
  have hWG_tr : realTrace WG = 2 * Real.cosh r_G := by
    unfold realTrace
    have hcyc : WG.trace = ((Pnh * Pnh) * Qb).trace := by
      dsimp [WG]
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have hPnh_sq : Pnh * Pnh = matExp (((-a * ε : ℝ) : ℂ) • pauliZ) := by
      dsimp [Pnh, Pa]
      rw [← matRpow_add hPa_pos, (by ring : -(1 / 2 : ℝ) + -(1 / 2) = -1),
        matRpow_rpow hP_pos, pauliP_rpow]
      exact congrArg (fun x : ℝ => matExp ((x : ℂ) • pauliZ)) (by ring_nf; rfl)
    change (WG.trace).re = _
    rw [hcyc, hPnh_sq, hQb_eq]
    change realTrace (matExp (((-a * ε : ℝ) : ℂ) • pauliZ) *
      matExp (((b * ε : ℝ) : ℂ) • pauliX)) = _
    rw [realTrace_pauliExp_mul_pauliExp, neg_mul, Real.cosh_neg, hcosh_rG]
    ring
  have hWG_pow := (det_one_posDef_two_matRpow hWG_pos hWG_det hrG_pos.le hWG_tr).2 hrG_pos θ
  unfold opGeomMean
  change Ph * matRpow WG θ * Ph = _
  rw [hWG_pow, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hPhPh : Ph * Ph = Pa := by
    simp only [Ph, ← matRpow_add hPa_pos, (by ring : (1 / 2 : ℝ) + 1 / 2 = 1),
      matRpow_one hPa_pos.posSemidef]
  have hPhWGPh : Ph * WG * Ph = Qb := by
    calc
      Ph * (Pnh * Qb * Pnh) * Ph
          = (Ph * Pnh) * Qb * (Pnh * Ph) := by simp only [Matrix.mul_assoc]
      _ = Qb := by
          rw [matRpow_mul_neg_self hPa_pos (1 / 2), matRpow_neg_mul_self hPa_pos (1 / 2),
            Matrix.one_mul, Matrix.mul_one]
  rw [hPhPh, hPhWGPh]

/-- **Hyperbolic Closed Form for the Pauli Lower Geometric-Mean Functional `G(ε)`**:
For `0 < s < 1`, `a, b > 0`, and `ε ≠ 0`, with `q = 1 - s`, `T = s / a + q / b`,
`θ = (q / b) / T`, `r_G = arcosh(cosh(a ε) cosh(b ε))`, and
`c_G = (sinh((1 - θ) r_G) cosh(a ε) + sinh(θ r_G) cosh(b ε)) / sinh r_G`,
we have `1 ≤ c_G` and `lowerGeomMeanTrace s a b (pauliP ε) (pauliQ ε) = 2 cosh(T * arcosh c_G)`. -/
theorem pauli_lowerGeomMean_closed_form
    {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hb : 0 < b) {ε : ℝ} (hε : ε ≠ 0) :
    let q := 1 - s
    let T := s / a + q / b
    let θ := (q / b) / T
    let r_G := arcosh (Real.cosh (a * ε) * Real.cosh (b * ε))
    let c_G := (Real.sinh ((1 - θ) * r_G) * Real.cosh (a * ε) +
        Real.sinh (θ * r_G) * Real.cosh (b * ε)) / Real.sinh r_G
    1 ≤ c_G ∧
      lowerGeomMeanTrace s a b (pauliP ε) (pauliQ ε) = 2 * Real.cosh (T * arcosh c_G) := by
  intro q T θ r_G c_G
  obtain ⟨hrG_pos, _, hGM_form⟩ := pauli_opGeomMean_closed_form ha hb θ hε
  let Pa := matRpow (pauliP ε) a
  let Qb := matRpow (pauliQ ε) b
  let MG := opGeomMean Pa Qb θ
  have hP_pos : (pauliP ε).PosDef := matExp_posDef (isHermitian_smul_real pauliZ_isHermitian ε)
  have hQ_pos : (pauliQ ε).PosDef := matExp_posDef (isHermitian_smul_real pauliX_isHermitian ε)
  have hPa_pos : Pa.PosDef := matRpow_posDef hP_pos a
  have hQb_pos : Qb.PosDef := matRpow_posDef hQ_pos b
  have hMG_pos : MG.PosDef := opGeomMean_posDef hPa_pos hQb_pos θ
  have hPh_eq : matRpow Pa (1 / 2) = matExp (((a / 2 * ε : ℝ) : ℂ) • pauliZ) := by
    dsimp [Pa]
    rw [matRpow_rpow hP_pos, pauliP_rpow]
    exact congrArg (fun x : ℝ => matExp ((x : ℂ) • pauliZ)) (by ring_nf; rfl)
  have hPnh_eq : matRpow Pa (-(1 / 2)) = matExp (((-(a / 2) * ε : ℝ) : ℂ) • pauliZ) := by
    dsimp [Pa]
    rw [matRpow_rpow hP_pos, pauliP_rpow]
    exact congrArg (fun x : ℝ => matExp ((x : ℂ) • pauliZ)) (by ring_nf; rfl)
  have hQb_eq : Qb = matExp (((b * ε : ℝ) : ℂ) • pauliX) := pauliQ_rpow ε b
  let WG := matRpow Pa (-(1 / 2)) * Qb * matRpow Pa (-(1 / 2))
  have hWG_pos : WG.PosDef :=
    posDef_sandwich (matRpow_isHermitian hPa_pos.posSemidef _)
      (matRpow_posDef hPa_pos _).isUnit hQb_pos
  have hWG_det1 : WG.det = 1 := by
    dsimp [WG]
    rw [Matrix.det_mul, Matrix.det_mul, hPnh_eq, hQb_eq, (pauliP_closed_form _).2,
      (pauliQ_closed_form _).2, one_mul, one_mul]
  have hWG_theta_det1 : (matRpow WG θ).det = 1 := by
    rw [matRpow_eq_hermitian_cfc hWG_pos.posSemidef, det_hermitian_cfc, Fin.prod_univ_two,
      ← Complex.ofReal_mul, ← Real.mul_rpow (hWG_pos.eigenvalues_pos 0).le
        (hWG_pos.eigenvalues_pos 1).le]
    have hprod1 : hWG_pos.isHermitian.eigenvalues 0 * hWG_pos.isHermitian.eigenvalues 1 = 1 := by
      have h1 := (posDef_det_eq_ofReal_re_and_pos hWG_pos).1
      rw [hWG_det1, Complex.one_re, Fin.prod_univ_two] at h1
      exact h1.symm
    rw [hprod1, Real.one_rpow, Complex.ofReal_one]
  have hMG_det : MG.det = 1 := by
    dsimp [MG]
    unfold opGeomMean
    change (matRpow Pa (1 / 2) * matRpow WG θ * matRpow Pa (1 / 2)).det = 1
    rw [Matrix.det_mul, Matrix.det_mul, hPh_eq, (pauliP_closed_form _).2, hWG_theta_det1,
      one_mul, one_mul]
  have hMG_tr : realTrace MG = 2 * c_G := by
    dsimp [MG]
    rw [hGM_form]
    have htr_Pa : realTrace Pa = 2 * Real.cosh (a * ε) := by
      dsimp [Pa]
      have htrZ : realTrace pauliZ = 0 := by simp only [realTrace, pauliZ_trace, Complex.zero_re]
      rw [pauliP_rpow, (pauliP_closed_form (a * ε)).1, realTrace_add, realTrace_real_smul,
        realTrace_real_smul, realTrace_one_fin_two, htrZ]
      ring
    have htr_Qb : realTrace Qb = 2 * Real.cosh (b * ε) := by
      dsimp [Qb]
      have htrX : realTrace pauliX = 0 := by simp only [realTrace, pauliX_trace, Complex.zero_re]
      rw [pauliQ_rpow, (pauliQ_closed_form (b * ε)).1, realTrace_add, realTrace_real_smul,
        realTrace_real_smul, realTrace_one_fin_two, htrX]
      ring
    have hlin : realTrace (((Real.sinh ((1 - θ) * r_G) / Real.sinh r_G : ℝ) : ℂ) • Pa +
        ((Real.sinh (θ * r_G) / Real.sinh r_G : ℝ) : ℂ) • Qb) =
        (Real.sinh ((1 - θ) * r_G) / Real.sinh r_G) * realTrace Pa +
        (Real.sinh (θ * r_G) / Real.sinh r_G) * realTrace Qb := by
      rw [realTrace_add, realTrace_real_smul, realTrace_real_smul]
    rw [hlin, htr_Pa, htr_Qb]
    dsimp [c_G]
    ring
  -- Show `1 ≤ c_G` by AM-GM on the two eigenvalues of `MG` (`e₀ * e₁ = 1 ⟹ e₀ + e₁ ≥ 2`)
  have hcG_ge1 : 1 ≤ c_G := by
    have h_sum : hMG_pos.isHermitian.eigenvalues 0 + hMG_pos.isHermitian.eigenvalues 1 =
        2 * c_G := by
      have h1 := realTrace_hermitian_cfc hMG_pos.isHermitian (fun x => x)
      rw [hermitian_cfc_id, Fin.sum_univ_two, hMG_tr] at h1
      exact h1.symm
    have h_prod : hMG_pos.isHermitian.eigenvalues 0 * hMG_pos.isHermitian.eigenvalues 1 = 1 := by
      have h1 := (posDef_det_eq_ofReal_re_and_pos hMG_pos).1
      rw [hMG_det, Complex.one_re, Fin.prod_univ_two] at h1
      exact h1.symm
    nlinarith [sq_nonneg (hMG_pos.isHermitian.eigenvalues 0 - 1), h_sum, h_prod,
      hMG_pos.eigenvalues_pos 0, hMG_pos.eigenvalues_pos 1]
  have hMG_tr_cosh : realTrace MG = 2 * Real.cosh (arcosh c_G) := by
    rw [hMG_tr, cosh_arcosh hcG_ge1]
  refine ⟨hcG_ge1, ?_⟩
  unfold lowerGeomMeanTrace
  exact (det_one_posDef_two_matRpow hMG_pos hMG_det (arcosh_nonneg hcG_ge1) hMG_tr_cosh).1 T

/-! ### Sixth-Order Hyperbolic Taylor Remainders and Exact Fourth-Order Pauli Asymptotic Limits -/

private lemma cosh_le_three_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cosh x| ≤ 3 := by
  have h1 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
  have h2 : (2 / 3 : ℝ) ^ 3 ≤ (Real.exp (-1 / 3 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) h1 3
  have h3 : (Real.exp (-1 / 3 : ℝ)) ^ 3 = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; norm_num
  rw [h3] at h2
  have he1 : Real.exp 1 ≤ 27 / 8 := by
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hmul := mul_le_mul_of_nonneg_right h2 he_pos.le
    rw [inv_mul_cancel₀ he_pos.ne'] at hmul
    norm_num at hmul
    linarith
  rw [abs_of_pos (Real.cosh_pos x), Real.cosh_eq]
  rcases le_or_gt 0 x with hx0 | hx0
  · have hx_le : Real.exp x ≤ 27 / 8 :=
      le_trans (Real.exp_le_exp.mpr (abs_le.mp hx).2) he1
    have hnx_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · have hx_le : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx0.le
    have hnx_le : Real.exp (-x) ≤ 27 / 8 :=
      le_trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hx).1])) he1
    linarith

private lemma cosh_sinh_taylor6 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24)| ≤ 3 * x ^ 6 ∧
      (x ≠ 0 → |Real.sinh x / x - (1 + x ^ 2 / 6 + x ^ 4 / 120)| ≤ 3 * x ^ 6) := by
  let r := |x|
  have hr : 0 ≤ r := abs_nonneg x
  have hr1 : r ≤ 1 := hx
  have h1 : ∀ t ∈ Set.Icc (-r) r, |Real.sinh t| ≤ 3 * r :=
    abs_le_of_hasDerivAt_zero (f := Real.sinh) (f' := Real.cosh) hr Real.sinh_zero
      (fun t _ => Real.hasDerivAt_sinh t)
      (fun t ht => cosh_le_three_of_abs_le_one (le_trans (abs_le.mpr ht) hr1))
  have h2 : ∀ t ∈ Set.Icc (-r) r, |Real.cosh t - 1| ≤ 3 * r ^ 2 := by
    intro t ht
    have hm := abs_le_of_hasDerivAt_zero
      (f := fun u => Real.cosh u - 1) (f' := Real.sinh)
      hr (by simp)
      (fun u _ => (Real.hasDerivAt_cosh u).sub_const 1) h1 t ht
    linarith [show 3 * r * r = 3 * r ^ 2 by ring]
  have h3 : ∀ t ∈ Set.Icc (-r) r, |Real.sinh t - t| ≤ 3 * r ^ 3 := by
    intro t ht
    have hm := abs_le_of_hasDerivAt_zero
      (f := fun u => Real.sinh u - u) (f' := fun u => Real.cosh u - 1)
      hr (by simp)
      (fun u _ => (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)) h2 t ht
    linarith [show 3 * r ^ 2 * r = 3 * r ^ 3 by ring]
  have h4 : ∀ t ∈ Set.Icc (-r) r, |Real.cosh t - 1 - t ^ 2 / 2| ≤ 3 * r ^ 4 := by
    intro t ht
    have hm := abs_le_of_hasDerivAt_zero
      (f := fun u => Real.cosh u - 1 - u ^ 2 / 2)
      (f' := fun u => Real.sinh u - u)
      hr (by simp)
      (fun u _ => by
        have hd := ((Real.hasDerivAt_cosh u).sub_const 1).sub ((hasDerivAt_pow 2 u).div_const 2)
        have heq : Real.sinh u - ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2 = Real.sinh u - u := by
          push_cast; ring
        rwa [heq] at hd)
      h3 t ht
    linarith [show 3 * r ^ 3 * r = 3 * r ^ 4 by ring]
  have h5 : ∀ t ∈ Set.Icc (-r) r, |Real.sinh t - t - t ^ 3 / 6| ≤ 3 * r ^ 5 := by
    intro t ht
    have hm := abs_le_of_hasDerivAt_zero
      (f := fun u => Real.sinh u - u - u ^ 3 / 6)
      (f' := fun u => Real.cosh u - 1 - u ^ 2 / 2)
      hr (by simp)
      (fun u _ => by
        have hd := ((Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)).sub
          ((hasDerivAt_pow 3 u).div_const 6)
        have heq : Real.cosh u - 1 - ((3 : ℕ) : ℝ) * u ^ (3 - 1) / 6 =
            Real.cosh u - 1 - u ^ 2 / 2 := by
          push_cast; ring
        rwa [heq] at hd)
      h4 t ht
    linarith [show 3 * r ^ 4 * r = 3 * r ^ 5 by ring]
  have h6 : ∀ t ∈ Set.Icc (-r) r, |Real.cosh t - 1 - t ^ 2 / 2 - t ^ 4 / 24| ≤ 3 * r ^ 6 := by
    intro t ht
    have hm := abs_le_of_hasDerivAt_zero
      (f := fun u => Real.cosh u - 1 - u ^ 2 / 2 - u ^ 4 / 24)
      (f' := fun u => Real.sinh u - u - u ^ 3 / 6)
      hr (by simp)
      (fun u _ => by
        have hd := (((Real.hasDerivAt_cosh u).sub_const 1).sub
          ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 4 u).div_const 24)
        have heq : Real.sinh u - ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2 -
            ((4 : ℕ) : ℝ) * u ^ (4 - 1) / 24 = Real.sinh u - u - u ^ 3 / 6 := by
          push_cast; ring
        rwa [heq] at hd)
      h5 t ht
    linarith [show 3 * r ^ 5 * r = 3 * r ^ 6 by ring]
  have h7 : ∀ t ∈ Set.Icc (-r) r,
      |Real.sinh t - t - t ^ 3 / 6 - t ^ 5 / 120| ≤ 3 * r ^ 7 := by
    intro t ht
    have hm := abs_le_of_hasDerivAt_zero
      (f := fun u => Real.sinh u - u - u ^ 3 / 6 - u ^ 5 / 120)
      (f' := fun u => Real.cosh u - 1 - u ^ 2 / 2 - u ^ 4 / 24)
      hr (by simp)
      (fun u _ => by
        have hd := (((Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)).sub
          ((hasDerivAt_pow 3 u).div_const 6)).sub ((hasDerivAt_pow 5 u).div_const 120)
        have heq : Real.cosh u - 1 - ((3 : ℕ) : ℝ) * u ^ (3 - 1) / 6 -
            ((5 : ℕ) : ℝ) * u ^ (5 - 1) / 120 =
            Real.cosh u - 1 - u ^ 2 / 2 - u ^ 4 / 24 := by
          push_cast; ring
        rwa [heq] at hd)
      h6 t ht
    linarith [show 3 * r ^ 6 * r = 3 * r ^ 7 by ring]
  have hx_mem : x ∈ Set.Icc (-r) r := ⟨neg_abs_le x, le_abs_self x⟩
  have hr6 : r ^ 6 = x ^ 6 := by
    dsimp [r]
    have : |x| ^ 6 = (|x| ^ 2) ^ 3 := by ring
    rw [this, sq_abs]; ring
  constructor
  · have hc := h6 x hx_mem
    have heq : Real.cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24) =
        Real.cosh x - 1 - x ^ 2 / 2 - x ^ 4 / 24 := by ring
    rw [heq, ← hr6]
    exact hc
  · intro hx0
    have hs := h7 x hx_mem
    have hr_pos : 0 < r := abs_pos.mpr hx0
    have hdiv := div_le_div_of_nonneg_right hs hr_pos.le
    have hlhs : |Real.sinh x / x - (1 + x ^ 2 / 6 + x ^ 4 / 120)| =
        |Real.sinh x - x - x ^ 3 / 6 - x ^ 5 / 120| / r := by
      dsimp [r]
      rw [← abs_div]
      congr 1
      field_simp [hx0]
      ring
    have hrhs : (3 * r ^ 7) / r = 3 * x ^ 6 := by
      rw [← hr6]
      field_simp [hr_pos.ne']
    rwa [← hlhs, hrhs] at hdiv

private lemma log_two_cosh_taylor6 {x : ℝ} (hx : |x| ≤ 1 / 4) :
    |Real.log (2 * Real.cosh x) - (Real.log 2 + x ^ 2 / 2 - x ^ 4 / 12)| ≤ 12 * x ^ 6 := by
  let y := Real.cosh x - 1
  have hy_nn : 0 ≤ y := sub_nonneg.mpr (Real.one_le_cosh x)
  have hx1 : |x| ≤ 1 := by linarith
  have hc6 := (cosh_sinh_taylor6 hx1).1
  have hx6_le_x2 : x ^ 6 ≤ (1 / 256) * x ^ 2 := by
    have hx4 : x ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := by
      have h1 : |x| ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg x) hx 4
      have h2 : |x| ^ 4 = x ^ 4 := by
        have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
        rw [this, sq_abs]; ring
      rwa [h2] at h1
    nlinarith [sq_nonneg x]
  have hx4_le_x2 : x ^ 4 ≤ (1 / 16) * x ^ 2 := by
    have hx2 : x ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]
      exact le_trans (pow_le_pow_left₀ (abs_nonneg x) hx 2) (by norm_num)
    nlinarith [sq_nonneg x]
  have hy_le_x2 : y ≤ x ^ 2 := by
    have h1 := (abs_le.mp hc6).2
    dsimp [y]
    nlinarith
  have hy_half : |y| ≤ 1 / 2 := by
    rw [abs_of_nonneg hy_nn]
    have hx2 : x ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]
      exact le_trans (pow_le_pow_left₀ (abs_nonneg x) hx 2) (by norm_num)
    linarith
  have hlog_y := abs_log_one_add_sub_quad_le hy_half
  rw [abs_of_nonneg hy_nn] at hlog_y
  have hlog2cosh : Real.log (2 * Real.cosh x) = Real.log 2 + Real.log (1 + y) := by
    rw [Real.log_mul two_ne_zero (Real.cosh_pos x).ne']
    dsimp [y]; ring_nf
  rw [hlog2cosh]
  let r_c := y - (x ^ 2 / 2 + x ^ 4 / 24)
  have hrc : |r_c| ≤ 3 * x ^ 6 := by
    dsimp [r_c, y]
    have heq : Real.cosh x - 1 - (x ^ 2 / 2 + x ^ 4 / 24) =
        Real.cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24) := by ring
    rwa [heq]
  have hy_eq : y = x ^ 2 / 2 + x ^ 4 / 24 + r_c := by dsimp [r_c]; ring
  have h_quad_diff :
      (y - y ^ 2 / 2) - (x ^ 2 / 2 - x ^ 4 / 12) =
        r_c - (x ^ 6 / 48 + x ^ 8 / 1152 + (x ^ 2 / 2 + x ^ 4 / 24) * r_c + r_c ^ 2 / 2) := by
    rw [hy_eq]; ring
  have hx2_16 : x ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs]
    exact le_trans (pow_le_pow_left₀ (abs_nonneg x) hx 2) (by norm_num)
  have hx6_nn : 0 ≤ x ^ 6 := by positivity
  have hx8 : x ^ 8 ≤ (1 / 16) * x ^ 6 := by
    have hm := mul_le_mul_of_nonneg_left hx2_16 hx6_nn
    linarith only [hm, (by ring : x ^ 6 * x ^ 2 = x ^ 8),
      (by ring : x ^ 6 * (1 / 16) = (1 / 16) * x ^ 6)]
  have hrc_abs_le1 : |r_c| ≤ 1 := by
    have hx6_small : x ^ 6 ≤ 1 / 4096 := by
      have hp : |x| ^ 6 ≤ (1 / 4 : ℝ) ^ 6 := pow_le_pow_left₀ (abs_nonneg x) hx 6
      have he : |x| ^ 6 = x ^ 6 := by
        have : |x| ^ 6 = (|x| ^ 2) ^ 3 := by ring
        rw [this, sq_abs]; ring
      rw [he] at hp
      exact le_trans hp (by norm_num)
    linarith only [hrc, hx6_small]
  have h_y3 : 2 * y ^ 3 ≤ 2 * x ^ 6 := by
    have hp := pow_le_pow_left₀ hy_nn hy_le_x2 3
    linarith only [hp, (by ring : (x ^ 2) ^ 3 = x ^ 6)]
  have h_rem_quad : |(y - y ^ 2 / 2) - (x ^ 2 / 2 - x ^ 4 / 12)| ≤ 7 * x ^ 6 := by
    rw [h_quad_diff]
    have h1 : |x ^ 2 / 2 + x ^ 4 / 24| * |r_c| ≤ (1 / 2) * |r_c| := by
      rw [abs_of_nonneg (by positivity)]
      have hx4_1 : x ^ 4 ≤ 1 := by
        have hp : (x ^ 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg x) hx2_16 2
        linarith only [hp, (by ring : (x ^ 2) ^ 2 = x ^ 4)]
      exact mul_le_mul_of_nonneg_right (by linarith only [hx2_16, hx4_1]) (abs_nonneg r_c)
    have h2 : r_c ^ 2 ≤ |r_c| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_right (abs_nonneg r_c) hrc_abs_le1
    have h_inner : |x ^ 6 / 48 + x ^ 8 / 1152 + (x ^ 2 / 2 + x ^ 4 / 24) * r_c + r_c ^ 2 / 2| ≤
        x ^ 6 / 48 + x ^ 8 / 1152 + |(x ^ 2 / 2 + x ^ 4 / 24) * r_c| + r_c ^ 2 / 2 := by
      have a1 := abs_add_le (x ^ 6 / 48 + x ^ 8 / 1152 + (x ^ 2 / 2 + x ^ 4 / 24) * r_c)
        (r_c ^ 2 / 2)
      have a2 := abs_add_le (x ^ 6 / 48 + x ^ 8 / 1152) ((x ^ 2 / 2 + x ^ 4 / 24) * r_c)
      rw [abs_of_nonneg (by positivity : 0 ≤ r_c ^ 2 / 2)] at a1
      rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 6 / 48 + x ^ 8 / 1152)] at a2
      linarith only [a1, a2]
    rw [abs_mul] at h_inner
    have ha_sub := abs_sub_le_add_abs r_c
      (x ^ 6 / 48 + x ^ 8 / 1152 + (x ^ 2 / 2 + x ^ 4 / 24) * r_c + r_c ^ 2 / 2)
    linarith only [ha_sub, h_inner, h1, h2, hx8, hrc, hx6_nn]
  have h_split : (Real.log 2 + Real.log (1 + y)) - (Real.log 2 + x ^ 2 / 2 - x ^ 4 / 12) =
      (Real.log (1 + y) - (y - y ^ 2 / 2)) + ((y - y ^ 2 / 2) - (x ^ 2 / 2 - x ^ 4 / 12)) := by
    ring
  rw [h_split]
  have h_tri := abs_add_le (Real.log (1 + y) - (y - y ^ 2 / 2))
    ((y - y ^ 2 / 2) - (x ^ 2 / 2 - x ^ 4 / 12))
  linarith only [h_tri, hlog_y, h_y3, h_rem_quad, hx6_nn]

private lemma arcosh_prod_cosh_sq_taylor6 {α β ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hε_small : (α + β) * |ε| ≤ 1 / 4) :
    let r := arcosh (Real.cosh (α * ε) * Real.cosh (β * ε))
    0 ≤ r ∧
      r ≤ (α + β) * |ε| ∧
      |r ^ 2 - ((α ^ 2 + β ^ 2) * ε ^ 2 + (1 / 3) * α ^ 2 * β ^ 2 * ε ^ 4)| ≤
        40 * (α + β + 1) ^ 6 * ε ^ 6 := by
  intro r
  have h_prod_ge1 : 1 ≤ Real.cosh (α * ε) * Real.cosh (β * ε) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)
  have hr_nn : 0 ≤ r := arcosh_nonneg h_prod_ge1
  have hr_le : r ≤ (α + β) * |ε| := by
    refine arcosh_le_of_cosh_le h_prod_ge1 (by positivity) ?_
    have h_abs_add : (α + β) * |ε| = |α * ε| + |β * ε| := by
      rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_pos hβ, add_mul]
    rw [h_abs_add, Real.cosh_add]
    have hc1 : Real.cosh |α * ε| = Real.cosh (α * ε) := by
      rcases le_or_gt 0 (α * ε) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.cosh_neg]
    have hc2 : Real.cosh |β * ε| = Real.cosh (β * ε) := by
      rcases le_or_gt 0 (β * ε) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.cosh_neg]
    rw [hc1, hc2]
    have hs1 : 0 ≤ Real.sinh |α * ε| := Real.sinh_nonneg_iff.mpr (abs_nonneg _)
    have hs2 : 0 ≤ Real.sinh |β * ε| := Real.sinh_nonneg_iff.mpr (abs_nonneg _)
    nlinarith
  refine ⟨hr_nn, hr_le, ?_⟩
  have hαε_le : |α * ε| ≤ 1 := by
    rw [abs_mul, abs_of_pos hα]
    nlinarith [abs_nonneg ε]
  have hβε_le : |β * ε| ≤ 1 := by
    rw [abs_mul, abs_of_pos hβ]
    nlinarith [abs_nonneg ε]
  have hr_abs_le1 : |r| ≤ 1 := by
    rw [abs_of_nonneg hr_nn]
    linarith
  have hc_a := (cosh_sinh_taylor6 hαε_le).1
  have hc_b := (cosh_sinh_taylor6 hβε_le).1
  have hc_r := (cosh_sinh_taylor6 hr_abs_le1).1
  have hcosh_r : Real.cosh r = Real.cosh (α * ε) * Real.cosh (β * ε) := cosh_arcosh h_prod_ge1
  let S := (α + β) * |ε|
  have hS_nn : 0 ≤ S := by positivity
  have hS_quarter : S ≤ 1 / 4 := hε_small
  have hS6_nn : 0 ≤ S ^ 6 := by positivity
  have hS2_le : S ^ 2 ≤ 1 / 16 :=
    le_trans (pow_le_pow_left₀ hS_nn hS_quarter 2) (by norm_num)
  have hS4_le : S ^ 4 ≤ 1 / 256 :=
    le_trans (pow_le_pow_left₀ hS_nn hS_quarter 4) (by norm_num)
  let ra := Real.cosh (α * ε) - (1 + (α * ε) ^ 2 / 2 + (α * ε) ^ 4 / 24)
  let rb := Real.cosh (β * ε) - (1 + (β * ε) ^ 2 / 2 + (β * ε) ^ 4 / 24)
  let rr := Real.cosh r - (1 + r ^ 2 / 2 + r ^ 4 / 24)
  have haS : |α * ε| ≤ S := by
    dsimp [S]
    rw [abs_mul, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_right (by linarith only [hβ]) (abs_nonneg ε)
  have hbS : |β * ε| ≤ S := by
    dsimp [S]
    rw [abs_mul, abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_right (by linarith only [hα]) (abs_nonneg ε)
  have hra : |ra| ≤ 3 * S ^ 6 := by
    have h1 : (α * ε) ^ 6 ≤ S ^ 6 := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) haS 6
      have he : |α * ε| ^ 6 = (α * ε) ^ 6 := by
        have : |α * ε| ^ 6 = (|α * ε| ^ 2) ^ 3 := by ring
        rw [this, sq_abs]; ring
      rwa [he] at hp
    exact le_trans hc_a (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have hrb : |rb| ≤ 3 * S ^ 6 := by
    have h1 : (β * ε) ^ 6 ≤ S ^ 6 := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) hbS 6
      have he : |β * ε| ^ 6 = (β * ε) ^ 6 := by
        have : |β * ε| ^ 6 = (|β * ε| ^ 2) ^ 3 := by ring
        rw [this, sq_abs]; ring
      rwa [he] at hp
    exact le_trans hc_b (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have hrr : |rr| ≤ 3 * S ^ 6 :=
    le_trans hc_r (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nn hr_le 6) (by norm_num))
  -- Expand `cosh(α ε) * cosh(β ε) - 1` up to `O(S^6)`
  let P4 := ((α ^ 2 + β ^ 2) / 2) * ε ^ 2 + ((α ^ 4 + 6 * α ^ 2 * β ^ 2 + β ^ 4) / 24) * ε ^ 4
  have h_prod_rem : |(Real.cosh (α * ε) - 1 + 1) * (Real.cosh (β * ε) - 1 + 1) - (1 + P4)| ≤
      10 * S ^ 6 := by
    let pa := (α * ε) ^ 2 / 2 + (α * ε) ^ 4 / 24
    let pb := (β * ε) ^ 2 / 2 + (β * ε) ^ 4 / 24
    have ha_eq : Real.cosh (α * ε) - 1 + 1 = 1 + pa + ra := by
      dsimp [pa, ra]; ring
    have hb_eq : Real.cosh (β * ε) - 1 + 1 = 1 + pb + rb := by
      dsimp [pb, rb]; ring
    have h_alg : (1 + pa + ra) * (1 + pb + rb) - (1 + P4) =
        ((α * ε) ^ 2 * (β * ε) ^ 4 / 48 + (α * ε) ^ 4 * (β * ε) ^ 2 / 48 +
          (α * ε) ^ 4 * (β * ε) ^ 4 / 576) +
        (1 + pb) * ra + (1 + pa) * rb + ra * rb := by
      dsimp [pa, pb, P4]; ring
    rw [ha_eq, hb_eq, h_alg]
    have ha2 : (α * ε) ^ 2 ≤ S ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) haS 2
    have hb2 : (β * ε) ^ 2 ≤ S ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbS 2
    have ha4 : (α * ε) ^ 4 ≤ S ^ 4 := by
      have hp := pow_le_pow_left₀ (sq_nonneg _) ha2 2
      linarith only [hp, (by ring : ((α * ε) ^ 2) ^ 2 = (α * ε) ^ 4),
        (by ring : (S ^ 2) ^ 2 = S ^ 4)]
    have hb4 : (β * ε) ^ 4 ≤ S ^ 4 := by
      have hp := pow_le_pow_left₀ (sq_nonneg _) hb2 2
      linarith only [hp, (by ring : ((β * ε) ^ 2) ^ 2 = (β * ε) ^ 4),
        (by ring : (S ^ 2) ^ 2 = S ^ 4)]
    have h_deg6 : (α * ε) ^ 2 * (β * ε) ^ 4 / 48 + (α * ε) ^ 4 * (β * ε) ^ 2 / 48 +
        (α * ε) ^ 4 * (β * ε) ^ 4 / 576 ≤ S ^ 6 := by
      have m1 : (α * ε) ^ 2 * (β * ε) ^ 4 ≤ S ^ 6 := by
        have hm := mul_le_mul ha2 hb4 (by positivity) (by positivity)
        linarith only [hm, (by ring : S ^ 2 * S ^ 4 = S ^ 6)]
      have m2 : (α * ε) ^ 4 * (β * ε) ^ 2 ≤ S ^ 6 := by
        have hm := mul_le_mul ha4 hb2 (by positivity) (by positivity)
        linarith only [hm, (by ring : S ^ 4 * S ^ 2 = S ^ 6)]
      have m3 : (α * ε) ^ 4 * (β * ε) ^ 4 ≤ S ^ 6 := by
        have hS8 : S ^ 4 * S ^ 4 ≤ S ^ 6 := by
          have h1 : S ^ 2 ≤ 1 := by linarith only [hS2_le]
          have h2 : S ^ 6 * S ^ 2 ≤ S ^ 6 * 1 := mul_le_mul_of_nonneg_left h1 hS6_nn
          linarith only [h2, (by ring : S ^ 4 * S ^ 4 = S ^ 6 * S ^ 2)]
        have hm := mul_le_mul ha4 hb4 (by positivity) (by positivity)
        linarith only [hm, hS8]
      linarith only [m1, m2, m3, hS6_nn]
    have hpa_le : pa ≤ 1 / 4 := by dsimp [pa]; linarith only [ha2, ha4, hS2_le, hS4_le]
    have hpb_le : pb ≤ 1 / 4 := by dsimp [pb]; linarith only [hb2, hb4, hS2_le, hS4_le]
    have hra_quarter : |ra| ≤ 1 / 4 := by
      have hS6_num : S ^ 6 ≤ 1 / 4096 :=
        le_trans (pow_le_pow_left₀ hS_nn hS_quarter 6) (by norm_num)
      linarith only [hra, hS6_num]
    have t1 := abs_add_le
      (((α * ε) ^ 2 * (β * ε) ^ 4 / 48 + (α * ε) ^ 4 * (β * ε) ^ 2 / 48 +
        (α * ε) ^ 4 * (β * ε) ^ 4 / 576) + (1 + pb) * ra + (1 + pa) * rb)
      (ra * rb)
    have t2 := abs_add_le
      (((α * ε) ^ 2 * (β * ε) ^ 4 / 48 + (α * ε) ^ 4 * (β * ε) ^ 2 / 48 +
        (α * ε) ^ 4 * (β * ε) ^ 4 / 576) + (1 + pb) * ra)
      ((1 + pa) * rb)
    have t3 := abs_add_le
      ((α * ε) ^ 2 * (β * ε) ^ 4 / 48 + (α * ε) ^ 4 * (β * ε) ^ 2 / 48 +
        (α * ε) ^ 4 * (β * ε) ^ 4 / 576)
      ((1 + pb) * ra)
    rw [abs_of_nonneg (by positivity : 0 ≤ (α * ε) ^ 2 * (β * ε) ^ 4 / 48 +
      (α * ε) ^ 4 * (β * ε) ^ 2 / 48 + (α * ε) ^ 4 * (β * ε) ^ 4 / 576)] at t3
    rw [abs_mul, abs_of_nonneg (by dsimp [pb]; positivity : 0 ≤ 1 + pb)] at t3
    rw [abs_mul, abs_of_nonneg (by dsimp [pa]; positivity : 0 ≤ 1 + pa)] at t2
    rw [abs_mul] at t1
    have h_rarb : |ra| * |rb| ≤ (1 / 4) * |rb| :=
      mul_le_mul_of_nonneg_right hra_quarter (abs_nonneg _)
    have h_1pb : (1 + pb) * |ra| ≤ (5 / 4) * |ra| :=
      mul_le_mul_of_nonneg_right (by linarith only [hpb_le]) (abs_nonneg _)
    have h_1pa : (1 + pa) * |rb| ≤ (5 / 4) * |rb| :=
      mul_le_mul_of_nonneg_right (by linarith only [hpa_le]) (abs_nonneg _)
    linarith only [t1, t2, t3, h_deg6, h_1pb, h_1pa, h_rarb, hra, hrb, hS6_nn]
  simp only [sub_add_cancel] at h_prod_rem
  rw [← hcosh_r] at h_prod_rem
  have h_r2_step1 : |r ^ 2 - (2 * P4 - r ^ 4 / 12)| ≤ 26 * S ^ 6 := by
    have h_id : r ^ 2 - (2 * P4 - r ^ 4 / 12) = 2 * ((Real.cosh r - (1 + P4)) - rr) := by
      dsimp [rr]; ring
    rw [h_id, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_sub_le_add_abs (Real.cosh r - (1 + P4)) rr
    linarith only [htri, h_prod_rem, hrr]
  have h_r2_coarse : |r ^ 2 - (α ^ 2 + β ^ 2) * ε ^ 2| ≤ 3 * S ^ 4 := by
    have hS4_nn : 0 ≤ S ^ 4 := by positivity
    have hP4_sub : |2 * P4 - (α ^ 2 + β ^ 2) * ε ^ 2| ≤ (1 / 2) * S ^ 4 := by
      have heq : 2 * P4 - (α ^ 2 + β ^ 2) * ε ^ 2 =
          ((α ^ 4 + 6 * α ^ 2 * β ^ 2 + β ^ 4) / 12) * ε ^ 4 := by
        dsimp [P4]; ring
      rw [heq, abs_of_nonneg (by positivity)]
      have h_poly : (α ^ 4 + 6 * α ^ 2 * β ^ 2 + β ^ 4) * ε ^ 4 ≤ 6 * S ^ 4 := by
        have h_ab4 : α ^ 4 + 6 * α ^ 2 * β ^ 2 + β ^ 4 ≤ 6 * (α + β) ^ 4 := by
          have p1 : 0 ≤ α ^ 4 := by positivity
          have p2 : 0 ≤ α ^ 3 * β := by positivity
          have p3 : 0 ≤ α ^ 2 * β ^ 2 := by positivity
          have p4 : 0 ≤ α * β ^ 3 := by positivity
          have p5 : 0 ≤ β ^ 4 := by positivity
          linarith only [p1, p2, p3, p4, p5,
            (by ring : 6 * (α + β) ^ 4 - (α ^ 4 + 6 * α ^ 2 * β ^ 2 + β ^ 4) =
              5 * α ^ 4 + 24 * (α ^ 3 * β) + 30 * (α ^ 2 * β ^ 2) + 24 * (α * β ^ 3) + 5 * β ^ 4)]
        have hm := mul_le_mul_of_nonneg_right h_ab4 (by positivity : 0 ≤ ε ^ 4)
        have hS4 : S ^ 4 = (α + β) ^ 4 * ε ^ 4 := by
          dsimp [S]
          rw [mul_pow]
          have : |ε| ^ 4 = (|ε| ^ 2) ^ 2 := by ring
          rw [this, sq_abs]; ring
        linarith only [hm, hS4,
          (by ring : (6 * (α + β) ^ 4) * ε ^ 4 = 6 * ((α + β) ^ 4 * ε ^ 4))]
      linarith only [h_poly,
        (by ring : ((α ^ 4 + 6 * α ^ 2 * β ^ 2 + β ^ 4) / 12) * ε ^ 4 =
          (1 / 12) * ((α ^ 4 + 6 * α ^ 2 * β ^ 2 + β ^ 4) * ε ^ 4))]
    have hr4_le : r ^ 4 / 12 ≤ (1 / 12) * S ^ 4 := by
      have hp := pow_le_pow_left₀ hr_nn hr_le 4
      linarith only [hp]
    have hS6_S4 : 26 * S ^ 6 ≤ (26 / 16) * S ^ 4 := by
      have hm := mul_le_mul_of_nonneg_left hS2_le (show 0 ≤ 26 * S ^ 4 by positivity)
      linarith only [hm, (by ring : 26 * S ^ 4 * S ^ 2 = 26 * S ^ 6),
        (by ring : 26 * S ^ 4 * (1 / 16) = (26 / 16) * S ^ 4)]
    have h_tri : |r ^ 2 - (α ^ 2 + β ^ 2) * ε ^ 2| ≤
        |r ^ 2 - (2 * P4 - r ^ 4 / 12)| + |2 * P4 - (α ^ 2 + β ^ 2) * ε ^ 2| + r ^ 4 / 12 := by
      have a1 := abs_add_le (r ^ 2 - (2 * P4 - r ^ 4 / 12))
        ((2 * P4 - (α ^ 2 + β ^ 2) * ε ^ 2) - r ^ 4 / 12)
      have a2 := abs_sub_le_add_abs (2 * P4 - (α ^ 2 + β ^ 2) * ε ^ 2) (r ^ 4 / 12)
      rw [abs_of_nonneg (by positivity : 0 ≤ r ^ 4 / 12)] at a2
      have heq : (r ^ 2 - (2 * P4 - r ^ 4 / 12)) +
          ((2 * P4 - (α ^ 2 + β ^ 2) * ε ^ 2) - r ^ 4 / 12) =
          r ^ 2 - (α ^ 2 + β ^ 2) * ε ^ 2 := by ring
      rw [heq] at a1
      linarith only [a1, a2]
    linarith only [h_tri, h_r2_step1, hS6_S4, hP4_sub, hr4_le, hS4_nn]
  have h_r4_diff : |r ^ 4 - ((α ^ 2 + β ^ 2) * ε ^ 2) ^ 2| ≤ 6 * S ^ 6 := by
    have hfac : r ^ 4 - ((α ^ 2 + β ^ 2) * ε ^ 2) ^ 2 =
        (r ^ 2 - (α ^ 2 + β ^ 2) * ε ^ 2) * (r ^ 2 + (α ^ 2 + β ^ 2) * ε ^ 2) := by ring
    rw [hfac, abs_mul]
    have h_sum_le : |r ^ 2 + (α ^ 2 + β ^ 2) * ε ^ 2| ≤ 2 * S ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have hr2 : r ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hr_nn hr_le 2
      have hab2 : (α ^ 2 + β ^ 2) * ε ^ 2 ≤ S ^ 2 := by
        have hS2 : S ^ 2 = (α + β) ^ 2 * ε ^ 2 := by
          dsimp [S]; rw [mul_pow, sq_abs]
        rw [hS2]
        have hab_pos : 0 < α * β := mul_pos hα hβ
        exact mul_le_mul_of_nonneg_right
          (by linarith only [hab_pos, (by ring : (α + β) ^ 2 - (α ^ 2 + β ^ 2) = 2 * (α * β))])
          (sq_nonneg ε)
      linarith only [hr2, hab2]
    calc
      |r ^ 2 - (α ^ 2 + β ^ 2) * ε ^ 2| * |r ^ 2 + (α ^ 2 + β ^ 2) * ε ^ 2|
          ≤ (3 * S ^ 4) * (2 * S ^ 2) :=
            mul_le_mul h_r2_coarse h_sum_le (abs_nonneg _) (by positivity)
      _ = 6 * S ^ 6 := by ring
  have h_alg_target :
      r ^ 2 - ((α ^ 2 + β ^ 2) * ε ^ 2 + (1 / 3) * α ^ 2 * β ^ 2 * ε ^ 4) =
        (r ^ 2 - (2 * P4 - r ^ 4 / 12)) -
        (r ^ 4 - ((α ^ 2 + β ^ 2) * ε ^ 2) ^ 2) / 12 := by
    dsimp [P4]; ring
  rw [h_alg_target]
  have h_tri := abs_sub_le_add_abs (r ^ 2 - (2 * P4 - r ^ 4 / 12))
    ((r ^ 4 - ((α ^ 2 + β ^ 2) * ε ^ 2) ^ 2) / 12)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)] at h_tri
  have h_tot_S : |r ^ 2 - (2 * P4 - r ^ 4 / 12) -
      (r ^ 4 - ((α ^ 2 + β ^ 2) * ε ^ 2) ^ 2) / 12| ≤ 40 * S ^ 6 := by
    linarith only [h_tri, h_r2_step1, h_r4_diff, hS6_nn]
  have hS_le_M : S ≤ (α + β + 1) * |ε| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg ε)
  have hS6_le : S ^ 6 ≤ (α + β + 1) ^ 6 * ε ^ 6 := by
    have h1 := pow_le_pow_left₀ hS_nn hS_le_M 6
    have he : ((α + β + 1) * |ε|) ^ 6 = (α + β + 1) ^ 6 * ε ^ 6 := by
      rw [mul_pow]
      have : |ε| ^ 6 = (|ε| ^ 2) ^ 3 := by ring
      rw [this, sq_abs]; ring
    rwa [he] at h1
  have h40 := mul_le_mul_of_nonneg_left hS6_le (by norm_num : (0 : ℝ) ≤ 40)
  linarith only [h_tot_S, h40,
    (by ring : 40 * ((α + β + 1) ^ 6 * ε ^ 6) = 40 * (α + β + 1) ^ 6 * ε ^ 6)]

private lemma tendsto_div_pow_four_of_abs_sub_le {g : ℝ → ℝ} {L₀ C δ : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hbd : ∀ ε : ℝ, ε ≠ 0 → |ε| < δ → |g ε - L₀ * ε ^ 4| ≤ C * ε ^ 6) :
    Tendsto (fun ε : ℝ => g ε / ε ^ 4) (𝓝[≠] (0 : ℝ)) (𝓝 L₀) ∧
      Tendsto (fun ε : ℝ => g ε / ε ^ 4) (𝓝[>] (0 : ℝ)) (𝓝 L₀) := by
  have h_ne : Tendsto (fun ε : ℝ => g ε / ε ^ 4) (𝓝[≠] (0 : ℝ)) (𝓝 L₀) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let rad := min δ (Real.sqrt (η / (C + 1)))
    have hrad : 0 < rad := lt_min hδ (Real.sqrt_pos.mpr (by positivity))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨rad, hrad, fun {ε} hdist hne => ?_⟩
    simp only [Set.mem_compl_singleton_iff] at hne
    rw [Real.dist_eq, sub_zero] at hdist
    have hε_lt_δ : |ε| < δ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hε_lt_sq : |ε| < Real.sqrt (η / (C + 1)) := lt_of_lt_of_le hdist (min_le_right _ _)
    have hε2_lt : ε ^ 2 < η / (C + 1) := by
      rw [← sq_abs]
      have h1 := mul_self_lt_mul_self (abs_nonneg ε) hε_lt_sq
      rwa [← sq, Real.mul_self_sqrt (by positivity)] at h1
    have hε4_pos : 0 < ε ^ 4 := by
      have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hne
      nlinarith
    rw [Real.dist_eq]
    have h_quot : g ε / ε ^ 4 - L₀ = (g ε - L₀ * ε ^ 4) / ε ^ 4 := by
      field_simp [hε4_pos.ne']
    rw [h_quot, abs_div, abs_of_pos hε4_pos]
    have h_div := div_le_div_of_nonneg_right (hbd ε hne hε_lt_δ) hε4_pos.le
    have h_simp : (C * ε ^ 6) / ε ^ 4 = C * ε ^ 2 := by
      field_simp [hε4_pos.ne']
    rw [h_simp] at h_div
    have h_c_lt : (C + 1) * ε ^ 2 < η := by
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity)).mp hε2_lt
    have hε2_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
    linarith only [h_div, h_c_lt, hε2_nn]
  refine ⟨h_ne, h_ne.mono_left (nhdsWithin_mono 0 fun x hx => ?_)⟩
  exact ne_of_gt hx

private def pauliUpperRemConst (z u : ℝ) : ℝ :=
  24 + 20 * z ^ 2 * (u + 1) ^ 6 + (z ^ 2 * 40 * (u + 1) ^ 6 + u ^ 2)

private lemma pauliUpperRemConst_nonneg {z u : ℝ} (hu : 0 ≤ u) :
    0 ≤ pauliUpperRemConst z u := by
  unfold pauliUpperRemConst
  positivity

/-- **Exact Sharp Fourth-Order Upper Asymptotic Law on the Noncommuting Pauli Qubit**:
For `0 < s < 1` (`q = 1 - s`) and `a, b > 0`, with `z = max(s / a, q / b)` and `u = 1 / z`:
1. `(1 / 6) u^2 s^2 q^2 = (1 / 6) min(q^2 a^2, s^2 b^2)`;
2. As `ε → 0` (both two-sided `ε ≠ 0` and one-sided `ε ↓ 0`),
   `(log F(ε) - log L(ε)) / ε^4 → (1 / 6) u^2 s^2 q^2`,
   establishing dimension-free sharpness of the upper `Θ(min(a^2, b^2))` law on a single fixed
   `2 × 2` noncommuting qubit family. -/
theorem tendsto_pauli_upper_fourth_order
    {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hb : 0 < b) :
    let q := 1 - s
    let z := max (s / a) (q / b)
    let u := 1 / z
    (1 / 6 : ℝ) * u ^ 2 * s ^ 2 * q ^ 2 = (1 / 6 : ℝ) * min (q ^ 2 * a ^ 2) (s ^ 2 * b ^ 2) ∧
      Tendsto (fun ε : ℝ =>
        (Real.log (upperSandwichedTrace s a b (pauliP ε) (pauliQ ε)) -
          Real.log (logEuclideanTrace s (pauliP ε) (pauliQ ε))) / ε ^ 4)
        (𝓝[≠] (0 : ℝ)) (𝓝 ((1 / 6 : ℝ) * u ^ 2 * s ^ 2 * q ^ 2)) ∧
      Tendsto (fun ε : ℝ =>
        (Real.log (upperSandwichedTrace s a b (pauliP ε) (pauliQ ε)) -
          Real.log (logEuclideanTrace s (pauliP ε) (pauliQ ε))) / ε ^ 4)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 6 : ℝ) * u ^ 2 * s ^ 2 * q ^ 2)) := by
  intro q z u
  have hq : 0 < q := sub_pos.mpr hs1
  have hz : 0 < z := lt_max_of_lt_left (div_pos hs0 ha)
  have hu : 0 < u := one_div_pos.mpr hz
  have hzu : z * u = 1 := mul_one_div_cancel hz.ne'
  -- First prove `(1 / 6) u^2 s^2 q^2 = (1 / 6) min(q^2 a^2, s^2 b^2)`
  have h_min_eq : (1 / 6 : ℝ) * u ^ 2 * s ^ 2 * q ^ 2 =
      (1 / 6 : ℝ) * min (q ^ 2 * a ^ 2) (s ^ 2 * b ^ 2) := by
    have hu_min : u = min (a / s) (b / q) := by
      dsimp [u, z]
      rcases le_total (s / a) (q / b) with hle | hge
      · rw [max_eq_right hle]
        have hba : b / q ≤ a / s := by
          rw [div_le_div_iff₀ hq hs0]
          have h1 := (div_le_div_iff₀ ha hb).mp hle
          linarith only [h1]
        rw [min_eq_right hba, one_div_div]
      · rw [max_eq_left hge]
        have hab : a / s ≤ b / q := by
          rw [div_le_div_iff₀ hs0 hq]
          have h1 := (div_le_div_iff₀ hb ha).mp hge
          linarith only [h1]
        rw [min_eq_left hab, one_div_div]
    rcases le_total (a / s) (b / q) with hle | hge
    · have hu_val : u = a / s := by rw [hu_min, min_eq_left hle]
      have hsq_le : q ^ 2 * a ^ 2 ≤ s ^ 2 * b ^ 2 := by
        have h1 : a * q ≤ b * s := (div_le_div_iff₀ hs0 hq).mp hle
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        linarith only [h2, (by ring : (a * q) ^ 2 = q ^ 2 * a ^ 2),
          (by ring : (b * s) ^ 2 = s ^ 2 * b ^ 2)]
      rw [min_eq_left hsq_le, hu_val]
      field_simp [hs0.ne']
    · have hu_val : u = b / q := by rw [hu_min, min_eq_right hge]
      have hsq_ge : s ^ 2 * b ^ 2 ≤ q ^ 2 * a ^ 2 := by
        have h1 : b * s ≤ a * q := (div_le_div_iff₀ hq hs0).mp hge
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        linarith only [h2, (by ring : (a * q) ^ 2 = q ^ 2 * a ^ 2),
          (by ring : (b * s) ^ 2 = s ^ 2 * b ^ 2)]
      rw [min_eq_right hsq_ge, hu_val]
      field_simp [hq.ne']
  refine ⟨h_min_eq, ?_⟩
  -- Prove explicit `O(ε^6)` bound for small `|ε| < δ`
  let δ := min (1 / 4 : ℝ) (1 / (4 * (u + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hC_nn : 0 ≤ pauliUpperRemConst z u := pauliUpperRemConst_nonneg hu.le
  refine tendsto_div_pow_four_of_abs_sub_le hδ hC_nn fun ε _hne hε_lt => ?_
  have hε_quarter : |ε| ≤ 1 / 4 := (lt_of_lt_of_le hε_lt (min_le_left _ _)).le
  have h_u_small : (u * s + u * q) * |ε| ≤ 1 / 4 := by
    have hsq1 : u * s + u * q = u := by dsimp [q]; ring
    rw [hsq1]
    have h1 : |ε| ≤ 1 / (4 * (u + 1)) := (lt_of_lt_of_le hε_lt (min_le_right _ _)).le
    have h2 : u * |ε| ≤ (u + 1) * (1 / (4 * (u + 1))) :=
      mul_le_mul (by linarith only) h1 (abs_nonneg ε) (by positivity)
    have h3 : (u + 1) * (1 / (4 * (u + 1))) = 1 / 4 := by
      field_simp [(by positivity : u + 1 ≠ 0)]
    linarith only [h2, h3]
  obtain ⟨_, hF_closed⟩ := pauli_upperSandwiched_closed_form hs0 hs1 ha hb ε
  have hL_closed := (pauli_logEuclidean_closed_form s ε).2
  rw [hF_closed, hL_closed]
  let r_F := arcosh (Real.cosh (u * s * ε) * Real.cosh (u * q * ε))
  obtain ⟨hrF_nn, hrF_le, hrF_taylor⟩ :=
    arcosh_prod_cosh_sq_taylor6 (mul_pos hu hs0) (mul_pos hu hq) h_u_small
  have hsq_le_one : s ^ 2 + q ^ 2 ≤ 1 := by
    have hs_q : (s + q) ^ 2 = 1 := by
      have h1 : s + q = 1 := by dsimp [q]; ring
      rw [h1]; norm_num
    have hsq_pos : 0 < s * q := mul_pos hs0 hq
    linarith only [hs_q, hsq_pos, (by ring : (s + q) ^ 2 - (s ^ 2 + q ^ 2) = 2 * (s * q))]
  have hzrF_le_abs : z * r_F ≤ |ε| := by
    have hm := mul_le_mul_of_nonneg_left hrF_le hz.le
    have h2 : z * ((u * s + u * q) * |ε|) = |ε| := by
      have : z * (u * s + u * q) = (z * u) * (s + q) := by ring
      have hs_q : s + q = 1 := by dsimp [q]; ring
      calc
        z * ((u * s + u * q) * |ε|) = (z * (u * s + u * q)) * |ε| := by ring
        _ = |ε| := by rw [this, hzu, hs_q]; ring
    rwa [h2] at hm
  have hzrF_abs : |z * r_F| ≤ 1 / 4 := by
    rw [abs_of_nonneg (mul_nonneg hz.le hrF_nn)]
    exact le_trans hzrF_le_abs hε_quarter
  let w_L := ε * Real.sqrt (s ^ 2 + q ^ 2)
  have hwL_sq : w_L ^ 2 = (s ^ 2 + q ^ 2) * ε ^ 2 := by
    dsimp [w_L]
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  have hwL_abs : |w_L| ≤ 1 / 4 := by
    have h_sqrt_le1 : Real.sqrt (s ^ 2 + q ^ 2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hsq_le_one
    dsimp [w_L]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      |ε| * Real.sqrt (s ^ 2 + q ^ 2) ≤ (1 / 4) * 1 :=
        mul_le_mul hε_quarter h_sqrt_le1 (Real.sqrt_nonneg _) (by norm_num)
      _ = 1 / 4 := mul_one _
  have hlogF_t := log_two_cosh_taylor6 hzrF_abs
  have hlogL_t := log_two_cosh_taylor6 hwL_abs
  have hzrF6 : (z * r_F) ^ 6 ≤ ε ^ 6 := by
    have hp := pow_le_pow_left₀ (mul_nonneg hz.le hrF_nn) hzrF_le_abs 6
    have he : |ε| ^ 6 = ε ^ 6 := by
      have : |ε| ^ 6 = (|ε| ^ 2) ^ 3 := by ring
      rw [this, sq_abs]; ring
    rwa [he] at hp
  have hwL2_le : w_L ^ 2 ≤ ε ^ 2 := by
    rw [hwL_sq]
    exact mul_le_of_le_one_left' (sq_nonneg ε) hsq_le_one
  have hwL6 : w_L ^ 6 ≤ ε ^ 6 := by
    have hp := pow_le_pow_left₀ (sq_nonneg w_L) hwL2_le 3
    linarith only [hp, (by ring : (w_L ^ 2) ^ 3 = w_L ^ 6), (by ring : (ε ^ 2) ^ 3 = ε ^ 6)]
  -- Multiply `hrF_taylor` by `z^2`
  have hzrF_sq_taylor :
      |(z * r_F) ^ 2 - ((s ^ 2 + q ^ 2) * ε ^ 2 + (1 / 3) * u ^ 2 * s ^ 2 * q ^ 2 * ε ^ 4)| ≤
        z ^ 2 * 40 * (u + 1) ^ 6 * ε ^ 6 := by
    have hm := mul_le_mul_of_nonneg_left hrF_taylor (sq_nonneg z)
    have hlhs : z ^ 2 * |r_F ^ 2 - (((u * s) ^ 2 + (u * q) ^ 2) * ε ^ 2 +
        (1 / 3) * (u * s) ^ 2 * (u * q) ^ 2 * ε ^ 4)| =
        |(z * r_F) ^ 2 - ((s ^ 2 + q ^ 2) * ε ^ 2 + (1 / 3) * u ^ 2 * s ^ 2 * q ^ 2 * ε ^ 4)| := by
      rw [← abs_of_nonneg (sq_nonneg z), ← abs_mul]
      congr 1
      have hzu2 : z ^ 2 * u ^ 2 = 1 := by
        have : z ^ 2 * u ^ 2 = (z * u) ^ 2 := by ring
        rw [this, hzu, one_pow]
      have hzu4 : z ^ 2 * u ^ 4 = u ^ 2 := by
        calc
          z ^ 2 * u ^ 4 = (z ^ 2 * u ^ 2) * u ^ 2 := by ring
          _ = u ^ 2 := by rw [hzu2, one_mul]
      calc
        z ^ 2 * (r_F ^ 2 - (((u * s) ^ 2 + (u * q) ^ 2) * ε ^ 2 +
            (1 / 3) * (u * s) ^ 2 * (u * q) ^ 2 * ε ^ 4))
            = (z * r_F) ^ 2 - ((z ^ 2 * u ^ 2) * (s ^ 2 + q ^ 2) * ε ^ 2 +
                (1 / 3) * (z ^ 2 * u ^ 4) * s ^ 2 * q ^ 2 * ε ^ 4) := by ring
        _ = (z * r_F) ^ 2 - ((s ^ 2 + q ^ 2) * ε ^ 2 +
              (1 / 3) * u ^ 2 * s ^ 2 * q ^ 2 * ε ^ 4) := by rw [hzu2, hzu4]; ring
    have hsq1 : u * s + u * q + 1 = u + 1 := by dsimp [q]; ring
    rw [hlhs, hsq1] at hm
    linarith only [hm,
      (by ring : z ^ 2 * (40 * (u + 1) ^ 6 * ε ^ 6) = z ^ 2 * 40 * (u + 1) ^ 6 * ε ^ 6)]
  -- Bound `|(z * r_F)^4 - w_L^4|` by `O(ε^6)`
  have hzrF_pow4_diff :
      |(z * r_F) ^ 4 - w_L ^ 4| ≤
        2 * (z ^ 2 * 40 * (u + 1) ^ 6 + u ^ 2) * ε ^ 6 := by
    have hfac : (z * r_F) ^ 4 - w_L ^ 4 =
        ((z * r_F) ^ 2 - w_L ^ 2) * ((z * r_F) ^ 2 + w_L ^ 2) := by ring
    rw [hfac, abs_mul]
    have h_sum_2 : |(z * r_F) ^ 2 + w_L ^ 2| ≤ 2 * ε ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : (z * r_F) ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs (z * r_F), ← sq_abs ε]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [abs_of_nonneg (mul_nonneg hz.le hrF_nn)]
        exact hzrF_le_abs
      linarith only [h1, hwL2_le]
    have h_diff_2 : |(z * r_F) ^ 2 - w_L ^ 2| ≤ (z ^ 2 * 40 * (u + 1) ^ 6 + u ^ 2) * ε ^ 4 := by
      rw [hwL_sq]
      have h_sp : (z * r_F) ^ 2 - (s ^ 2 + q ^ 2) * ε ^ 2 =
          ((z * r_F) ^ 2 - ((s ^ 2 + q ^ 2) * ε ^ 2 + (1 / 3) * u ^ 2 * s ^ 2 * q ^ 2 * ε ^ 4)) +
          (1 / 3) * u ^ 2 * s ^ 2 * q ^ 2 * ε ^ 4 := by ring
      rw [h_sp]
      have ha_tri := abs_add_le
        ((z * r_F) ^ 2 - ((s ^ 2 + q ^ 2) * ε ^ 2 + (1 / 3) * u ^ 2 * s ^ 2 * q ^ 2 * ε ^ 4))
        ((1 / 3) * u ^ 2 * s ^ 2 * q ^ 2 * ε ^ 4)
      rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 3) * u ^ 2 * s ^ 2 * q ^ 2 * ε ^ 4)] at ha_tri
      have hε6_4 : ε ^ 6 ≤ ε ^ 4 := by
        have hε2_1 : ε ^ 2 ≤ 1 := by
          rw [← sq_abs]
          exact le_trans (pow_le_pow_left₀ (abs_nonneg ε) hε_quarter 2) (by norm_num)
        have hm := mul_le_mul_of_nonneg_left hε2_1 (show 0 ≤ ε ^ 4 by positivity)
        linarith only [hm, (by ring : ε ^ 4 * ε ^ 2 = ε ^ 6)]
      have hsq_1 : (1 / 3) * u ^ 2 * s ^ 2 * q ^ 2 ≤ u ^ 2 := by
        have hs1' : s ^ 2 ≤ 1 := pow_le_one' 2 hs0.le hs1.le
        have hq1' : q ^ 2 ≤ 1 := pow_le_one' 2 hq.le (by dsimp [q]; linarith only [hs0])
        have hsq_le1 : s ^ 2 * q ^ 2 ≤ 1 := by
          simpa using mul_le_mul hs1' hq1' (sq_nonneg q) zero_le_one
        have hu_mul := mul_le_mul_of_nonneg_left hsq_le1 (sq_nonneg u)
        have hu_nn : 0 ≤ u ^ 2 := sq_nonneg u
        linarith only [hu_mul, hu_nn,
          (by ring : u ^ 2 * (s ^ 2 * q ^ 2) = u ^ 2 * s ^ 2 * q ^ 2),
          (by ring : u ^ 2 * 1 = u ^ 2)]
      have hm1 := mul_le_mul_of_nonneg_left hε6_4
        (show 0 ≤ z ^ 2 * 40 * (u + 1) ^ 6 by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hsq_1 (show 0 ≤ ε ^ 4 by positivity)
      linarith only [ha_tri, hzrF_sq_taylor, hm1, hm2,
        (by ring : z ^ 2 * 40 * (u + 1) ^ 6 * ε ^ 6 = (z ^ 2 * 40 * (u + 1) ^ 6) * ε ^ 6),
        (by ring : (z ^ 2 * 40 * (u + 1) ^ 6 + u ^ 2) * ε ^ 4 =
          (z ^ 2 * 40 * (u + 1) ^ 6) * ε ^ 4 + u ^ 2 * ε ^ 4),
        (by ring : (1 / 3) * u ^ 2 * s ^ 2 * q ^ 2 * ε ^ 4 =
          ((1 / 3) * u ^ 2 * s ^ 2 * q ^ 2) * ε ^ 4)]
    calc
      |(z * r_F) ^ 2 - w_L ^ 2| * |(z * r_F) ^ 2 + w_L ^ 2|
          ≤ ((z ^ 2 * 40 * (u + 1) ^ 6 + u ^ 2) * ε ^ 4) * (2 * ε ^ 2) :=
            mul_le_mul h_diff_2 h_sum_2 (abs_nonneg _) (by positivity)
      _ = 2 * (z ^ 2 * 40 * (u + 1) ^ 6 + u ^ 2) * ε ^ 6 := by ring
  -- Assemble `log(2 cosh(z r_F)) - log(2 cosh w_L) - (1 / 6) u^2 s^2 q^2 ε^4`
  have h_decomp :
      (Real.log (2 * Real.cosh (z * r_F)) - Real.log (2 * Real.cosh w_L)) -
        ((1 / 6 : ℝ) * u ^ 2 * s ^ 2 * q ^ 2) * ε ^ 4 =
      (Real.log (2 * Real.cosh (z * r_F)) -
        (Real.log 2 + (z * r_F) ^ 2 / 2 - (z * r_F) ^ 4 / 12)) -
      (Real.log (2 * Real.cosh w_L) -
        (Real.log 2 + w_L ^ 2 / 2 - w_L ^ 4 / 12)) +
      (1 / 2 : ℝ) * ((z * r_F) ^ 2 -
        ((s ^ 2 + q ^ 2) * ε ^ 2 + (1 / 3) * u ^ 2 * s ^ 2 * q ^ 2 * ε ^ 4)) -
      ((z * r_F) ^ 4 - w_L ^ 4) / 12 := by
    rw [hwL_sq]
    ring
  rw [h_decomp]
  have t1 := abs_sub_le_add_abs
    ((Real.log (2 * Real.cosh (z * r_F)) -
      (Real.log 2 + (z * r_F) ^ 2 / 2 - (z * r_F) ^ 4 / 12)) -
    (Real.log (2 * Real.cosh w_L) -
      (Real.log 2 + w_L ^ 2 / 2 - w_L ^ 4 / 12)) +
    (1 / 2 : ℝ) * ((z * r_F) ^ 2 -
      ((s ^ 2 + q ^ 2) * ε ^ 2 + (1 / 3) * u ^ 2 * s ^ 2 * q ^ 2 * ε ^ 4)))
    (((z * r_F) ^ 4 - w_L ^ 4) / 12)
  have t2 := abs_add_le
    ((Real.log (2 * Real.cosh (z * r_F)) -
      (Real.log 2 + (z * r_F) ^ 2 / 2 - (z * r_F) ^ 4 / 12)) -
    (Real.log (2 * Real.cosh w_L) -
      (Real.log 2 + w_L ^ 2 / 2 - w_L ^ 4 / 12)))
    ((1 / 2 : ℝ) * ((z * r_F) ^ 2 -
      ((s ^ 2 + q ^ 2) * ε ^ 2 + (1 / 3) * u ^ 2 * s ^ 2 * q ^ 2 * ε ^ 4)))
  have t3 := abs_sub_le_add_abs
    (Real.log (2 * Real.cosh (z * r_F)) -
      (Real.log 2 + (z * r_F) ^ 2 / 2 - (z * r_F) ^ 4 / 12))
    (Real.log (2 * Real.cosh w_L) -
      (Real.log 2 + w_L ^ 2 / 2 - w_L ^ 4 / 12))
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)] at t1
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at t2
  have hlogF_e6 : |Real.log (2 * Real.cosh (z * r_F)) -
      (Real.log 2 + (z * r_F) ^ 2 / 2 - (z * r_F) ^ 4 / 12)| ≤ 12 * ε ^ 6 :=
    le_trans hlogF_t (mul_le_mul_of_nonneg_left hzrF6 (by norm_num))
  have hlogL_e6 : |Real.log (2 * Real.cosh w_L) -
      (Real.log 2 + w_L ^ 2 / 2 - w_L ^ 4 / 12)| ≤ 12 * ε ^ 6 :=
    le_trans hlogL_t (mul_le_mul_of_nonneg_left hwL6 (by norm_num))
  have hC_ge : 24 + 20 * z ^ 2 * (u + 1) ^ 6 +
      (1 / 6) * (z ^ 2 * 40 * (u + 1) ^ 6 + u ^ 2) ≤ pauliUpperRemConst z u := by
    unfold pauliUpperRemConst
    have hX_nn : 0 ≤ z ^ 2 * 40 * (u + 1) ^ 6 + u ^ 2 := by positivity
    linarith only [hX_nn]
  have h_mul := mul_le_mul_of_nonneg_right hC_ge (show 0 ≤ ε ^ 6 by positivity)
  linarith only [t1, t2, t3, hlogF_e6, hlogL_e6, hzrF_sq_taylor, hzrF_pow4_diff, h_mul,
    (by ring : (24 + 20 * z ^ 2 * (u + 1) ^ 6 +
        (1 / 6) * (z ^ 2 * 40 * (u + 1) ^ 6 + u ^ 2)) * ε ^ 6 =
      12 * ε ^ 6 + 12 * ε ^ 6 + (1 / 2) * (z ^ 2 * 40 * (u + 1) ^ 6 * ε ^ 6) +
        (2 * (z ^ 2 * 40 * (u + 1) ^ 6 + u ^ 2) * ε ^ 6) / 12)]

private lemma pauli_fourth_order_poly_id (T θ a b ε : ℝ) :
    let r2_lead := (a ^ 2 + b ^ 2) * ε ^ 2
    let r2_full := (a ^ 2 + b ^ 2) * ε ^ 2 + (1 / 3) * a ^ 2 * b ^ 2 * ε ^ 4
    let c2 := ((1 - θ) * a) ^ 2 + (θ * b) ^ 2
    let s := T * (1 - θ) * a
    let q := T * θ * b
    T ^ 2 * (2 * (
      (1 - θ) * (1 + ((1 - θ) ^ 2 * r2_full) / 6 + ((1 - θ) ^ 4 * r2_lead ^ 2) / 120 +
        (a * ε) ^ 2 / 2 + ((1 - θ) ^ 2 * r2_lead * (a * ε) ^ 2) / 12 + (a * ε) ^ 4 / 24) +
      θ * (1 + (θ ^ 2 * r2_full) / 6 + (θ ^ 4 * r2_lead ^ 2) / 120 +
        (b * ε) ^ 2 / 2 + (θ ^ 2 * r2_lead * (b * ε) ^ 2) / 12 + (b * ε) ^ 4 / 24) -
      (1 + r2_full / 6 + r2_lead ^ 2 / 120 + (r2_lead * (c2 * ε ^ 2)) / 12 +
        (c2 * ε ^ 2) ^ 2 / 24))) =
    (s ^ 2 + q ^ 2) * ε ^ 2 - (2 / 3) * s * q * a * b * ε ^ 4 := by
  dsimp only
  ring

private def pauliLowerRemConst (T M : ℝ) : ℝ :=
  10000 * (T + 1) ^ 6 * M ^ 12

private lemma pauliLowerRemConst_nonneg {T M : ℝ} (hT : 0 ≤ T) (_hM : 0 ≤ M) :
    0 ≤ pauliLowerRemConst T M := by
  unfold pauliLowerRemConst
  positivity

private lemma cosh_le_cosh_of_abs_le {x y : ℝ} (hxy : |x| ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  have hx : Real.cosh x = Real.cosh |x| := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.cosh_neg]
  rw [hx]
  have hd : y = |x| + (y - |x|) := by ring
  rw [hd, Real.cosh_add]
  have hc1 : 1 ≤ Real.cosh (y - |x|) := Real.one_le_cosh _
  have hs1 : 0 ≤ Real.sinh |x| := Real.sinh_nonneg_iff.mpr (abs_nonneg x)
  have hs2 : 0 ≤ Real.sinh (y - |x|) := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hxy)
  have hm1 := mul_le_mul_of_nonneg_left hc1 (Real.cosh_pos |x|).le
  have hm2 := mul_nonneg hs1 hs2
  linarith only [hm1, hm2, (by ring : Real.cosh |x| * 1 = Real.cosh |x|)]

set_option maxHeartbeats 800000 in
private lemma pauli_lower_sixth_order_bound
    {s q a b T θ M ε : ℝ}
    (hs0 : 0 < s) (hq : 0 < q) (hsq1 : s + q = 1)
    (ha : 0 < a) (hb : 0 < b)
    (hT : 0 < T) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hTθ : T * θ = q / b) (hT1mθ : T * (1 - θ) = s / a)
    (hM_def : M = a + b + 1)
    (hε_ne : ε ≠ 0) (hε_quarter : |ε| ≤ 1 / 4)
    (hε_TM : (T + 1) * M * |ε| ≤ 1 / 4)
    {c_G : ℝ}
    (hc_G_def : c_G =
      (Real.sinh ((1 - θ) * arcosh (Real.cosh (a * ε) * Real.cosh (b * ε))) * Real.cosh (a * ε) +
        Real.sinh (θ * arcosh (Real.cosh (a * ε) * Real.cosh (b * ε))) * Real.cosh (b * ε)) /
        Real.sinh (arcosh (Real.cosh (a * ε) * Real.cosh (b * ε))))
    (hcG_ge1 : 1 ≤ c_G) :
    |(Real.log (2 * Real.cosh (T * arcosh c_G)) -
        Real.log (2 * Real.cosh (ε * Real.sqrt (s ^ 2 + q ^ 2)))) -
      (-(1 / 3 : ℝ) * s * q * a * b) * ε ^ 4| ≤
      pauliLowerRemConst T M * ε ^ 6 := by
  have hM_ge1 : 1 ≤ M := by rw [hM_def]; linarith only [ha, hb]
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have habM : a + b ≤ M := by rw [hM_def]; linarith only
  have haM : a ≤ M := by rw [hM_def]; linarith only [hb]
  have hbM : b ≤ M := by rw [hM_def]; linarith only [ha]
  have hMε_le : M * |ε| ≤ 1 / 4 := by
    have h1 : 1 * (M * |ε|) ≤ (T + 1) * (M * |ε|) :=
      mul_le_mul_of_nonneg_right (by linarith only [hT]) (by positivity)
    linarith only [h1, hε_TM, (by ring : (T + 1) * (M * |ε|) = (T + 1) * M * |ε|)]
  have hab_small : (a + b) * |ε| ≤ 1 / 4 :=
    le_trans (mul_le_mul_of_nonneg_right habM (abs_nonneg ε)) hMε_le
  let r_G := arcosh (Real.cosh (a * ε) * Real.cosh (b * ε))
  let ρ_G := arcosh c_G
  obtain ⟨hrG_pos, _, _⟩ := pauli_opGeomMean_closed_form ha hb θ hε_ne
  obtain ⟨_, hrG_le, hrG_taylor⟩ := arcosh_prod_cosh_sq_taylor6 ha hb hab_small
  rw [← hM_def] at hrG_taylor
  have hρG_nn : 0 ≤ ρ_G := arcosh_nonneg hcG_ge1
  -- Show `ρ_G ≤ (a + b) * |ε|` via superadditivity of `sinh` on `[0, ∞)`
  have hρG_le : ρ_G ≤ (a + b) * |ε| := by
    refine arcosh_le_of_cosh_le hcG_ge1 (by positivity) ?_
    have hsinh_pos : 0 < Real.sinh r_G := Real.sinh_pos_iff.mpr hrG_pos
    have hs1_nn : 0 ≤ Real.sinh ((1 - θ) * r_G) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg (sub_pos.mpr hθ1).le hrG_pos.le)
    have hs2_nn : 0 ≤ Real.sinh (θ * r_G) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg hθ0.le hrG_pos.le)
    have h_sinh_super : Real.sinh ((1 - θ) * r_G) + Real.sinh (θ * r_G) ≤ Real.sinh r_G := by
      have h_split : r_G = (1 - θ) * r_G + θ * r_G := by ring
      conv_rhs => rw [h_split]
      rw [Real.sinh_add]
      have hc1_ge1 : 1 ≤ Real.cosh ((1 - θ) * r_G) := Real.one_le_cosh _
      have hc2_ge1 : 1 ≤ Real.cosh (θ * r_G) := Real.one_le_cosh _
      have m1 := mul_le_mul_of_nonneg_left hc2_ge1 hs1_nn
      have m2 := mul_le_mul_of_nonneg_right hc1_ge1 hs2_nn
      linarith only [m1, m2,
        (by ring : Real.sinh ((1 - θ) * r_G) * 1 = Real.sinh ((1 - θ) * r_G)),
        (by ring : 1 * Real.sinh (θ * r_G) = Real.sinh (θ * r_G))]
    have h_cosh_a : Real.cosh (a * ε) ≤ Real.cosh ((a + b) * |ε|) := by
      refine cosh_le_cosh_of_abs_le ?_
      rw [abs_mul, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_right (by linarith only [hb]) (abs_nonneg ε)
    have h_cosh_b : Real.cosh (b * ε) ≤ Real.cosh ((a + b) * |ε|) := by
      refine cosh_le_cosh_of_abs_le ?_
      rw [abs_mul, abs_of_pos hb]
      exact mul_le_mul_of_nonneg_right (by linarith only [ha]) (abs_nonneg ε)
    rw [hc_G_def, div_le_iff₀ hsinh_pos]
    change Real.sinh ((1 - θ) * r_G) * Real.cosh (a * ε) +
      Real.sinh (θ * r_G) * Real.cosh (b * ε) ≤ _
    have hm1 := mul_le_mul_of_nonneg_left h_cosh_a hs1_nn
    have hm2 := mul_le_mul_of_nonneg_left h_cosh_b hs2_nn
    have hm3 := mul_le_mul_of_nonneg_right h_sinh_super (Real.cosh_pos ((a + b) * |ε|)).le
    linarith only [hm1, hm2, hm3,
      (by ring : (Real.sinh ((1 - θ) * r_G) + Real.sinh (θ * r_G)) * Real.cosh ((a + b) * |ε|) =
        Real.sinh ((1 - θ) * r_G) * Real.cosh ((a + b) * |ε|) +
          Real.sinh (θ * r_G) * Real.cosh ((a + b) * |ε|))]
  have hρG_M_raw : ρ_G ≤ M * |ε| :=
    le_trans hρG_le (mul_le_mul_of_nonneg_right habM (abs_nonneg ε))
  have hrG_M_raw : r_G ≤ M * |ε| :=
    le_trans hrG_le (mul_le_mul_of_nonneg_right habM (abs_nonneg ε))
  have hTρ_le_TM : T * ρ_G ≤ (T + 1) * M * |ε| := by
    have h1 : T * ρ_G ≤ T * (M * |ε|) := mul_le_mul_of_nonneg_left hρG_M_raw hT.le
    have h2 : T * (M * |ε|) ≤ (T + 1) * (M * |ε|) :=
      mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
    linarith only [h1, h2, (by ring : (T + 1) * (M * |ε|) = (T + 1) * M * |ε|)]
  have hTρ_abs : |T * ρ_G| ≤ 1 / 4 := by
    rw [abs_of_nonneg (mul_nonneg hT.le hρG_nn)]
    exact le_trans hTρ_le_TM hε_TM
  -- Division-free hyperbolic sine interpolation identity
  have hcosh_ρ : Real.cosh ρ_G = c_G := cosh_arcosh hcG_ge1
  have h_interp_id :
      (Real.sinh r_G / r_G) * Real.cosh ρ_G =
        (1 - θ) * (Real.sinh ((1 - θ) * r_G) / ((1 - θ) * r_G)) * Real.cosh (a * ε) +
        θ * (Real.sinh (θ * r_G) / (θ * r_G)) * Real.cosh (b * ε) := by
    rw [hcosh_ρ, hc_G_def]
    change (Real.sinh r_G / r_G) *
      ((Real.sinh ((1 - θ) * r_G) * Real.cosh (a * ε) +
        Real.sinh (θ * r_G) * Real.cosh (b * ε)) / Real.sinh r_G) = _
    have hsinh_ne : Real.sinh r_G ≠ 0 := (Real.sinh_pos_iff.mpr hrG_pos).ne'
    have h1mθ_ne : 1 - θ ≠ 0 := (sub_pos.mpr hθ1).ne'
    field_simp [hsinh_ne, hrG_pos.ne', h1mθ_ne, hθ0.ne']
  -- Taylor expansions of all 6 factors up to `O(M^6 ε^6)`
  have hM6_le : (M * |ε|) ^ 6 = M ^ 6 * ε ^ 6 := by
    rw [mul_pow]
    have : |ε| ^ 6 = (|ε| ^ 2) ^ 3 := by ring
    rw [this, sq_abs]; ring
  have h_pow6_M : ∀ {u : ℝ}, |u| ≤ M * |ε| → u ^ 6 ≤ M ^ 6 * ε ^ 6 := by
    intro u hu
    have hp := pow_le_pow_left₀ (abs_nonneg u) hu 6
    have he : |u| ^ 6 = u ^ 6 := by
      have : |u| ^ 6 = (|u| ^ 2) ^ 3 := by ring
      rw [this, sq_abs]; ring
    rwa [he, hM6_le] at hp
  have hrG_M : |r_G| ≤ M * |ε| := by rw [abs_of_pos hrG_pos]; exact hrG_M_raw
  have hρG_M : |ρ_G| ≤ M * |ε| := by rw [abs_of_nonneg hρG_nn]; exact hρG_M_raw
  have h1rG_M_raw : (1 - θ) * r_G ≤ M * |ε| :=
    le_trans (mul_le_of_le_one_left' hrG_pos.le (by linarith only [hθ0])) hrG_M_raw
  have h1rG_M : |(1 - θ) * r_G| ≤ M * |ε| := by
    rw [abs_of_pos (mul_pos (sub_pos.mpr hθ1) hrG_pos)]; exact h1rG_M_raw
  have hθrG_M_raw : θ * r_G ≤ M * |ε| :=
    le_trans (mul_le_of_le_one_left' hrG_pos.le hθ1.le) hrG_M_raw
  have hθrG_M : |θ * r_G| ≤ M * |ε| := by
    rw [abs_of_pos (mul_pos hθ0 hrG_pos)]; exact hθrG_M_raw
  have haε_M : |a * ε| ≤ M * |ε| := by
    rw [abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_right haM (abs_nonneg ε)
  have hbε_M : |b * ε| ≤ M * |ε| := by
    rw [abs_mul, abs_of_pos hb]; exact mul_le_mul_of_nonneg_right hbM (abs_nonneg ε)
  let sr0 := 1 + r_G ^ 2 / 6 + r_G ^ 4 / 120
  let cρ0 := 1 + ρ_G ^ 2 / 2 + ρ_G ^ 4 / 24
  let s10 := 1 + ((1 - θ) * r_G) ^ 2 / 6 + ((1 - θ) * r_G) ^ 4 / 120
  let s20 := 1 + (θ * r_G) ^ 2 / 6 + (θ * r_G) ^ 4 / 120
  let ca0 := 1 + (a * ε) ^ 2 / 2 + (a * ε) ^ 4 / 24
  let cb0 := 1 + (b * ε) ^ 2 / 2 + (b * ε) ^ 4 / 24
  have h_sr : |Real.sinh r_G / r_G - sr0| ≤ 3 * M ^ 6 * ε ^ 6 := by
    have h1 := (cosh_sinh_taylor6 (le_trans hrG_M (by linarith only [hMε_le]))).2 hrG_pos.ne'
    have h2 := mul_le_mul_of_nonneg_left (h_pow6_M hrG_M) (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [h1, h2, (by ring : 3 * (M ^ 6 * ε ^ 6) = 3 * M ^ 6 * ε ^ 6)]
  have h_cρ : |Real.cosh ρ_G - cρ0| ≤ 3 * M ^ 6 * ε ^ 6 := by
    have h1 := (cosh_sinh_taylor6 (le_trans hρG_M (by linarith only [hMε_le]))).1
    have h2 := mul_le_mul_of_nonneg_left (h_pow6_M hρG_M) (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [h1, h2, (by ring : 3 * (M ^ 6 * ε ^ 6) = 3 * M ^ 6 * ε ^ 6)]
  have h_s1 : |Real.sinh ((1 - θ) * r_G) / ((1 - θ) * r_G) - s10| ≤ 3 * M ^ 6 * ε ^ 6 := by
    have h1 := (cosh_sinh_taylor6 (le_trans h1rG_M (by linarith only [hMε_le]))).2
      (mul_pos (sub_pos.mpr hθ1) hrG_pos).ne'
    have h2 := mul_le_mul_of_nonneg_left (h_pow6_M h1rG_M) (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [h1, h2, (by ring : 3 * (M ^ 6 * ε ^ 6) = 3 * M ^ 6 * ε ^ 6)]
  have h_s2 : |Real.sinh (θ * r_G) / (θ * r_G) - s20| ≤ 3 * M ^ 6 * ε ^ 6 := by
    have h1 := (cosh_sinh_taylor6 (le_trans hθrG_M (by linarith only [hMε_le]))).2
      (mul_pos hθ0 hrG_pos).ne'
    have h2 := mul_le_mul_of_nonneg_left (h_pow6_M hθrG_M) (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [h1, h2, (by ring : 3 * (M ^ 6 * ε ^ 6) = 3 * M ^ 6 * ε ^ 6)]
  have h_ca : |Real.cosh (a * ε) - ca0| ≤ 3 * M ^ 6 * ε ^ 6 := by
    have h1 := (cosh_sinh_taylor6 (le_trans haε_M (by linarith only [hMε_le]))).1
    have h2 := mul_le_mul_of_nonneg_left (h_pow6_M haε_M) (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [h1, h2, (by ring : 3 * (M ^ 6 * ε ^ 6) = 3 * M ^ 6 * ε ^ 6)]
  have h_cb : |Real.cosh (b * ε) - cb0| ≤ 3 * M ^ 6 * ε ^ 6 := by
    have h1 := (cosh_sinh_taylor6 (le_trans hbε_M (by linarith only [hMε_le]))).1
    have h2 := mul_le_mul_of_nonneg_left (h_pow6_M hbε_M) (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [h1, h2, (by ring : 3 * (M ^ 6 * ε ^ 6) = 3 * M ^ 6 * ε ^ 6)]
  -- Helper for product approximation
  have h_prod_err : ∀ {A B A0 B0 E1 E2 : ℝ},
      |A - A0| ≤ E1 → |B - B0| ≤ E2 → |A0| ≤ 2 → |B| ≤ 3 →
        |A * B - A0 * B0| ≤ 3 * E1 + 2 * E2 := by
    intro A B A0 B0 E1 E2 h1 h2 hA0 hB
    have hid : A * B - A0 * B0 = (A - A0) * B + A0 * (B - B0) := by ring
    rw [hid]
    have t1 := abs_add_le ((A - A0) * B) (A0 * (B - B0))
    rw [abs_mul, abs_mul] at t1
    have m1 := mul_le_mul h1 hB (abs_nonneg B) (le_trans (abs_nonneg _) h1)
    have m2 := mul_le_mul hA0 h2 (abs_nonneg _) (by norm_num)
    linarith only [t1, m1, m2]
  have h_sr0_le2 : |sr0| ≤ 2 := by
    rw [abs_of_nonneg (by dsimp [sr0]; positivity)]
    have hr1 : r_G ≤ 1 := by linarith only [hrG_M_raw, hMε_le]
    have p2 : r_G ^ 2 ≤ 1 := pow_le_one' 2 hrG_pos.le hr1
    have p4 : r_G ^ 4 ≤ 1 := pow_le_one' 4 hrG_pos.le hr1
    dsimp [sr0]; linarith only [p2, p4]
  have h_s10_le2 : |s10| ≤ 2 := by
    rw [abs_of_nonneg (by dsimp [s10]; positivity)]
    have h1 : (1 - θ) * r_G ≤ 1 := by linarith only [h1rG_M_raw, hMε_le]
    have h0 : 0 ≤ (1 - θ) * r_G := mul_nonneg (sub_pos.mpr hθ1).le hrG_pos.le
    have p2 : ((1 - θ) * r_G) ^ 2 ≤ 1 := pow_le_one' 2 h0 h1
    have p4 : ((1 - θ) * r_G) ^ 4 ≤ 1 := pow_le_one' 4 h0 h1
    dsimp [s10]; linarith only [p2, p4]
  have h_s20_le2 : |s20| ≤ 2 := by
    rw [abs_of_nonneg (by dsimp [s20]; positivity)]
    have h1 : θ * r_G ≤ 1 := by linarith only [hθrG_M_raw, hMε_le]
    have h0 : 0 ≤ θ * r_G := mul_nonneg hθ0.le hrG_pos.le
    have p2 : (θ * r_G) ^ 2 ≤ 1 := pow_le_one' 2 h0 h1
    have p4 : (θ * r_G) ^ 4 ≤ 1 := pow_le_one' 4 h0 h1
    dsimp [s20]; linarith only [p2, p4]
  have h_lhs_approx :
      |(Real.sinh r_G / r_G) * Real.cosh ρ_G - sr0 * cρ0| ≤ 15 * M ^ 6 * ε ^ 6 := by
    have h1 := h_prod_err h_sr h_cρ h_sr0_le2
      (cosh_le_three_of_abs_le_one (le_trans hρG_M (by linarith only [hMε_le])))
    linarith only [h1]
  have h_rhs1_approx :
      |(Real.sinh ((1 - θ) * r_G) / ((1 - θ) * r_G)) * Real.cosh (a * ε) - s10 * ca0| ≤
        15 * M ^ 6 * ε ^ 6 := by
    have h1 := h_prod_err h_s1 h_ca h_s10_le2
      (cosh_le_three_of_abs_le_one (le_trans haε_M (by linarith only [hMε_le])))
    linarith only [h1]
  have h_rhs2_approx :
      |(Real.sinh (θ * r_G) / (θ * r_G)) * Real.cosh (b * ε) - s20 * cb0| ≤
        15 * M ^ 6 * ε ^ 6 := by
    have h1 := h_prod_err h_s2 h_cb h_s20_le2
      (cosh_le_three_of_abs_le_one (le_trans hbε_M (by linarith only [hMε_le])))
    linarith only [h1]
  -- Deduce `|sr0 * cρ0 - ((1 - θ) * (s10 * ca0) + θ * (s20 * cb0))| ≤ 30 * M^6 * ε^6`
  have h_poly_eq_err :
      |sr0 * cρ0 - ((1 - θ) * (s10 * ca0) + θ * (s20 * cb0))| ≤ 30 * M ^ 6 * ε ^ 6 := by
    have hid : sr0 * cρ0 - ((1 - θ) * (s10 * ca0) + θ * (s20 * cb0)) =
        (sr0 * cρ0 - (Real.sinh r_G / r_G) * Real.cosh ρ_G) +
        (1 - θ) * ((Real.sinh ((1 - θ) * r_G) / ((1 - θ) * r_G)) * Real.cosh (a * ε) - s10 * ca0) +
        θ * ((Real.sinh (θ * r_G) / (θ * r_G)) * Real.cosh (b * ε) - s20 * cb0) := by
      have h_mul1 : (1 - θ) * ((Real.sinh ((1 - θ) * r_G) / ((1 - θ) * r_G)) * Real.cosh (a * ε)) =
          (1 - θ) * (Real.sinh ((1 - θ) * r_G) / ((1 - θ) * r_G)) * Real.cosh (a * ε) := by ring
      have h_mul2 : θ * ((Real.sinh (θ * r_G) / (θ * r_G)) * Real.cosh (b * ε)) =
          θ * (Real.sinh (θ * r_G) / (θ * r_G)) * Real.cosh (b * ε) := by ring
      linarith only [h_interp_id, h_mul1, h_mul2,
        (by ring : (1 - θ) * (((Real.sinh ((1 - θ) * r_G) / ((1 - θ) * r_G)) * Real.cosh (a * ε)) -
            s10 * ca0) =
          (1 - θ) * ((Real.sinh ((1 - θ) * r_G) / ((1 - θ) * r_G)) * Real.cosh (a * ε)) -
            (1 - θ) * (s10 * ca0)),
        (by ring : θ * (((Real.sinh (θ * r_G) / (θ * r_G)) * Real.cosh (b * ε)) - s20 * cb0) =
          θ * ((Real.sinh (θ * r_G) / (θ * r_G)) * Real.cosh (b * ε)) - θ * (s20 * cb0))]
    rw [hid]
    have t1 := abs_add_le
      ((sr0 * cρ0 - (Real.sinh r_G / r_G) * Real.cosh ρ_G) +
        (1 - θ) * ((Real.sinh ((1 - θ) * r_G) / ((1 - θ) * r_G)) * Real.cosh (a * ε) - s10 * ca0))
      (θ * ((Real.sinh (θ * r_G) / (θ * r_G)) * Real.cosh (b * ε) - s20 * cb0))
    have t2 := abs_add_le
      (sr0 * cρ0 - (Real.sinh r_G / r_G) * Real.cosh ρ_G)
      ((1 - θ) * ((Real.sinh ((1 - θ) * r_G) / ((1 - θ) * r_G)) * Real.cosh (a * ε) - s10 * ca0))
    rw [abs_sub_comm (sr0 * cρ0), abs_mul, abs_of_pos (sub_pos.mpr hθ1)] at t2
    rw [abs_mul, abs_of_pos hθ0] at t1
    have m1 := mul_le_mul_of_nonneg_left h_rhs1_approx (sub_pos.mpr hθ1).le
    have m2 := mul_le_mul_of_nonneg_left h_rhs2_approx hθ0.le
    linarith only [t1, t2, h_lhs_approx, m1, m2,
      (by ring : (1 - θ) * (15 * M ^ 6 * ε ^ 6) + θ * (15 * M ^ 6 * ε ^ 6) = 15 * M ^ 6 * ε ^ 6)]
  -- Isolate `ρ_G^2 / 2` from `sr0 * cρ0` by dropping degree `≥ 6` cross terms
  have hrG2_M : r_G ^ 2 ≤ M ^ 2 * ε ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg r_G) hrG_M 2
    rwa [mul_pow, sq_abs, sq_abs] at h1
  have hρG2_M : ρ_G ^ 2 ≤ M ^ 2 * ε ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg ρ_G) hρG_M 2
    rwa [mul_pow, sq_abs, sq_abs] at h1
  have ha2_M : (a * ε) ^ 2 ≤ M ^ 2 * ε ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) haε_M 2
    rwa [mul_pow, sq_abs, sq_abs] at h1
  have hb2_M : (b * ε) ^ 2 ≤ M ^ 2 * ε ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hbε_M 2
    rwa [mul_pow, sq_abs, sq_abs] at h1
  have hM2_small : M ^ 2 * ε ^ 2 ≤ 1 / 16 := by
    have := pow_le_pow_left₀ (by positivity) hMε_le 2
    rw [mul_pow, sq_abs] at this
    exact le_trans this (by norm_num)
  let lhs_d4 := 1 + r_G ^ 2 / 6 + r_G ^ 4 / 120 + ρ_G ^ 2 / 2 +
      (r_G ^ 2 * ρ_G ^ 2) / 12 + ρ_G ^ 4 / 24
  let rhs1_d4 := 1 + ((1 - θ) ^ 2 * r_G ^ 2) / 6 + ((1 - θ) ^ 4 * r_G ^ 4) / 120 +
      (a * ε) ^ 2 / 2 + ((1 - θ) ^ 2 * r_G ^ 2 * (a * ε) ^ 2) / 12 + (a * ε) ^ 4 / 24
  let rhs2_d4 := 1 + (θ ^ 2 * r_G ^ 2) / 6 + (θ ^ 4 * r_G ^ 4) / 120 +
      (b * ε) ^ 2 / 2 + (θ ^ 2 * r_G ^ 2 * (b * ε) ^ 2) / 12 + (b * ε) ^ 4 / 24
  have h_trunc_pair : ∀ {u2 v2 : ℝ}, 0 ≤ u2 → u2 ≤ M ^ 2 * ε ^ 2 →
      0 ≤ v2 → v2 ≤ M ^ 2 * ε ^ 2 →
      |(1 + u2 / 6 + u2 ^ 2 / 120) * (1 + v2 / 2 + v2 ^ 2 / 24) -
        (1 + u2 / 6 + u2 ^ 2 / 120 + v2 / 2 + (u2 * v2) / 12 + v2 ^ 2 / 24)| ≤
        M ^ 6 * ε ^ 6 := by
    intro u2 v2 hu0 huM hv0 hvM
    have hid : (1 + u2 / 6 + u2 ^ 2 / 120) * (1 + v2 / 2 + v2 ^ 2 / 24) -
        (1 + u2 / 6 + u2 ^ 2 / 120 + v2 / 2 + (u2 * v2) / 12 + v2 ^ 2 / 24) =
        (u2 * v2 ^ 2) / 144 + (u2 ^ 2 * v2) / 240 + (u2 ^ 2 * v2 ^ 2) / 2880 := by ring
    rw [hid, abs_of_nonneg (by positivity)]
    have hu4 : u2 ^ 2 ≤ M ^ 4 * ε ^ 4 := by
      have hp := pow_le_pow_left₀ hu0 huM 2
      linarith only [hp, (by ring : (M ^ 2 * ε ^ 2) ^ 2 = M ^ 4 * ε ^ 4)]
    have hv4 : v2 ^ 2 ≤ M ^ 4 * ε ^ 4 := by
      have hp := pow_le_pow_left₀ hv0 hvM 2
      linarith only [hp, (by ring : (M ^ 2 * ε ^ 2) ^ 2 = M ^ 4 * ε ^ 4)]
    have m1 : u2 * v2 ^ 2 ≤ M ^ 6 * ε ^ 6 := by
      have hm := mul_le_mul huM hv4 (by positivity) (by positivity)
      linarith only [hm, (by ring : (M ^ 2 * ε ^ 2) * (M ^ 4 * ε ^ 4) = M ^ 6 * ε ^ 6)]
    have m2 : u2 ^ 2 * v2 ≤ M ^ 6 * ε ^ 6 := by
      have hm := mul_le_mul hu4 hvM hv0 (by positivity)
      linarith only [hm, (by ring : (M ^ 4 * ε ^ 4) * (M ^ 2 * ε ^ 2) = M ^ 6 * ε ^ 6)]
    have m3 : u2 ^ 2 * v2 ^ 2 ≤ M ^ 6 * ε ^ 6 := by
      have hv4_2 : v2 ^ 2 ≤ M ^ 2 * ε ^ 2 := by
        calc
          v2 ^ 2 ≤ (M ^ 2 * ε ^ 2) * (M ^ 2 * ε ^ 2) := by
            rw [sq]; exact mul_le_mul hvM hvM hv0 (by positivity)
          _ ≤ (M ^ 2 * ε ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith only [hM2_small]) (by positivity)
          _ = M ^ 2 * ε ^ 2 := mul_one _
      have hm := mul_le_mul hu4 hv4_2 (by positivity) (by positivity)
      linarith only [hm, (by ring : (M ^ 4 * ε ^ 4) * (M ^ 2 * ε ^ 2) = M ^ 6 * ε ^ 6)]
    have hM6e6_nn : 0 ≤ M ^ 6 * ε ^ 6 := by positivity
    linarith only [m1, m2, m3, hM6e6_nn]
  have h_lhs_d4 : |sr0 * cρ0 - lhs_d4| ≤ M ^ 6 * ε ^ 6 := by
    have he1 : sr0 = 1 + r_G ^ 2 / 6 + (r_G ^ 2) ^ 2 / 120 := by dsimp [sr0]; ring
    have he2 : cρ0 = 1 + ρ_G ^ 2 / 2 + (ρ_G ^ 2) ^ 2 / 24 := by dsimp [cρ0]; ring
    have he3 : lhs_d4 = 1 + r_G ^ 2 / 6 + (r_G ^ 2) ^ 2 / 120 + ρ_G ^ 2 / 2 +
        (r_G ^ 2 * ρ_G ^ 2) / 12 + (ρ_G ^ 2) ^ 2 / 24 := by dsimp [lhs_d4]; ring
    rw [he1, he2, he3]
    exact h_trunc_pair (sq_nonneg r_G) hrG2_M (sq_nonneg ρ_G) hρG2_M
  have h1mθ_sq_le1 : (1 - θ) ^ 2 ≤ 1 := pow_le_one' 2 (sub_pos.mpr hθ1).le (by linarith only [hθ0])
  have hθ_sq_le1 : θ ^ 2 ≤ 1 := pow_le_one' 2 hθ0.le hθ1.le
  have h_rhs1_d4 : |s10 * ca0 - rhs1_d4| ≤ M ^ 6 * ε ^ 6 := by
    have h1_le : (1 - θ) ^ 2 * r_G ^ 2 ≤ M ^ 2 * ε ^ 2 :=
      le_trans (mul_le_of_le_one_left' (sq_nonneg r_G) h1mθ_sq_le1) hrG2_M
    have he1 : s10 = 1 + ((1 - θ) ^ 2 * r_G ^ 2) / 6 + ((1 - θ) ^ 2 * r_G ^ 2) ^ 2 / 120 := by
      dsimp [s10]; ring
    have he2 : ca0 = 1 + (a * ε) ^ 2 / 2 + ((a * ε) ^ 2) ^ 2 / 24 := by dsimp [ca0]; ring
    have he3 : rhs1_d4 = 1 + ((1 - θ) ^ 2 * r_G ^ 2) / 6 + ((1 - θ) ^ 2 * r_G ^ 2) ^ 2 / 120 +
        (a * ε) ^ 2 / 2 + (((1 - θ) ^ 2 * r_G ^ 2) * (a * ε) ^ 2) / 12 + ((a * ε) ^ 2) ^ 2 / 24 := by
      dsimp [rhs1_d4]; ring
    rw [he1, he2, he3]
    exact h_trunc_pair (by positivity) h1_le (sq_nonneg _) ha2_M
  have h_rhs2_d4 : |s20 * cb0 - rhs2_d4| ≤ M ^ 6 * ε ^ 6 := by
    have h2_le : θ ^ 2 * r_G ^ 2 ≤ M ^ 2 * ε ^ 2 :=
      le_trans (mul_le_of_le_one_left' (sq_nonneg r_G) hθ_sq_le1) hrG2_M
    have he1 : s20 = 1 + (θ ^ 2 * r_G ^ 2) / 6 + (θ ^ 2 * r_G ^ 2) ^ 2 / 120 := by
      dsimp [s20]; ring
    have he2 : cb0 = 1 + (b * ε) ^ 2 / 2 + ((b * ε) ^ 2) ^ 2 / 24 := by dsimp [cb0]; ring
    have he3 : rhs2_d4 = 1 + (θ ^ 2 * r_G ^ 2) / 6 + (θ ^ 2 * r_G ^ 2) ^ 2 / 120 +
        (b * ε) ^ 2 / 2 + ((θ ^ 2 * r_G ^ 2) * (b * ε) ^ 2) / 12 + ((b * ε) ^ 2) ^ 2 / 24 := by
      dsimp [rhs2_d4]; ring
    rw [he1, he2, he3]
    exact h_trunc_pair (by positivity) h2_le (sq_nonneg _) hb2_M
  have h_d4_diff : |lhs_d4 - ((1 - θ) * rhs1_d4 + θ * rhs2_d4)| ≤ 32 * M ^ 6 * ε ^ 6 := by
    have hid : lhs_d4 - ((1 - θ) * rhs1_d4 + θ * rhs2_d4) =
        (sr0 * cρ0 - ((1 - θ) * (s10 * ca0) + θ * (s20 * cb0))) -
        (sr0 * cρ0 - lhs_d4) +
        (1 - θ) * (s10 * ca0 - rhs1_d4) +
        θ * (s20 * cb0 - rhs2_d4) := by ring
    rw [hid]
    have t1 := abs_add_le
      ((sr0 * cρ0 - ((1 - θ) * (s10 * ca0) + θ * (s20 * cb0))) -
        (sr0 * cρ0 - lhs_d4) + (1 - θ) * (s10 * ca0 - rhs1_d4))
      (θ * (s20 * cb0 - rhs2_d4))
    have t2 := abs_add_le
      ((sr0 * cρ0 - ((1 - θ) * (s10 * ca0) + θ * (s20 * cb0))) - (sr0 * cρ0 - lhs_d4))
      ((1 - θ) * (s10 * ca0 - rhs1_d4))
    have t3 := abs_sub_le_add_abs
      (sr0 * cρ0 - ((1 - θ) * (s10 * ca0) + θ * (s20 * cb0)))
      (sr0 * cρ0 - lhs_d4)
    rw [abs_mul, abs_of_pos (sub_pos.mpr hθ1)] at t2
    rw [abs_mul, abs_of_pos hθ0] at t1
    have m1 := mul_le_mul_of_nonneg_left h_rhs1_d4 (sub_pos.mpr hθ1).le
    have m2 := mul_le_mul_of_nonneg_left h_rhs2_d4 hθ0.le
    linarith only [t1, t2, t3, h_poly_eq_err, h_lhs_d4, m1, m2,
      (by ring : (1 - θ) * (M ^ 6 * ε ^ 6) + θ * (M ^ 6 * ε ^ 6) = M ^ 6 * ε ^ 6)]
  -- Step A: Coarse `O(M^4 ε^4)` bounds on `r_G^2` and `ρ_G^2`
  let r2_lead := (a ^ 2 + b ^ 2) * ε ^ 2
  let c2 := ((1 - θ) * a) ^ 2 + (θ * b) ^ 2
  have hab_sq_M : a ^ 2 + b ^ 2 ≤ M ^ 2 := by
    rw [hM_def]
    have h1 : 0 ≤ a * b := by positivity
    have h2 : 0 ≤ a + b := by positivity
    linarith only [h1, h2,
      (by ring : (a + b + 1) ^ 2 - (a ^ 2 + b ^ 2) = 2 * (a * b) + 2 * (a + b) + 1)]
  have hc2_T : T ^ 2 * c2 = s ^ 2 + q ^ 2 := by
    dsimp [c2]
    have e1 : T * ((1 - θ) * a) = s := by
      have : T * ((1 - θ) * a) = (T * (1 - θ)) * a := by ring
      rw [this, hT1mθ, div_mul_cancel₀ _ ha.ne']
    have e2 : T * (θ * b) = q := by
      have : T * (θ * b) = (T * θ) * b := by ring
      rw [this, hTθ, div_mul_cancel₀ _ hb.ne']
    calc
      T ^ 2 * (((1 - θ) * a) ^ 2 + (θ * b) ^ 2)
          = (T * ((1 - θ) * a)) ^ 2 + (T * (θ * b)) ^ 2 := by ring
      _ = s ^ 2 + q ^ 2 := by rw [e1, e2]
  have hrG_sq_coarse : |r_G ^ 2 - r2_lead| ≤ 41 * M ^ 4 * ε ^ 4 := by
    have hsp : r_G ^ 2 - r2_lead =
        (r_G ^ 2 - ((a ^ 2 + b ^ 2) * ε ^ 2 + (1 / 3) * a ^ 2 * b ^ 2 * ε ^ 4)) +
        (1 / 3) * a ^ 2 * b ^ 2 * ε ^ 4 := by dsimp [r2_lead]; ring
    rw [hsp]
    have t1 := abs_add_le
      (r_G ^ 2 - ((a ^ 2 + b ^ 2) * ε ^ 2 + (1 / 3) * a ^ 2 * b ^ 2 * ε ^ 4))
      ((1 / 3) * a ^ 2 * b ^ 2 * ε ^ 4)
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 3) * a ^ 2 * b ^ 2 * ε ^ 4)] at t1
    have h1 : 40 * M ^ 6 * ε ^ 6 ≤ 40 * M ^ 4 * ε ^ 4 := by
      have hM2_1 : M ^ 2 * ε ^ 2 ≤ 1 := by linarith only [hM2_small]
      have hm := mul_le_mul_of_nonneg_left hM2_1 (show 0 ≤ 40 * M ^ 4 * ε ^ 4 by positivity)
      linarith only [hm,
        (by ring : 40 * M ^ 4 * ε ^ 4 * (M ^ 2 * ε ^ 2) = 40 * M ^ 6 * ε ^ 6),
        (by ring : 40 * M ^ 4 * ε ^ 4 * 1 = 40 * M ^ 4 * ε ^ 4)]
    have h2 : (1 / 3) * a ^ 2 * b ^ 2 * ε ^ 4 ≤ M ^ 4 * ε ^ 4 := by
      have hab4 : (1 / 3) * a ^ 2 * b ^ 2 ≤ M ^ 4 := by
        have ha2M : a ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ha.le haM 2
        have hb2M : b ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hb.le hbM 2
        have hm := mul_le_mul ha2M hb2M (sq_nonneg b) (sq_nonneg M)
        have hM4_nn : 0 ≤ M ^ 4 := by positivity
        linarith only [hm, hM4_nn, (by ring : M ^ 2 * M ^ 2 = M ^ 4)]
      have hm := mul_le_mul_of_nonneg_right hab4 (show 0 ≤ ε ^ 4 by positivity)
      linarith only [hm,
        (by ring : ((1 / 3) * a ^ 2 * b ^ 2) * ε ^ 4 = (1 / 3) * a ^ 2 * b ^ 2 * ε ^ 4)]
    linarith only [t1, hrG_taylor, h1, h2]
  have hr2_lead_M : r2_lead ≤ M ^ 2 * ε ^ 2 :=
    mul_le_mul_of_nonneg_right hab_sq_M (sq_nonneg ε)
  have hrG_pow4_diff : |r_G ^ 4 - r2_lead ^ 2| ≤ 82 * M ^ 6 * ε ^ 6 := by
    have hfac : r_G ^ 4 - r2_lead ^ 2 = (r_G ^ 2 - r2_lead) * (r_G ^ 2 + r2_lead) := by ring
    rw [hfac, abs_mul]
    have hsum : |r_G ^ 2 + r2_lead| ≤ 2 * M ^ 2 * ε ^ 2 := by
      rw [abs_of_nonneg (by dsimp [r2_lead]; positivity)]
      linarith only [hrG2_M, hr2_lead_M]
    calc
      |r_G ^ 2 - r2_lead| * |r_G ^ 2 + r2_lead|
          ≤ (41 * M ^ 4 * ε ^ 4) * (2 * M ^ 2 * ε ^ 2) :=
            mul_le_mul hrG_sq_coarse hsum (abs_nonneg _) (by positivity)
      _ = 82 * M ^ 6 * ε ^ 6 := by ring
  have h_θ3_le1 : |((1 - θ) ^ 3 + θ ^ 3 - 1) / 3| ≤ 1 := by
    have hid : ((1 - θ) ^ 3 + θ ^ 3 - 1) / 3 = -(θ * (1 - θ)) := by ring
    rw [hid, abs_neg, abs_of_pos (mul_pos hθ0 (sub_pos.mpr hθ1))]
    exact le_trans (mul_le_of_le_one_right hθ0.le (by linarith only [hθ0])) hθ1.le
  have hρG_sq_coarse : |ρ_G ^ 2 - c2 * ε ^ 2| ≤ 150 * M ^ 4 * ε ^ 4 := by
    have h_alg_c2 :
        ρ_G ^ 2 - c2 * ε ^ 2 =
          2 * (lhs_d4 - ((1 - θ) * rhs1_d4 + θ * rhs2_d4)) +
          (((1 - θ) ^ 3 + θ ^ 3 - 1) / 3) * (r_G ^ 2 - r2_lead) +
          2 * (((1 - θ) ^ 5 + θ ^ 5 - 1) / 120 * r_G ^ 4 +
            ((1 - θ) ^ 3 * a ^ 2 + θ ^ 3 * b ^ 2) * r_G ^ 2 * ε ^ 2 / 12 +
            ((1 - θ) * a ^ 4 + θ * b ^ 4) * ε ^ 4 / 24 -
            (r_G ^ 2 * ρ_G ^ 2) / 12 - ρ_G ^ 4 / 24) := by
      dsimp [lhs_d4, rhs1_d4, rhs2_d4, r2_lead, c2]
      ring
    rw [h_alg_c2]
    have h_θ5 : |((1 - θ) ^ 5 + θ ^ 5 - 1) / 120| ≤ 1 := by
      have h1 : 0 ≤ (1 - θ) ^ 5 := by positivity
      have h2 : (1 - θ) ^ 5 ≤ 1 := pow_le_one' 5 (sub_pos.mpr hθ1).le (by linarith only [hθ0])
      have h3 : 0 ≤ θ ^ 5 := by positivity
      have h4 : θ ^ 5 ≤ 1 := pow_le_one' 5 hθ0.le hθ1.le
      rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4]
    have hrG4_M : r_G ^ 4 ≤ M ^ 4 * ε ^ 4 := by
      have hp := pow_le_pow_left₀ (sq_nonneg r_G) hrG2_M 2
      linarith only [hp, (by ring : (M ^ 2 * ε ^ 2) ^ 2 = M ^ 4 * ε ^ 4),
        (by ring : (r_G ^ 2) ^ 2 = r_G ^ 4)]
    have hρG4_M : ρ_G ^ 4 ≤ M ^ 4 * ε ^ 4 := by
      have hp := pow_le_pow_left₀ (sq_nonneg ρ_G) hρG2_M 2
      linarith only [hp, (by ring : (M ^ 2 * ε ^ 2) ^ 2 = M ^ 4 * ε ^ 4),
        (by ring : (ρ_G ^ 2) ^ 2 = ρ_G ^ 4)]
    have hrρ_M : r_G ^ 2 * ρ_G ^ 2 ≤ M ^ 4 * ε ^ 4 := by
      have hm := mul_le_mul hrG2_M hρG2_M (sq_nonneg ρ_G) (by positivity)
      linarith only [hm, (by ring : (M ^ 2 * ε ^ 2) * (M ^ 2 * ε ^ 2) = M ^ 4 * ε ^ 4)]
    have h_ab_r : ((1 - θ) ^ 3 * a ^ 2 + θ ^ 3 * b ^ 2) * r_G ^ 2 * ε ^ 2 ≤ M ^ 4 * ε ^ 4 := by
      have hc1 : (1 - θ) ^ 3 * a ^ 2 + θ ^ 3 * b ^ 2 ≤ M ^ 2 := by
        have p1 : (1 - θ) ^ 3 ≤ 1 := pow_le_one' 3 (sub_pos.mpr hθ1).le (by linarith only [hθ0])
        have p2 : θ ^ 3 ≤ 1 := pow_le_one' 3 hθ0.le hθ1.le
        have m1 := mul_le_of_le_one_left' (sq_nonneg a) p1
        have m2 := mul_le_of_le_one_left' (sq_nonneg b) p2
        linarith only [m1, m2, hab_sq_M]
      have hm := mul_le_mul hc1 hrG2_M (sq_nonneg r_G) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm (sq_nonneg ε)
      linarith only [hm2, (by ring : M ^ 2 * (M ^ 2 * ε ^ 2) * ε ^ 2 = M ^ 4 * ε ^ 4)]
    have h_ab4 : ((1 - θ) * a ^ 4 + θ * b ^ 4) * ε ^ 4 ≤ M ^ 4 * ε ^ 4 := by
      have hc1 : (1 - θ) * a ^ 4 + θ * b ^ 4 ≤ M ^ 4 := by
        have haM4 : a ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ ha.le haM 4
        have hbM4 : b ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ hb.le hbM 4
        have m1 := mul_le_mul_of_nonneg_left haM4 (sub_pos.mpr hθ1).le
        have m2 := mul_le_mul_of_nonneg_left hbM4 hθ0.le
        linarith only [m1, m2, (by ring : (1 - θ) * M ^ 4 + θ * M ^ 4 = M ^ 4)]
      exact mul_le_mul_of_nonneg_right hc1 (by positivity)
    have h_d4_M4 : 2 * |lhs_d4 - ((1 - θ) * rhs1_d4 + θ * rhs2_d4)| ≤ 64 * M ^ 4 * ε ^ 4 := by
      have hM2_1 : M ^ 2 * ε ^ 2 ≤ 1 := by linarith only [hM2_small]
      have hm := mul_le_mul_of_nonneg_left hM2_1 (show 0 ≤ 64 * M ^ 4 * ε ^ 4 by positivity)
      linarith only [h_d4_diff, hm,
        (by ring : 64 * M ^ 4 * ε ^ 4 * (M ^ 2 * ε ^ 2) = 64 * M ^ 6 * ε ^ 6),
        (by ring : 64 * M ^ 4 * ε ^ 4 * 1 = 64 * M ^ 4 * ε ^ 4)]
    have h_mid : |(((1 - θ) ^ 3 + θ ^ 3 - 1) / 3) * (r_G ^ 2 - r2_lead)| ≤
        41 * M ^ 4 * ε ^ 4 := by
      rw [abs_mul]
      calc
        |((1 - θ) ^ 3 + θ ^ 3 - 1) / 3| * |r_G ^ 2 - r2_lead|
            ≤ 1 * (41 * M ^ 4 * ε ^ 4) :=
              mul_le_mul h_θ3_le1 hrG_sq_coarse (abs_nonneg _) zero_le_one
        _ = 41 * M ^ 4 * ε ^ 4 := one_mul _
    have hM4e4_nn : 0 ≤ M ^ 4 * ε ^ 4 := by positivity
    have h_tail : |((1 - θ) ^ 5 + θ ^ 5 - 1) / 120 * r_G ^ 4 +
        ((1 - θ) ^ 3 * a ^ 2 + θ ^ 3 * b ^ 2) * r_G ^ 2 * ε ^ 2 / 12 +
        ((1 - θ) * a ^ 4 + θ * b ^ 4) * ε ^ 4 / 24 -
        (r_G ^ 2 * ρ_G ^ 2) / 12 - ρ_G ^ 4 / 24| ≤ 3 * M ^ 4 * ε ^ 4 := by
      have a1 := abs_sub_le_add_abs
        (((1 - θ) ^ 5 + θ ^ 5 - 1) / 120 * r_G ^ 4 +
          ((1 - θ) ^ 3 * a ^ 2 + θ ^ 3 * b ^ 2) * r_G ^ 2 * ε ^ 2 / 12 +
          ((1 - θ) * a ^ 4 + θ * b ^ 4) * ε ^ 4 / 24 - (r_G ^ 2 * ρ_G ^ 2) / 12)
        (ρ_G ^ 4 / 24)
      have a2 := abs_sub_le_add_abs
        (((1 - θ) ^ 5 + θ ^ 5 - 1) / 120 * r_G ^ 4 +
          ((1 - θ) ^ 3 * a ^ 2 + θ ^ 3 * b ^ 2) * r_G ^ 2 * ε ^ 2 / 12 +
          ((1 - θ) * a ^ 4 + θ * b ^ 4) * ε ^ 4 / 24)
        ((r_G ^ 2 * ρ_G ^ 2) / 12)
      have a3 := abs_add_le
        (((1 - θ) ^ 5 + θ ^ 5 - 1) / 120 * r_G ^ 4 +
          ((1 - θ) ^ 3 * a ^ 2 + θ ^ 3 * b ^ 2) * r_G ^ 2 * ε ^ 2 / 12)
        (((1 - θ) * a ^ 4 + θ * b ^ 4) * ε ^ 4 / 24)
      have a4 := abs_add_le
        (((1 - θ) ^ 5 + θ ^ 5 - 1) / 120 * r_G ^ 4)
        (((1 - θ) ^ 3 * a ^ 2 + θ ^ 3 * b ^ 2) * r_G ^ 2 * ε ^ 2 / 12)
      rw [abs_of_nonneg (by positivity : 0 ≤ ρ_G ^ 4 / 24)] at a1
      rw [abs_of_nonneg (by positivity : 0 ≤ (r_G ^ 2 * ρ_G ^ 2) / 12)] at a2
      rw [abs_of_nonneg (by positivity : 0 ≤ ((1 - θ) * a ^ 4 + θ * b ^ 4) * ε ^ 4 / 24)] at a3
      rw [abs_of_nonneg (by positivity : 0 ≤ ((1 - θ) ^ 3 * a ^ 2 + θ ^ 3 * b ^ 2) * r_G ^ 2 * ε ^ 2 / 12),
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ r_G ^ 4)] at a4
      have m5 := mul_le_mul h_θ5 hrG4_M (by positivity) zero_le_one
      linarith only [a1, a2, a3, a4, m5, h_ab_r, h_ab4, hrρ_M, hρG4_M, hM4e4_nn,
        (by ring : 1 * (M ^ 4 * ε ^ 4) = M ^ 4 * ε ^ 4)]
    have gt1 := abs_add_le
      (2 * (lhs_d4 - ((1 - θ) * rhs1_d4 + θ * rhs2_d4)) +
        (((1 - θ) ^ 3 + θ ^ 3 - 1) / 3) * (r_G ^ 2 - r2_lead))
      (2 * (((1 - θ) ^ 5 + θ ^ 5 - 1) / 120 * r_G ^ 4 +
        ((1 - θ) ^ 3 * a ^ 2 + θ ^ 3 * b ^ 2) * r_G ^ 2 * ε ^ 2 / 12 +
        ((1 - θ) * a ^ 4 + θ * b ^ 4) * ε ^ 4 / 24 -
        (r_G ^ 2 * ρ_G ^ 2) / 12 - ρ_G ^ 4 / 24))
    have gt2 := abs_add_le
      (2 * (lhs_d4 - ((1 - θ) * rhs1_d4 + θ * rhs2_d4)))
      ((((1 - θ) ^ 3 + θ ^ 3 - 1) / 3) * (r_G ^ 2 - r2_lead))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at gt1 gt2
    linarith only [gt1, gt2, h_d4_M4, h_mid, h_tail, hM4e4_nn]
  -- Step B: Fourth-order precision on `(T * ρ_G)^2` up to `O(T^2 M^6 ε^6)`
  have hρG_pow4_diff : |ρ_G ^ 4 - (c2 * ε ^ 2) ^ 2| ≤ 300 * M ^ 6 * ε ^ 6 := by
    have hfac : ρ_G ^ 4 - (c2 * ε ^ 2) ^ 2 =
        (ρ_G ^ 2 - c2 * ε ^ 2) * (ρ_G ^ 2 + c2 * ε ^ 2) := by ring
    rw [hfac, abs_mul]
    have hc2_le : c2 * ε ^ 2 ≤ M ^ 2 * ε ^ 2 := by
      have hc2_M : c2 ≤ M ^ 2 := by
        dsimp [c2]
        have m1 := mul_le_of_le_one_left' (sq_nonneg a) h1mθ_sq_le1
        have m2 := mul_le_of_le_one_left' (sq_nonneg b) hθ_sq_le1
        linarith only [m1, m2, hab_sq_M,
          (by ring : ((1 - θ) * a) ^ 2 = (1 - θ) ^ 2 * a ^ 2),
          (by ring : (θ * b) ^ 2 = θ ^ 2 * b ^ 2)]
      exact mul_le_mul_of_nonneg_right hc2_M (sq_nonneg ε)
    have hsum : |ρ_G ^ 2 + c2 * ε ^ 2| ≤ 2 * M ^ 2 * ε ^ 2 := by
      rw [abs_of_nonneg (by dsimp [c2]; positivity : 0 ≤ ρ_G ^ 2 + c2 * ε ^ 2)]
      linarith only [hρG2_M, hc2_le]
    calc
      |ρ_G ^ 2 - c2 * ε ^ 2| * |ρ_G ^ 2 + c2 * ε ^ 2|
          ≤ (150 * M ^ 4 * ε ^ 4) * (2 * M ^ 2 * ε ^ 2) :=
            mul_le_mul hρG_sq_coarse hsum (abs_nonneg _) (by positivity)
      _ = 300 * M ^ 6 * ε ^ 6 := by ring
  have hrρ_prod_diff : |r_G ^ 2 * ρ_G ^ 2 - r2_lead * (c2 * ε ^ 2)| ≤ 200 * M ^ 6 * ε ^ 6 := by
    have hid : r_G ^ 2 * ρ_G ^ 2 - r2_lead * (c2 * ε ^ 2) =
        (r_G ^ 2 - r2_lead) * ρ_G ^ 2 + r2_lead * (ρ_G ^ 2 - c2 * ε ^ 2) := by ring
    rw [hid]
    have t1 := abs_add_le ((r_G ^ 2 - r2_lead) * ρ_G ^ 2) (r2_lead * (ρ_G ^ 2 - c2 * ε ^ 2))
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ρ_G),
      abs_of_nonneg (by dsimp [r2_lead]; positivity : 0 ≤ r2_lead)] at t1
    have m1 := mul_le_mul hrG_sq_coarse hρG2_M (sq_nonneg ρ_G) (by positivity)
    have m2 := mul_le_mul hr2_lead_M hρG_sq_coarse (abs_nonneg _) (by positivity)
    have hM6e6_nn : 0 ≤ M ^ 6 * ε ^ 6 := by positivity
    linarith only [t1, m1, m2, hM6e6_nn,
      (by ring : (41 * M ^ 4 * ε ^ 4) * (M ^ 2 * ε ^ 2) +
          (M ^ 2 * ε ^ 2) * (150 * M ^ 4 * ε ^ 4) = 191 * M ^ 6 * ε ^ 6)]
  -- Exact polynomial cancellation for `T^2 * ρ_G^2`
  have hTρ_sq_taylor :
      |(T * ρ_G) ^ 2 - ((s ^ 2 + q ^ 2) * ε ^ 2 - (2 / 3) * s * q * a * b * ε ^ 4)| ≤
        500 * T ^ 2 * M ^ 6 * ε ^ 6 := by
    let r2_full := (a ^ 2 + b ^ 2) * ε ^ 2 + (1 / 3) * a ^ 2 * b ^ 2 * ε ^ 4
    have h_exact_poly :
        T ^ 2 * (2 * (
          (1 - θ) * (1 + ((1 - θ) ^ 2 * r2_full) / 6 + ((1 - θ) ^ 4 * r2_lead ^ 2) / 120 +
            (a * ε) ^ 2 / 2 + ((1 - θ) ^ 2 * r2_lead * (a * ε) ^ 2) / 12 + (a * ε) ^ 4 / 24) +
          θ * (1 + (θ ^ 2 * r2_full) / 6 + (θ ^ 4 * r2_lead ^ 2) / 120 +
            (b * ε) ^ 2 / 2 + (θ ^ 2 * r2_lead * (b * ε) ^ 2) / 12 + (b * ε) ^ 4 / 24) -
          (1 + r2_full / 6 + r2_lead ^ 2 / 120 + (r2_lead * (c2 * ε ^ 2)) / 12 +
            (c2 * ε ^ 2) ^ 2 / 24))) =
        (s ^ 2 + q ^ 2) * ε ^ 2 - (2 / 3) * s * q * a * b * ε ^ 4 := by
      have hs_poly : T * (1 - θ) * a = s := by rw [hT1mθ, div_mul_cancel₀ _ ha.ne']
      have hq_poly : T * θ * b = q := by rw [hTθ, div_mul_cancel₀ _ hb.ne']
      have hid := pauli_fourth_order_poly_id T θ a b ε
      dsimp only at hid
      rwa [hs_poly, hq_poly] at hid
    have h_diff_ρ2 :
        ρ_G ^ 2 - 2 * (
          (1 - θ) * (1 + ((1 - θ) ^ 2 * r2_full) / 6 + ((1 - θ) ^ 4 * r2_lead ^ 2) / 120 +
            (a * ε) ^ 2 / 2 + ((1 - θ) ^ 2 * r2_lead * (a * ε) ^ 2) / 12 + (a * ε) ^ 4 / 24) +
          θ * (1 + (θ ^ 2 * r2_full) / 6 + (θ ^ 4 * r2_lead ^ 2) / 120 +
            (b * ε) ^ 2 / 2 + (θ ^ 2 * r2_lead * (b * ε) ^ 2) / 12 + (b * ε) ^ 4 / 24) -
          (1 + r2_full / 6 + r2_lead ^ 2 / 120 + (r2_lead * (c2 * ε ^ 2)) / 12 +
            (c2 * ε ^ 2) ^ 2 / 24)) =
        2 * (lhs_d4 - ((1 - θ) * rhs1_d4 + θ * rhs2_d4)) +
        (((1 - θ) ^ 3 + θ ^ 3 - 1) / 3) * (r_G ^ 2 - r2_full) +
        (((1 - θ) ^ 5 + θ ^ 5 - 1) / 60) * (r_G ^ 4 - r2_lead ^ 2) +
        (((1 - θ) ^ 3 * (a * ε) ^ 2 + θ ^ 3 * (b * ε) ^ 2) / 6) * (r_G ^ 2 - r2_lead) -
        (r_G ^ 2 * ρ_G ^ 2 - r2_lead * (c2 * ε ^ 2)) / 6 -
        (ρ_G ^ 4 - (c2 * ε ^ 2) ^ 2) / 12 := by
      dsimp [lhs_d4, rhs1_d4, rhs2_d4]
      ring
    have h_ρ2_err :
        |ρ_G ^ 2 - 2 * (
          (1 - θ) * (1 + ((1 - θ) ^ 2 * r2_full) / 6 + ((1 - θ) ^ 4 * r2_lead ^ 2) / 120 +
            (a * ε) ^ 2 / 2 + ((1 - θ) ^ 2 * r2_lead * (a * ε) ^ 2) / 12 + (a * ε) ^ 4 / 24) +
          θ * (1 + (θ ^ 2 * r2_full) / 6 + (θ ^ 4 * r2_lead ^ 2) / 120 +
            (b * ε) ^ 2 / 2 + (θ ^ 2 * r2_lead * (b * ε) ^ 2) / 12 + (b * ε) ^ 4 / 24) -
          (1 + r2_full / 6 + r2_lead ^ 2 / 120 + (r2_lead * (c2 * ε ^ 2)) / 12 +
            (c2 * ε ^ 2) ^ 2 / 24))| ≤ 500 * M ^ 6 * ε ^ 6 := by
      rw [h_diff_ρ2]
      have hc_5 : |((1 - θ) ^ 5 + θ ^ 5 - 1) / 60| ≤ 1 := by
        have h1 : 0 ≤ (1 - θ) ^ 5 := by positivity
        have h2 : (1 - θ) ^ 5 ≤ 1 := pow_le_one' 5 (sub_pos.mpr hθ1).le (by linarith only [hθ0])
        have h3 : 0 ≤ θ ^ 5 := by positivity
        have h4 : θ ^ 5 ≤ 1 := pow_le_one' 5 hθ0.le hθ1.le
        rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4]
      have hc_ab : |((1 - θ) ^ 3 * (a * ε) ^ 2 + θ ^ 3 * (b * ε) ^ 2) / 6| ≤ M ^ 2 * ε ^ 2 := by
        rw [abs_of_nonneg
          (by positivity : 0 ≤ ((1 - θ) ^ 3 * (a * ε) ^ 2 + θ ^ 3 * (b * ε) ^ 2) / 6)]
        have p1 : (1 - θ) ^ 3 ≤ 1 := pow_le_one' 3 (sub_pos.mpr hθ1).le (by linarith only [hθ0])
        have p2 : θ ^ 3 ≤ 1 := pow_le_one' 3 hθ0.le hθ1.le
        have m1 := le_trans (mul_le_of_le_one_left' (sq_nonneg (a * ε)) p1) ha2_M
        have m2 := le_trans (mul_le_of_le_one_left' (sq_nonneg (b * ε)) p2) hb2_M
        have hM2_nn : 0 ≤ M ^ 2 * ε ^ 2 := by positivity
        linarith only [m1, m2, hM2_nn]
      have b1 : |2 * (lhs_d4 - ((1 - θ) * rhs1_d4 + θ * rhs2_d4))| ≤ 64 * M ^ 6 * ε ^ 6 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [h_d4_diff]
      have b2 : |(((1 - θ) ^ 3 + θ ^ 3 - 1) / 3) * (r_G ^ 2 - r2_full)| ≤ 40 * M ^ 6 * ε ^ 6 := by
        rw [abs_mul]
        calc
          |((1 - θ) ^ 3 + θ ^ 3 - 1) / 3| * |r_G ^ 2 - r2_full|
              ≤ 1 * (40 * M ^ 6 * ε ^ 6) :=
                mul_le_mul h_θ3_le1 hrG_taylor (abs_nonneg _) zero_le_one
          _ = 40 * M ^ 6 * ε ^ 6 := one_mul _
      have b3 : |(((1 - θ) ^ 5 + θ ^ 5 - 1) / 60) * (r_G ^ 4 - r2_lead ^ 2)| ≤
          82 * M ^ 6 * ε ^ 6 := by
        rw [abs_mul]
        calc
          |((1 - θ) ^ 5 + θ ^ 5 - 1) / 60| * |r_G ^ 4 - r2_lead ^ 2|
              ≤ 1 * (82 * M ^ 6 * ε ^ 6) :=
                mul_le_mul hc_5 hrG_pow4_diff (abs_nonneg _) zero_le_one
          _ = 82 * M ^ 6 * ε ^ 6 := one_mul _
      have b4 : |(((1 - θ) ^ 3 * (a * ε) ^ 2 + θ ^ 3 * (b * ε) ^ 2) / 6) * (r_G ^ 2 - r2_lead)| ≤
          41 * M ^ 6 * ε ^ 6 := by
        rw [abs_mul]
        calc
          |((1 - θ) ^ 3 * (a * ε) ^ 2 + θ ^ 3 * (b * ε) ^ 2) / 6| * |r_G ^ 2 - r2_lead|
              ≤ (M ^ 2 * ε ^ 2) * (41 * M ^ 4 * ε ^ 4) :=
                mul_le_mul hc_ab hrG_sq_coarse (abs_nonneg _) (by positivity)
          _ = 41 * M ^ 6 * ε ^ 6 := by ring
      have hM6e6_nn : 0 ≤ M ^ 6 * ε ^ 6 := by positivity
      have b5 : |(r_G ^ 2 * ρ_G ^ 2 - r2_lead * (c2 * ε ^ 2)) / 6| ≤ 34 * M ^ 6 * ε ^ 6 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        linarith only [hrρ_prod_diff, hM6e6_nn]
      have b6 : |(ρ_G ^ 4 - (c2 * ε ^ 2) ^ 2) / 12| ≤ 25 * M ^ 6 * ε ^ 6 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
        linarith only [hρG_pow4_diff]
      have s1 := abs_sub_le_add_abs
        (2 * (lhs_d4 - ((1 - θ) * rhs1_d4 + θ * rhs2_d4)) +
          (((1 - θ) ^ 3 + θ ^ 3 - 1) / 3) * (r_G ^ 2 - r2_full) +
          (((1 - θ) ^ 5 + θ ^ 5 - 1) / 60) * (r_G ^ 4 - r2_lead ^ 2) +
          (((1 - θ) ^ 3 * (a * ε) ^ 2 + θ ^ 3 * (b * ε) ^ 2) / 6) * (r_G ^ 2 - r2_lead) -
          (r_G ^ 2 * ρ_G ^ 2 - r2_lead * (c2 * ε ^ 2)) / 6)
        ((ρ_G ^ 4 - (c2 * ε ^ 2) ^ 2) / 12)
      have s2 := abs_sub_le_add_abs
        (2 * (lhs_d4 - ((1 - θ) * rhs1_d4 + θ * rhs2_d4)) +
          (((1 - θ) ^ 3 + θ ^ 3 - 1) / 3) * (r_G ^ 2 - r2_full) +
          (((1 - θ) ^ 5 + θ ^ 5 - 1) / 60) * (r_G ^ 4 - r2_lead ^ 2) +
          (((1 - θ) ^ 3 * (a * ε) ^ 2 + θ ^ 3 * (b * ε) ^ 2) / 6) * (r_G ^ 2 - r2_lead))
        ((r_G ^ 2 * ρ_G ^ 2 - r2_lead * (c2 * ε ^ 2)) / 6)
      have s3 := abs_add_le
        (2 * (lhs_d4 - ((1 - θ) * rhs1_d4 + θ * rhs2_d4)) +
          (((1 - θ) ^ 3 + θ ^ 3 - 1) / 3) * (r_G ^ 2 - r2_full) +
          (((1 - θ) ^ 5 + θ ^ 5 - 1) / 60) * (r_G ^ 4 - r2_lead ^ 2))
        ((((1 - θ) ^ 3 * (a * ε) ^ 2 + θ ^ 3 * (b * ε) ^ 2) / 6) * (r_G ^ 2 - r2_lead))
      have s4 := abs_add_le
        (2 * (lhs_d4 - ((1 - θ) * rhs1_d4 + θ * rhs2_d4)) +
          (((1 - θ) ^ 3 + θ ^ 3 - 1) / 3) * (r_G ^ 2 - r2_full))
        ((((1 - θ) ^ 5 + θ ^ 5 - 1) / 60) * (r_G ^ 4 - r2_lead ^ 2))
      have s5 := abs_add_le
        (2 * (lhs_d4 - ((1 - θ) * rhs1_d4 + θ * rhs2_d4)))
        ((((1 - θ) ^ 3 + θ ^ 3 - 1) / 3) * (r_G ^ 2 - r2_full))
      linarith only [s1, s2, s3, s4, s5, b1, b2, b3, b4, b5, b6, hM6e6_nn]
    have hm := mul_le_mul_of_nonneg_left h_ρ2_err (sq_nonneg T)
    rw [← abs_of_nonneg (sq_nonneg T), ← abs_mul, abs_of_nonneg (sq_nonneg T)] at hm
    have hlhs : T ^ 2 * (ρ_G ^ 2 - 2 * (
          (1 - θ) * (1 + ((1 - θ) ^ 2 * r2_full) / 6 + ((1 - θ) ^ 4 * r2_lead ^ 2) / 120 +
            (a * ε) ^ 2 / 2 + ((1 - θ) ^ 2 * r2_lead * (a * ε) ^ 2) / 12 + (a * ε) ^ 4 / 24) +
          θ * (1 + (θ ^ 2 * r2_full) / 6 + (θ ^ 4 * r2_lead ^ 2) / 120 +
            (b * ε) ^ 2 / 2 + (θ ^ 2 * r2_lead * (b * ε) ^ 2) / 12 + (b * ε) ^ 4 / 24) -
          (1 + r2_full / 6 + r2_lead ^ 2 / 120 + (r2_lead * (c2 * ε ^ 2)) / 12 +
            (c2 * ε ^ 2) ^ 2 / 24))) =
        (T * ρ_G) ^ 2 - ((s ^ 2 + q ^ 2) * ε ^ 2 - (2 / 3) * s * q * a * b * ε ^ 4) := by
      rw [mul_sub, h_exact_poly]
      ring
    rw [hlhs] at hm
    linarith only [hm, (by ring : T ^ 2 * (500 * M ^ 6 * ε ^ 6) = 500 * T ^ 2 * M ^ 6 * ε ^ 6)]
  -- Finally, combine `log(2 cosh(T ρ_G))` and `log(2 cosh(w_L))`
  have hsq_le_one : s ^ 2 + q ^ 2 ≤ 1 := by
    have hs_q : (s + q) ^ 2 = 1 := by rw [hsq1]; norm_num
    have hsq_pos : 0 < s * q := mul_pos hs0 hq
    linarith only [hs_q, hsq_pos, (by ring : (s + q) ^ 2 - (s ^ 2 + q ^ 2) = 2 * (s * q))]
  let w_L := ε * Real.sqrt (s ^ 2 + q ^ 2)
  have hwL_sq : w_L ^ 2 = (s ^ 2 + q ^ 2) * ε ^ 2 := by
    dsimp [w_L]; rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  have hwL_abs : |w_L| ≤ 1 / 4 := by
    have h_sqrt_le1 : Real.sqrt (s ^ 2 + q ^ 2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hsq_le_one
    dsimp [w_L]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      |ε| * Real.sqrt (s ^ 2 + q ^ 2) ≤ (1 / 4) * 1 :=
        mul_le_mul hε_quarter h_sqrt_le1 (Real.sqrt_nonneg _) (by norm_num)
      _ = 1 / 4 := mul_one _
  have hlogG_t := log_two_cosh_taylor6 hTρ_abs
  have hlogL_t := log_two_cosh_taylor6 hwL_abs
  have hM6_12 : M ^ 6 ≤ M ^ 12 := by
    have hM6_1 : 1 ≤ M ^ 6 := one_le_pow' 6 hM_ge1
    have hm := mul_le_mul_of_nonneg_left hM6_1 (by positivity : 0 ≤ M ^ 6)
    linarith only [hm, (by ring : M ^ 6 * 1 = M ^ 6), (by ring : M ^ 6 * M ^ 6 = M ^ 12)]
  have hTρ6 : (T * ρ_G) ^ 6 ≤ (T + 1) ^ 6 * M ^ 12 * ε ^ 6 := by
    have hp6 := pow_le_pow_left₀ (mul_nonneg hT.le hρG_nn) hTρ_le_TM 6
    have hrhs_eq : ((T + 1) * M * |ε|) ^ 6 = (T + 1) ^ 6 * M ^ 6 * ε ^ 6 := by
      rw [mul_pow, mul_pow]
      have : |ε| ^ 6 = (|ε| ^ 2) ^ 3 := by ring
      rw [this, sq_abs]; ring
    rw [hrhs_eq] at hp6
    have hm := mul_le_mul_of_nonneg_left hM6_12 (show 0 ≤ (T + 1) ^ 6 by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hm (show 0 ≤ ε ^ 6 by positivity)
    linarith only [hp6, hm2,
      (by ring : (T + 1) ^ 6 * M ^ 6 * ε ^ 6 = ((T + 1) ^ 6 * M ^ 6) * ε ^ 6),
      (by ring : (T + 1) ^ 6 * M ^ 12 * ε ^ 6 = ((T + 1) ^ 6 * M ^ 12) * ε ^ 6)]
  have hwL6 : w_L ^ 6 ≤ (T + 1) ^ 6 * M ^ 12 * ε ^ 6 := by
    have h1 : w_L ^ 2 ≤ ε ^ 2 := by
      rw [hwL_sq]
      exact mul_le_of_le_one_left' (sq_nonneg ε) hsq_le_one
    have hp := pow_le_pow_left₀ (sq_nonneg w_L) h1 3
    have hTM_1 : 1 ≤ (T + 1) ^ 6 * M ^ 12 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow' 6 (by linarith only [hT])) (one_le_pow' 12 hM_ge1)
    have hm := mul_le_mul_of_nonneg_right hTM_1 (show 0 ≤ ε ^ 6 by positivity)
    linarith only [hp, hm, (by ring : (w_L ^ 2) ^ 3 = w_L ^ 6),
      (by ring : (ε ^ 2) ^ 3 = 1 * ε ^ 6)]
  have hTρ_pow4_diff :
      |(T * ρ_G) ^ 4 - w_L ^ 4| ≤ 300 * (T + 1) ^ 6 * M ^ 12 * ε ^ 6 := by
    have hwL4 : w_L ^ 4 = (T ^ 2 * c2 * ε ^ 2) ^ 2 := by
      rw [hc2_T]
      have : w_L ^ 4 = (w_L ^ 2) ^ 2 := by ring
      rw [this, hwL_sq]
    have h_eq : (T * ρ_G) ^ 4 - w_L ^ 4 = T ^ 4 * (ρ_G ^ 4 - (c2 * ε ^ 2) ^ 2) := by
      rw [hwL4]; ring
    rw [h_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ T ^ 4)]
    have hm := mul_le_mul_of_nonneg_left hρG_pow4_diff (by positivity : 0 ≤ T ^ 4)
    have hT4_6 : T ^ 4 ≤ (T + 1) ^ 6 := by
      have h1 : T ^ 4 ≤ (T + 1) ^ 4 := pow_le_pow_left₀ hT.le (by linarith only) 4
      have h2 : 1 ≤ (T + 1) ^ 2 := one_le_pow' 2 (by linarith only [hT])
      have hm1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (T + 1) ^ 4 by positivity)
      linarith only [h1, hm1, (by ring : (T + 1) ^ 4 * (T + 1) ^ 2 = (T + 1) ^ 6),
        (by ring : (T + 1) ^ 4 * 1 = (T + 1) ^ 4)]
    have hTM := mul_le_mul hT4_6 hM6_12 (by positivity) (by positivity)
    have hTM_e := mul_le_mul_of_nonneg_right hTM (show 0 ≤ 300 * ε ^ 6 by positivity)
    linarith only [hm, hTM_e,
      (by ring : T ^ 4 * (300 * M ^ 6 * ε ^ 6) = (T ^ 4 * M ^ 6) * (300 * ε ^ 6)),
      (by ring : 300 * (T + 1) ^ 6 * M ^ 12 * ε ^ 6 = ((T + 1) ^ 6 * M ^ 12) * (300 * ε ^ 6))]
  have hTρ_sq_TM :
      |(T * ρ_G) ^ 2 - ((s ^ 2 + q ^ 2) * ε ^ 2 - (2 / 3) * s * q * a * b * ε ^ 4)| ≤
        500 * (T + 1) ^ 6 * M ^ 12 * ε ^ 6 := by
    have hT2_6 : T ^ 2 ≤ (T + 1) ^ 6 := by
      have h1 : T ^ 2 ≤ (T + 1) ^ 2 := pow_le_pow_left₀ hT.le (by linarith only) 2
      have h2 : 1 ≤ (T + 1) ^ 4 := one_le_pow' 4 (by linarith only [hT])
      have hm1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (T + 1) ^ 2 by positivity)
      linarith only [h1, hm1, (by ring : (T + 1) ^ 2 * (T + 1) ^ 4 = (T + 1) ^ 6),
        (by ring : (T + 1) ^ 2 * 1 = (T + 1) ^ 2)]
    have hTM := mul_le_mul hT2_6 hM6_12 (by positivity) (by positivity)
    have hTM_e := mul_le_mul_of_nonneg_right hTM (show 0 ≤ 500 * ε ^ 6 by positivity)
    linarith only [hTρ_sq_taylor, hTM_e,
      (by ring : 500 * T ^ 2 * M ^ 6 * ε ^ 6 = (T ^ 2 * M ^ 6) * (500 * ε ^ 6)),
      (by ring : 500 * (T + 1) ^ 6 * M ^ 12 * ε ^ 6 = ((T + 1) ^ 6 * M ^ 12) * (500 * ε ^ 6))]
  have h_decomp :
      (Real.log (2 * Real.cosh (T * ρ_G)) - Real.log (2 * Real.cosh w_L)) -
        (-(1 / 3 : ℝ) * s * q * a * b) * ε ^ 4 =
      (Real.log (2 * Real.cosh (T * ρ_G)) -
        (Real.log 2 + (T * ρ_G) ^ 2 / 2 - (T * ρ_G) ^ 4 / 12)) -
      (Real.log (2 * Real.cosh w_L) -
        (Real.log 2 + w_L ^ 2 / 2 - w_L ^ 4 / 12)) +
      (1 / 2 : ℝ) * ((T * ρ_G) ^ 2 -
        ((s ^ 2 + q ^ 2) * ε ^ 2 - (2 / 3) * s * q * a * b * ε ^ 4)) -
      ((T * ρ_G) ^ 4 - w_L ^ 4) / 12 := by
    rw [hwL_sq]
    ring
  rw [h_decomp]
  have t1 := abs_sub_le_add_abs
    ((Real.log (2 * Real.cosh (T * ρ_G)) -
      (Real.log 2 + (T * ρ_G) ^ 2 / 2 - (T * ρ_G) ^ 4 / 12)) -
    (Real.log (2 * Real.cosh w_L) -
      (Real.log 2 + w_L ^ 2 / 2 - w_L ^ 4 / 12)) +
    (1 / 2 : ℝ) * ((T * ρ_G) ^ 2 -
      ((s ^ 2 + q ^ 2) * ε ^ 2 - (2 / 3) * s * q * a * b * ε ^ 4)))
    (((T * ρ_G) ^ 4 - w_L ^ 4) / 12)
  have t2 := abs_add_le
    ((Real.log (2 * Real.cosh (T * ρ_G)) -
      (Real.log 2 + (T * ρ_G) ^ 2 / 2 - (T * ρ_G) ^ 4 / 12)) -
    (Real.log (2 * Real.cosh w_L) -
      (Real.log 2 + w_L ^ 2 / 2 - w_L ^ 4 / 12)))
    ((1 / 2 : ℝ) * ((T * ρ_G) ^ 2 -
      ((s ^ 2 + q ^ 2) * ε ^ 2 - (2 / 3) * s * q * a * b * ε ^ 4)))
  have t3 := abs_sub_le_add_abs
    (Real.log (2 * Real.cosh (T * ρ_G)) -
      (Real.log 2 + (T * ρ_G) ^ 2 / 2 - (T * ρ_G) ^ 4 / 12))
    (Real.log (2 * Real.cosh w_L) -
      (Real.log 2 + w_L ^ 2 / 2 - w_L ^ 4 / 12))
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)] at t1
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at t2
  have hlogG_e6 := le_trans hlogG_t (mul_le_mul_of_nonneg_left hTρ6 (by norm_num : (0 : ℝ) ≤ 12))
  have hlogL_e6 := le_trans hlogL_t (mul_le_mul_of_nonneg_left hwL6 (by norm_num : (0 : ℝ) ≤ 12))
  have h_tm_nn : 0 ≤ (T + 1) ^ 6 * M ^ 12 * ε ^ 6 :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hT]) 6) (pow_nonneg hM_pos.le 12))
      (by positivity)
  unfold pauliLowerRemConst
  linarith only [t1, t2, t3, hlogG_e6, hlogL_e6, hTρ_sq_TM, hTρ_pow4_diff, h_tm_nn,
    (by ring : 12 * ((T + 1) ^ 6 * M ^ 12 * ε ^ 6) + 12 * ((T + 1) ^ 6 * M ^ 12 * ε ^ 6) +
        (1 / 2) * (500 * (T + 1) ^ 6 * M ^ 12 * ε ^ 6) +
        (300 * (T + 1) ^ 6 * M ^ 12 * ε ^ 6) / 12 =
      299 * ((T + 1) ^ 6 * M ^ 12 * ε ^ 6)),
    (by ring : 10000 * (T + 1) ^ 6 * M ^ 12 * ε ^ 6 =
      10000 * ((T + 1) ^ 6 * M ^ 12 * ε ^ 6))]

/-- **Exact Sharp Fourth-Order Lower Asymptotic Law on the Noncommuting Pauli Qubit**:
For `0 < s < 1` (`q = 1 - s`) and `a, b > 0`, as `ε → 0` (both two-sided `ε ≠ 0` and one-sided
`ε ↓ 0`),
`(log G(ε) - log L(ε)) / ε^4 → -(1 / 3) s (1 - s) a b`,
establishing dimension-free sharpness of the lower `-Θ(a b)` product law simultaneously on the same
fixed `2 × 2` noncommuting qubit family. -/
theorem tendsto_pauli_lower_fourth_order
    {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun ε : ℝ =>
      (Real.log (lowerGeomMeanTrace s a b (pauliP ε) (pauliQ ε)) -
        Real.log (logEuclideanTrace s (pauliP ε) (pauliQ ε))) / ε ^ 4)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 3 : ℝ) * s * (1 - s) * a * b)) ∧
    Tendsto (fun ε : ℝ =>
      (Real.log (lowerGeomMeanTrace s a b (pauliP ε) (pauliQ ε)) -
        Real.log (logEuclideanTrace s (pauliP ε) (pauliQ ε))) / ε ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / 3 : ℝ) * s * (1 - s) * a * b)) := by
  let q := 1 - s
  have hq : 0 < q := sub_pos.mpr hs1
  let T := s / a + q / b
  have hT : 0 < T := add_pos (div_pos hs0 ha) (div_pos hq hb)
  let θ := (q / b) / T
  have hθ0 : 0 < θ := div_pos (div_pos hq hb) hT
  have hθ1 : θ < 1 := by
    dsimp [θ]; rw [div_lt_one hT]; dsimp [T]; linarith [div_pos hs0 ha]
  have hTθ : T * θ = q / b := mul_div_cancel₀ (q / b) hT.ne'
  have hT1mθ : T * (1 - θ) = s / a := by
    have : T * (1 - θ) = T - T * θ := by ring
    rw [this, hTθ]; dsimp [T]; ring
  let M := a + b + 1
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  let δ := min (1 / 4 : ℝ) (1 / (4 * (T + 1) * M))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hCG_nn : 0 ≤ pauliLowerRemConst T M := pauliLowerRemConst_nonneg hT.le hM_nn
  refine tendsto_div_pow_four_of_abs_sub_le hδ hCG_nn fun ε hne hε_lt => ?_
  have hε_quarter : |ε| ≤ 1 / 4 := (lt_of_lt_of_le hε_lt (min_le_left _ _)).le
  have hε_TM : (T + 1) * M * |ε| ≤ 1 / 4 := by
    have h1 : |ε| ≤ 1 / (4 * (T + 1) * M) := (lt_of_lt_of_le hε_lt (min_le_right _ _)).le
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (T + 1) * M by positivity)
    have h3 : ((T + 1) * M) * (1 / (4 * (T + 1) * M)) = 1 / 4 := by
      field_simp [(by positivity : T + 1 ≠ 0), (by positivity : M ≠ 0)]
    rwa [h3] at h2
  obtain ⟨hcG_ge1, hG_closed⟩ := pauli_lowerGeomMean_closed_form hs0 hs1 ha hb hne
  have hL_closed := (pauli_logEuclidean_closed_form s ε).2
  rw [hG_closed, hL_closed]
  exact pauli_lower_sixth_order_bound hs0 hq (by dsimp [q]; ring) ha hb hT hθ0 hθ1 hTθ hT1mθ
    rfl hne hε_quarter hε_TM rfl hcG_ge1

end PureBoundaryPower



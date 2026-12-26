module

public import QuantumReversibility.ReversibilityRateLock
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Exponential-Sum Zero Multiplicity Bounds, Log-Partition Variance, and Rational Reversibility

This module formalizes the complex-analytic and Diophantine core of zero-error asymptotic
reversibility for finite-hypothesis quantum statistical experiments:

1. **Theorem A — Vandermonde Zero-Multiplicity Bound (`expSum_not_all_first_m_derivs_zero`,
   `expSum_zeroOrder_bounds`)**:
   For `m ≥ 2` distinct real exponents `λ : Fin m → ℝ` and strictly positive weights `w > 0`,
   the complex exponential sum `f(z) = ∑_a w_a exp(z λ_a)` can never have its first `m`
   derivatives `f^{(0)}(z₀), ..., f^{(m-1)}(z₀)` vanish simultaneously at any `z₀ ∈ ℂ`
   (by Vandermonde matrix nonsingularity). Consequently, at every complex zero `z₀`, the
   analytic zero multiplicity `k` satisfies `1 ≤ k ≤ m - 1`.
2. **Theorem B — Log-Partition Strictly Positive Gibbs Variance, Non-Affineness, Fourier/Cauchy
   Linear-Growth Coefficient Vanishing, and Unconditional Zero Existence**:
   - On `ℝ`, `(d²/dt²) log(∑_a w_a e^{t λ_a}) = Var_{p(t)}(λ) > 0` (`m ≥ 2`, injective `λ`,
     `w > 0`), hence `∑_a w_a e^{t λ_a}` is never of the form `e^{α t + β}`;
   - Circle real-part linear growth bound `‖c_j‖ L^j ≤ 2 (C (1 + L) - Re c₀)` for arbitrarily
     large `L > 0` forces `c_j = 0` for all `j ≥ 2` (affineness);
   - Combining Morera entire primitives (`Differentiable.isExactOn_univ`), Borel-Carathéodory
     (`Complex.borelCaratheodory`), Cauchy derivative estimates, and strictly positive Gibbs
     variance proves **unconditionally** that `f` possesses at least one complex zero `z₀ ∈ ℂ`.
3. **Theorem C — Differential Identity `f'_X f_Y = r f'_Y f_X` Forces Rational Coprime Dimension
   Bounds (`expSum_diff_eq_forces_rational_coprime_bounds`)**:
   Comparison of zero orders via Leibniz's `(k_X + k_Y - 1)`-th derivative collapse forces
   `k_X = r k_Y`, reducing `r = p / q` to coprime positive integers satisfying the tight bounds
   `1 ≤ p ≤ m_X - 1 ≤ d_X - 1` and `1 ≤ q ≤ m_Y - 1 ≤ d_Y - 1`.
4. **Theorem D — Three-Way Equivalence Master Theorem (`asymptotic_reversibility_three_way_equiv`)**:
   Under an identification-complete family of interior experiment monotones, unassisted (or
   same-support catalytic) lossless round-trip rate `R(X → Y) R(Y → X) = 1`, global log-ratio
   proportionality `log φ(X) = r log φ(Y)`, and bounded coprime block exact CPTP interconversion
   `X^{⊗ q} ↔ Y^{⊗ p}` (`1 ≤ p ≤ d_X - 1`, `1 ≤ q ≤ d_Y - 1`, `Nat.Coprime p q`) are all equivalent.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumReversibility

open Matrix BigOperators Metric

/-! ## 1. Complex Exponential Sums and Iterated Complex Derivatives -/

/-- Parameterized complex exponential sum `∑ a : Fin m, c_a exp(z λ_a)`. -/
def cExpSum {m : ℕ} (c : Fin m → ℂ) (lam : Fin m → ℝ) (z : ℂ) : ℂ :=
  ∑ a : Fin m, c a * Complex.exp (z * (lam a : ℂ))

/-- Positive-weight real-exponent complex exponential sum `f(z) = ∑ a : Fin m, w_a exp(z λ_a)`. -/
def expSum {m : ℕ} (w lam : Fin m → ℝ) (z : ℂ) : ℂ :=
  cExpSum (fun a => (w a : ℂ)) lam z

lemma hasDerivAt_cExpSum {m : ℕ} (c : Fin m → ℂ) (lam : Fin m → ℝ) (z : ℂ) :
    HasDerivAt (cExpSum c lam) (cExpSum (fun a => c a * (lam a : ℂ)) lam z) z := by
  unfold cExpSum
  have hterm : ∀ a ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun z : ℂ => c a * Complex.exp (z * (lam a : ℂ)))
        (c a * (lam a : ℂ) * Complex.exp (z * (lam a : ℂ))) z := by
    intro a _
    have h1 : HasDerivAt (fun z : ℂ => z * (lam a : ℂ)) (lam a : ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (lam a : ℂ)
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp (z * (lam a : ℂ)))
        (Complex.exp (z * (lam a : ℂ)) * (lam a : ℂ)) z := h1.cexp
    convert h2.const_mul (c a) using 1
    ring
  simpa using HasDerivAt.fun_sum hterm

lemma differentiable_cExpSum {m : ℕ} (c : Fin m → ℂ) (lam : Fin m → ℝ) :
    Differentiable ℂ (cExpSum c lam) :=
  fun z => (hasDerivAt_cExpSum c lam z).differentiableAt

lemma differentiable_expSum {m : ℕ} (w lam : Fin m → ℝ) :
    Differentiable ℂ (expSum w lam) :=
  differentiable_cExpSum _ lam

lemma deriv_cExpSum {m : ℕ} (c : Fin m → ℂ) (lam : Fin m → ℝ) :
    deriv (cExpSum c lam) = cExpSum (fun a => c a * (lam a : ℂ)) lam := by
  ext z
  exact (hasDerivAt_cExpSum c lam z).deriv

lemma iteratedDeriv_cExpSum {m : ℕ} (c : Fin m → ℂ) (lam : Fin m → ℝ) :
    ∀ k : ℕ, iteratedDeriv k (cExpSum c lam) =
      cExpSum (fun a => c a * (lam a : ℂ) ^ k) lam
  | 0 => by
    ext z
    simp [iteratedDeriv_zero, cExpSum]
  | k + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_cExpSum c lam k, deriv_cExpSum]
    congr 1
    ext a
    rw [pow_succ, mul_assoc]

lemma iteratedDeriv_expSum {m : ℕ} (w lam : Fin m → ℝ) (k : ℕ) (z₀ : ℂ) :
    iteratedDeriv k (expSum w lam) z₀ =
      ∑ a : Fin m, ((lam a : ℂ) ^ k) * ((w a : ℂ) * Complex.exp (z₀ * (lam a : ℂ))) := by
  change iteratedDeriv k (cExpSum (fun a => (w a : ℂ)) lam) z₀ = _
  rw [iteratedDeriv_cExpSum]
  unfold cExpSum
  refine Finset.sum_congr rfl fun a _ => by ring

/-! ## 2. Theorem A: Vandermonde Zero-Multiplicity Upper Bound -/

/-- **Theorem A (Vandermonde Derivative Non-Vanishing Theorem)**:
    For `m ≥ 1` distinct real exponents `lam : Fin m → ℝ` (`Function.Injective lam`) and strictly
    positive weights `w : Fin m → ℝ` (`∀ a, 0 < w a`), at EVERY complex point `z₀ ∈ ℂ`, the first
    `m` derivatives `f^{(0)}(z₀), ..., f^{(m-1)}(z₀)` cannot simultaneously vanish. -/
theorem expSum_not_all_first_m_derivs_zero {m : ℕ} (hm : 1 ≤ m)
    {w lam : Fin m → ℝ} (hlam : Function.Injective lam) (hw : ∀ a : Fin m, 0 < w a)
    (z₀ : ℂ) :
    ¬ (∀ k : ℕ, k < m → iteratedDeriv k (expSum w lam) z₀ = 0) := by
  intro hall
  let μ : Fin m → ℂ := fun a => (lam a : ℂ)
  let u : Fin m → ℂ := fun a => (w a : ℂ) * Complex.exp (z₀ * (lam a : ℂ))
  let V : Matrix (Fin m) (Fin m) ℂ := (Matrix.vandermonde μ)ᵀ
  have hVu : V *ᵥ u = 0 := by
    ext k
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, V, transpose_apply,
      Matrix.vandermonde_apply]
    have hk := hall k.1 k.2
    rw [iteratedDeriv_expSum] at hk
    simpa [μ, u] using hk
  have hμ_inj : Function.Injective μ := Complex.ofReal_injective.comp hlam
  have hdetV : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    intro h0
    rw [Matrix.det_vandermonde_eq_zero_iff] at h0
    rcases h0 with ⟨i, j, hij_eq, hij_ne⟩
    exact hij_ne (hμ_inj hij_eq)
  have hdet_unit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdetV
  have hu0 : u = 0 := by
    calc u = (V⁻¹ * V) *ᵥ u := by rw [Matrix.nonsing_inv_mul V hdet_unit, one_mulVec]
      _ = V⁻¹ *ᵥ (V *ᵥ u) := (Matrix.mulVec_mulVec u V⁻¹ V).symm
      _ = 0 := by rw [hVu, mulVec_zero]
  let a₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩
  have ha₀ : u a₀ = 0 := congrFun hu0 a₀
  dsimp [u] at ha₀
  rcases mul_eq_zero.mp ha₀ with hw0 | hexp0
  · exact (ne_of_gt (hw a₀)) (Complex.ofReal_eq_zero.mp hw0)
  · exact Complex.exp_ne_zero _ hexp0

/-- StrictMono specialization of `expSum_not_all_first_m_derivs_zero`. -/
theorem expSum_not_all_first_m_derivs_zero_of_strictMono {m : ℕ} (hm : 2 ≤ m)
    {w lam : Fin m → ℝ} (hlam : StrictMono lam) (hw : ∀ a : Fin m, 0 < w a) (z₀ : ℂ) :
    ¬ (∀ k : ℕ, k < m → iteratedDeriv k (expSum w lam) z₀ = 0) :=
  expSum_not_all_first_m_derivs_zero (by omega) hlam.injective hw z₀

/-- Analytic zero order (multiplicity) of `F : ℂ → ℂ` at `z₀`, defined as the smallest derivative
    order `k` with `iteratedDeriv k F z₀ ≠ 0` (or `0` if all derivatives vanish). -/
def analyticZeroOrder (F : ℂ → ℂ) (z₀ : ℂ) : ℕ :=
  by classical exact if h : ∃ k : ℕ, iteratedDeriv k F z₀ ≠ 0 then Nat.find h else 0

lemma exists_lt_m_iteratedDeriv_expSum_ne_zero {m : ℕ} (hm : 1 ≤ m)
    {w lam : Fin m → ℝ} (hlam : Function.Injective lam) (hw : ∀ a : Fin m, 0 < w a)
    (z₀ : ℂ) :
    ∃ k : ℕ, k < m ∧ iteratedDeriv k (expSum w lam) z₀ ≠ 0 := by
  by_contra h
  push Not at h
  exact expSum_not_all_first_m_derivs_zero hm hlam hw z₀ h

/-- **Theorem A (Complex Zero Multiplicity Bound `1 ≤ k ≤ m - 1`)**:
    At every complex zero `z₀` of `expSum w lam` (`m ≥ 2`, injective `lam`, `w > 0`),
    its zero multiplicity `k = analyticZeroOrder (expSum w lam) z₀` satisfies
    `1 ≤ k ≤ m - 1`, `∀ j < k, f^{(j)}(z₀) = 0`, and `f^{(k)}(z₀) ≠ 0`. -/
theorem expSum_zeroOrder_bounds {m : ℕ} (hm : 2 ≤ m)
    {w lam : Fin m → ℝ} (hlam : Function.Injective lam) (hw : ∀ a : Fin m, 0 < w a)
    {z₀ : ℂ} (hz₀ : expSum w lam z₀ = 0) :
    1 ≤ analyticZeroOrder (expSum w lam) z₀ ∧
    analyticZeroOrder (expSum w lam) z₀ ≤ m - 1 ∧
    (∀ j : ℕ, j < analyticZeroOrder (expSum w lam) z₀ →
      iteratedDeriv j (expSum w lam) z₀ = 0) ∧
    iteratedDeriv (analyticZeroOrder (expSum w lam) z₀) (expSum w lam) z₀ ≠ 0 := by
  classical
  obtain ⟨k₀, hk₀_lt, hk₀_ne⟩ :=
    exists_lt_m_iteratedDeriv_expSum_ne_zero (by omega) hlam hw z₀
  have hex : ∃ k : ℕ, iteratedDeriv k (expSum w lam) z₀ ≠ 0 := ⟨k₀, hk₀_ne⟩
  have hdef : analyticZeroOrder (expSum w lam) z₀ = Nat.find hex := by
    simp [analyticZeroOrder, hex]
  rw [hdef]
  have hspec : iteratedDeriv (Nat.find hex) (expSum w lam) z₀ ≠ 0 := Nat.find_spec hex
  have hmin : ∀ j : ℕ, j < Nat.find hex → iteratedDeriv j (expSum w lam) z₀ = 0 := by
    intro j hj
    by_contra hj_ne
    exact Nat.find_min hex hj hj_ne
  have hle_k₀ : Nat.find hex ≤ k₀ := Nat.find_min' hex hk₀_ne
  have hpos : 1 ≤ Nat.find hex := by
    by_contra hlt1
    have h0 : Nat.find hex = 0 := by omega
    rw [h0, iteratedDeriv_zero] at hspec
    exact hspec hz₀
  refine ⟨hpos, by omega, hmin, hspec⟩

/-! ## 3. Theorem B: Log-Partition Positive Variance, Non-Affineness, and Linear-Growth Lemma -/

/-- Real-axis partition sum `Z(t) = ∑ a : Fin m, w_a exp(t λ_a)`. -/
def realPartSum {m : ℕ} (w lam : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ a : Fin m, w a * Real.exp (t * lam a)

/-- Real-axis log-partition function `log Z(t) = log (∑ a, w_a exp(t λ_a))`. -/
def logPartFn {m : ℕ} (w lam : Fin m → ℝ) (t : ℝ) : ℝ :=
  Real.log (realPartSum w lam t)

/-- Gibbs tilted probability weights `p_a(t) = w_a exp(t λ_a) / Z(t)`. -/
def gibbsProb {m : ℕ} (w lam : Fin m → ℝ) (t : ℝ) (a : Fin m) : ℝ :=
  (w a * Real.exp (t * lam a)) / realPartSum w lam t

/-- Gibbs tilted expectation `E_{p(t)}[λ] = ∑ a, p_a(t) λ_a`. -/
def gibbsMean {m : ℕ} (w lam : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ a : Fin m, gibbsProb w lam t a * lam a

/-- Gibbs tilted variance `Var_{p(t)}(λ) = ∑ a, p_a(t) (λ_a - E_{p(t)}[λ])²`. -/
def gibbsVar {m : ℕ} (w lam : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ a : Fin m, gibbsProb w lam t a * (lam a - gibbsMean w lam t) ^ 2

lemma realPartSum_pos {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ} (hw : ∀ a, 0 < w a)
    (lam : Fin m → ℝ) (t : ℝ) :
    0 < realPartSum w lam t := by
  let a₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩
  exact Finset.sum_pos' (fun a _ => mul_nonneg (le_of_lt (hw a)) (le_of_lt (Real.exp_pos _)))
    ⟨a₀, Finset.mem_univ a₀, mul_pos (hw a₀) (Real.exp_pos _)⟩

lemma expSum_ofReal_eq_realPartSum {m : ℕ} (w lam : Fin m → ℝ) (t : ℝ) :
    expSum w lam (t : ℂ) = (realPartSum w lam t : ℂ) := by
  simp only [expSum, cExpSum, realPartSum, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_exp]

lemma gibbsProb_pos {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ} (hw : ∀ a, 0 < w a)
    (lam : Fin m → ℝ) (t : ℝ) (a : Fin m) :
    0 < gibbsProb w lam t a :=
  div_pos (mul_pos (hw a) (Real.exp_pos _)) (realPartSum_pos hm hw lam t)

lemma gibbsProb_sum_one {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ} (hw : ∀ a, 0 < w a)
    (lam : Fin m → ℝ) (t : ℝ) :
    ∑ a : Fin m, gibbsProb w lam t a = 1 := by
  unfold gibbsProb
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (realPartSum_pos hm hw lam t))

/-- Strictly positive Gibbs variance `Var_{p(t)}(λ) > 0` for `m ≥ 2` distinct exponents. -/
theorem gibbsVar_pos {m : ℕ} (hm : 2 ≤ m)
    {w lam : Fin m → ℝ} (hlam : Function.Injective lam) (hw : ∀ a, 0 < w a) (t : ℝ) :
    0 < gibbsVar w lam t := by
  let a₀ : Fin m := ⟨0, by omega⟩
  let a₁ : Fin m := ⟨1, by omega⟩
  have hne01 : a₀ ≠ a₁ := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [a₀, a₁] at hv
  have hlam_ne : lam a₀ ≠ lam a₁ := fun h => hne01 (hlam h)
  have hex : ∃ a : Fin m, lam a ≠ gibbsMean w lam t := by
    by_cases h0 : lam a₀ = gibbsMean w lam t
    · exact ⟨a₁, fun h1 => hlam_ne (h0.trans h1.symm)⟩
    · exact ⟨a₀, h0⟩
  rcases hex with ⟨a_star, ha_star⟩
  refine Finset.sum_pos'
    (fun a _ => mul_nonneg (le_of_lt (gibbsProb_pos (by omega) hw lam t a)) (sq_nonneg _))
    ⟨a_star, Finset.mem_univ a_star,
      mul_pos (gibbsProb_pos (by omega) hw lam t a_star)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr ha_star))⟩

lemma hasDerivAt_realPartSum_weighted {m : ℕ} (c lam : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ a : Fin m, c a * Real.exp (s * lam a))
      (∑ a : Fin m, c a * lam a * Real.exp (t * lam a)) t := by
  have hterm : ∀ a ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun s : ℝ => c a * Real.exp (s * lam a))
        (c a * lam a * Real.exp (t * lam a)) t := by
    intro a _
    have h1 : HasDerivAt (fun s : ℝ => s * lam a) (lam a) t := by
      simpa using (hasDerivAt_id t).mul_const (lam a)
    convert h1.exp.const_mul (c a) using 1
    ring
  simpa using HasDerivAt.fun_sum hterm

lemma hasDerivAt_logPartFn {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ} (hw : ∀ a, 0 < w a)
    (lam : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (logPartFn w lam) (gibbsMean w lam t) t := by
  have hZ := hasDerivAt_realPartSum_weighted w lam t
  have hZpos : realPartSum w lam t ≠ 0 := ne_of_gt (realPartSum_pos hm hw lam t)
  have hlog : HasDerivAt (logPartFn w lam)
      ((∑ a : Fin m, w a * lam a * Real.exp (t * lam a)) / realPartSum w lam t) t :=
    hZ.log hZpos
  refine hlog.congr_deriv ?_
  unfold gibbsMean gibbsProb
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma deriv_logPartFn {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ} (hw : ∀ a, 0 < w a)
    (lam : Fin m → ℝ) :
    deriv (logPartFn w lam) = gibbsMean w lam := by
  ext t
  exact (hasDerivAt_logPartFn hm hw lam t).deriv

/-- **Theorem B.1 (Second Derivative of Log-Partition Equals Strictly Positive Gibbs Variance)**:
    `(d²/dt²) log(∑_a w_a e^{t λ_a}) = Var_{p(t)}(λ) > 0` for all `t ∈ ℝ`. -/
theorem logPartFn_second_deriv_eq_gibbsVar {m : ℕ} (hm : 2 ≤ m)
    {w lam : Fin m → ℝ} (hlam : Function.Injective lam) (hw : ∀ a, 0 < w a) (t : ℝ) :
    deriv (deriv (logPartFn w lam)) t = gibbsVar w lam t ∧ 0 < gibbsVar w lam t := by
  rw [deriv_logPartFn (by omega) hw lam]
  have hN := hasDerivAt_realPartSum_weighted (fun a => w a * lam a) lam t
  have hD := hasDerivAt_realPartSum_weighted w lam t
  have hD_ne : realPartSum w lam t ≠ 0 := ne_of_gt (realPartSum_pos (by omega) hw lam t)
  have hquot : HasDerivAt (gibbsMean w lam)
      (((∑ a : Fin m, w a * lam a * lam a * Real.exp (t * lam a)) * realPartSum w lam t -
        (∑ a : Fin m, w a * lam a * Real.exp (t * lam a)) *
          (∑ a : Fin m, w a * lam a * Real.exp (t * lam a))) /
        (realPartSum w lam t) ^ 2) t := by
    have heq : gibbsMean w lam =
        fun s => (∑ a : Fin m, (w a * lam a) * Real.exp (s * lam a)) / realPartSum w lam s := by
      ext s
      unfold gibbsMean gibbsProb
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [heq]
    exact hN.div hD hD_ne
  rw [hquot.deriv]
  refine ⟨?_, gibbsVar_pos hm hlam hw t⟩
  set Z := realPartSum w lam t
  set μ := gibbsMean w lam t
  have hZ_ne : Z ≠ 0 := hD_ne
  have hμ_eq : (∑ a : Fin m, w a * lam a * Real.exp (t * lam a)) / Z = μ := by
    dsimp [μ, Z]
    unfold gibbsMean gibbsProb
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => by ring
  have h2_eq : (∑ a : Fin m, w a * lam a * lam a * Real.exp (t * lam a)) / Z =
      ∑ a : Fin m, gibbsProb w lam t a * (lam a) ^ 2 := by
    dsimp [Z]
    unfold gibbsProb
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hvar_expand : gibbsVar w lam t =
      (∑ a : Fin m, gibbsProb w lam t a * (lam a) ^ 2) - μ ^ 2 := by
    unfold gibbsVar
    have hexp : ∀ a : Fin m,
        gibbsProb w lam t a * (lam a - μ) ^ 2 =
          gibbsProb w lam t a * (lam a) ^ 2 -
          2 * μ * (gibbsProb w lam t a * lam a) +
          μ ^ 2 * gibbsProb w lam t a := fun a => by ring
    rw [Finset.sum_congr rfl fun a _ => hexp a]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum1 : ∑ a : Fin m, gibbsProb w lam t a = 1 := gibbsProb_sum_one (by omega) hw lam t
    have hsumμ : ∑ a : Fin m, gibbsProb w lam t a * lam a = μ := rfl
    rw [hsum1, hsumμ]
    ring
  rw [hvar_expand, ← h2_eq, ← hμ_eq]
  set S1 := ∑ a : Fin m, w a * lam a * Real.exp (t * lam a)
  set S2 := ∑ a : Fin m, w a * lam a * lam a * Real.exp (t * lam a)
  have hZ2_ne : Z ^ 2 ≠ 0 := pow_ne_zero 2 hZ_ne
  rw [div_eq_iff hZ2_ne]
  calc S2 * Z - S1 * S1
    _ = (S2 / Z) * Z ^ 2 - (S1 / Z) ^ 2 * Z ^ 2 := by
      have hA : (S2 / Z) * Z ^ 2 = S2 * Z := by
        rw [sq, ← mul_assoc, div_mul_cancel₀ S2 hZ_ne]
      have hB : (S1 / Z) ^ 2 * Z ^ 2 = S1 * S1 := by
        rw [← mul_pow, div_mul_cancel₀ S1 hZ_ne, sq]
      rw [hA, hB]
    _ = (S2 / Z - (S1 / Z) ^ 2) * Z ^ 2 := by ring

/-- **Theorem B.2 (Non-Affineness of Positive Distinct Exponential Sums)**:
    No affine function `α t + β` can satisfy `∑_a w_a e^{t λ_a} = e^{α t + β}` on `ℝ`. -/
theorem realPartSum_not_exp_affine {m : ℕ} (hm : 2 ≤ m)
    {w lam : Fin m → ℝ} (hlam : Function.Injective lam) (hw : ∀ a, 0 < w a) :
    ¬ (∃ α β : ℝ, ∀ t : ℝ, realPartSum w lam t = Real.exp (α * t + β)) := by
  rintro ⟨α, β, haff⟩
  have hlog_eq : logPartFn w lam = fun t : ℝ => α * t + β := by
    ext t
    unfold logPartFn
    rw [haff t, Real.log_exp]
  have hd1 : deriv (logPartFn w lam) = fun _ : ℝ => α := by
    rw [hlog_eq]
    ext t
    have h : HasDerivAt (fun s : ℝ => α * s + β) α t := by
      simpa using ((hasDerivAt_id t).const_mul α).add_const β
    exact h.deriv
  have hd2 : deriv (deriv (logPartFn w lam)) 0 = 0 := by
    rw [hd1, deriv_const]
  have ⟨hvar_eq, hvar_pos⟩ := logPartFn_second_deriv_eq_gibbsVar hm hlam hw 0
  linarith

/-- **Theorem B.3 (Fourier / Cauchy Circle Linear-Growth Vanishing Theorem)**:
    If a power series / entire function coefficient sequence `c : ℕ → ℂ` satisfies the
    real-part linear growth bound `‖c j‖ * L ^ j ≤ 2 * (C * (1 + L) - (c 0).re)` for
    arbitrarily large radii `L > 0`, then all higher-order coefficients `j ≥ 2` vanish! -/
theorem linear_growth_coeff_eq_zero {c : ℕ → ℂ} {C : ℝ}
    {j : ℕ} (hj : 2 ≤ j)
    (hbound : ∀ L₀ : ℝ, ∃ L : ℝ, L₀ ≤ L ∧ 0 < L ∧
      ‖c j‖ * L ^ j ≤ 2 * (C * (1 + L) - (c 0).re)) :
    c j = 0 := by
  by_contra hne
  have ha : 0 < ‖c j‖ := norm_pos_iff.mpr hne
  let B₁ : ℝ := |2 * C| + 1
  let B₀ : ℝ := |2 * C - 2 * (c 0).re| + 1
  have hBpos : 0 < B₁ + B₀ := by
    dsimp [B₁, B₀]
    positivity
  let L_target : ℝ := max 1 ((B₁ + B₀ + 1) / ‖c j‖)
  obtain ⟨L, hL_ge, _, hL_ineq⟩ := hbound L_target
  have hL1 : 1 ≤ L := le_trans (le_max_left 1 _) hL_ge
  have hL_big : (B₁ + B₀ + 1) / ‖c j‖ ≤ L := le_trans (le_max_right 1 _) hL_ge
  have hpow : L ^ 2 ≤ L ^ j := pow_le_pow_right₀ hL1 hj
  have hquad : ‖c j‖ * L ^ 2 ≤ ‖c j‖ * L ^ j :=
    mul_le_mul_of_nonneg_left hpow (le_of_lt ha)
  have hrhs : 2 * (C * (1 + L) - (c 0).re) ≤ (B₁ + B₀) * L := by
    have h1 : 2 * C * L ≤ B₁ * L := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      dsimp [B₁]
      linarith [le_abs_self (2 * C)]
    have h2 : 2 * C - 2 * (c 0).re ≤ B₀ * L := by
      calc 2 * C - 2 * (c 0).re
        _ ≤ B₀ := by dsimp [B₀]; linarith [le_abs_self (2 * C - 2 * (c 0).re)]
        _ = B₀ * 1 := (mul_one B₀).symm
        _ ≤ B₀ * L := mul_le_mul_of_nonneg_left hL1 (by dsimp [B₀]; positivity)
    linarith
  have hle_L2 : ‖c j‖ * (L * L) ≤ (B₁ + B₀) * L := by
    have : ‖c j‖ * L ^ 2 ≤ (B₁ + B₀) * L := le_trans hquad (le_trans hL_ineq hrhs)
    simpa [sq] using this
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hle_L : ‖c j‖ * L ≤ B₁ + B₀ := by
    have h1 : (‖c j‖ * L) * L ≤ (B₁ + B₀) * L := by simpa [mul_assoc] using hle_L2
    exact le_of_mul_le_mul_right h1 hL_pos
  have hgt : B₁ + B₀ + 1 ≤ ‖c j‖ * L := by
    have := (div_le_iff₀ ha).mp hL_big
    linarith
  linarith

/-- Uniform-for-all-`L > 0` corollary of `linear_growth_coeff_eq_zero`: an entire function `g`
    whose Taylor coefficients `c_j = (j!)⁻¹ g^{(j)}(0)` satisfy the circle real-part linear
    growth bound for all `L > 0` has `c_j = 0` for all `j ≥ 2` and is strictly affine! -/
theorem entire_affine_of_linear_growth_coeffs {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {C : ℝ}
    (hbound : ∀ j : ℕ, 1 ≤ j → ∀ L : ℝ, 0 < L →
      ‖((Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j g 0)‖ * L ^ j ≤
        2 * (C * (1 + L) - (g 0).re)) :
    (∀ j : ℕ, 2 ≤ j → (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j g 0 = 0) ∧
    (∀ z : ℂ, g z = g 0 + deriv g 0 * z) := by
  let c : ℕ → ℂ := fun j => (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j g 0
  have hc0 : c 0 = g 0 := by simp [c, iteratedDeriv_zero]
  have hvanish : ∀ j : ℕ, 2 ≤ j → c j = 0 := by
    intro j hj
    apply linear_growth_coeff_eq_zero (c := c) (C := C) hj
    intro L₀
    let L := max L₀ 1
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right L₀ 1)
    refine ⟨L, le_max_left L₀ 1, hL_pos, ?_⟩
    rw [hc0]
    exact hbound j (by omega) L hL_pos
  refine ⟨hvanish, fun z => ?_⟩
  have hts := Complex.hasSum_taylorSeries_of_entire hg 0 z
  simp only [sub_zero, smul_eq_mul] at hts
  have hts' : HasSum (fun n : ℕ => c n * z ^ n) (g z) := by
    refine hts.congr_fun fun n => ?_
    dsimp [c]
    ring
  have hsum : HasSum (fun n : ℕ => c n * z ^ n)
      (∑ n ∈ Finset.range 2, c n * z ^ n) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    simp only [Finset.mem_range] at hn
    have hn2 : 2 ≤ n := by omega
    rw [hvanish n hn2, zero_mul]
  rw [hts'.unique hsum]
  simp [Finset.sum_range_succ, c, iteratedDeriv_zero, iteratedDeriv_one]

/-- Exponential sum norm linear-exponent growth bound:
    `∃ C > 0, ∀ z : ℂ, ‖expSum w lam z‖ ≤ exp (C * (1 + ‖z‖))`. -/
lemma expSum_norm_le_exp_linear {m : ℕ} (hm : 1 ≤ m)
    {w : Fin m → ℝ} (hw : ∀ a, 0 < w a) (lam : Fin m → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖expSum w lam z‖ ≤ Real.exp (C * (1 + ‖z‖)) := by
  let W : ℝ := ∑ a : Fin m, w a
  have hW_pos : 0 < W := by
    let a₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩
    exact Finset.sum_pos' (fun a _ => le_of_lt (hw a)) ⟨a₀, Finset.mem_univ a₀, hw a₀⟩
  let Λ : ℝ := ∑ a : Fin m, |lam a|
  let C : ℝ := max (|Real.log W| + 1) (Λ + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun z => ?_⟩
  have hterm : ∀ a : Fin m,
      ‖(w a : ℂ) * Complex.exp (z * (lam a : ℂ))‖ ≤ w a * Real.exp (Λ * ‖z‖) := by
    intro a
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hw a)), Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (hw a))
    apply Real.exp_le_exp.mpr
    have hre : (z * (lam a : ℂ)).re ≤ ‖z * (lam a : ℂ)‖ := Complex.re_le_norm _
    have hnorm : ‖z * (lam a : ℂ)‖ = ‖z‖ * |lam a| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |lam a| ≤ Λ :=
      Finset.single_le_sum (fun b _ => abs_nonneg (lam b)) (Finset.mem_univ a)
    calc (z * (lam a : ℂ)).re ≤ ‖z‖ * |lam a| := hnorm ▸ hre
      _ ≤ ‖z‖ * Λ := mul_le_mul_of_nonneg_left habs (norm_nonneg z)
      _ = Λ * ‖z‖ := mul_comm _ _
  calc ‖expSum w lam z‖
    _ ≤ ∑ a : Fin m, ‖(w a : ℂ) * Complex.exp (z * (lam a : ℂ))‖ := by
      unfold expSum cExpSum
      exact norm_sum_le Finset.univ _
    _ ≤ ∑ a : Fin m, w a * Real.exp (Λ * ‖z‖) := Finset.sum_le_sum (fun a _ => hterm a)
    _ = W * Real.exp (Λ * ‖z‖) := by rw [← Finset.sum_mul]
    _ = Real.exp (Real.log W + Λ * ‖z‖) := by rw [Real.exp_add, Real.exp_log hW_pos]
    _ ≤ Real.exp (C * (1 + ‖z‖)) := by
      apply Real.exp_le_exp.mpr
      have h1 : Real.log W ≤ C :=
        le_trans (le_abs_self _) (le_trans (le_of_lt (lt_add_one _)) (le_max_left _ _))
      have h2 : Λ ≤ C :=
        le_trans (le_of_lt (lt_add_one _)) (le_max_right _ _)
      have h3 : Λ * ‖z‖ ≤ C * ‖z‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg z)
      linarith

/-- **Unconditional Complex Zero Existence Theorem for Positive Distinct Exponential Sums**:
    For every `m ≥ 2`, injective `lam : Fin m → ℝ`, and `∀ a, 0 < w a`, the entire exponential
    sum `expSum w lam` MUST have at least one complex zero `z₀ ∈ ℂ`! -/
theorem expSum_exists_complex_zero {m : ℕ} (hm : 2 ≤ m)
    {w lam : Fin m → ℝ} (hlam : Function.Injective lam) (hw : ∀ a, 0 < w a) :
    ∃ z₀ : ℂ, expSum w lam z₀ = 0 := by
  by_contra hno
  push Not at hno
  set f := expSum w lam
  have hf_diff : Differentiable ℂ f := differentiable_expSum w lam
  have hW_pos : 0 < realPartSum w lam 0 := realPartSum_pos (by omega) hw lam 0
  have hf0 : f 0 = (realPartSum w lam 0 : ℂ) := by
    simpa using expSum_ofReal_eq_realPartSum w lam 0
  -- Construct entire logarithm g with exp (g z) = f z and g 0 = log (f 0)
  let hlogd : ℂ → ℂ := fun z => deriv f z / f z
  have hh_diff : Differentiable ℂ hlogd := (hf_diff.deriv).div hf_diff hno
  obtain ⟨g, hg0, hg_deriv⟩ :=
    (hh_diff.isExactOn_univ).with_val_at 0 ((Real.log (realPartSum w lam 0) : ℝ) : ℂ)
  have hg_diff : Differentiable ℂ g := fun z => (hg_deriv z (Set.mem_univ z)).differentiableAt
  have hexp_g : ∀ z : ℂ, Complex.exp (g z) = f z := by
    let q : ℂ → ℂ := fun z => f z * Complex.exp (-g z)
    have hq_deriv : ∀ z : ℂ, HasDerivAt q 0 z := by
      intro z
      have hdf : HasDerivAt f (deriv f z) z := (hf_diff z).hasDerivAt
      have hdg : HasDerivAt (fun w => Complex.exp (-g w))
          (Complex.exp (-g z) * (-(deriv f z / f z))) z :=
        ((hg_deriv z (Set.mem_univ z)).neg).cexp
      convert hdf.mul hdg using 1
      have hne : f z ≠ 0 := hno z
      field_simp [hne]
      ring
    have hq_const : ∀ z : ℂ, q z = q 0 := fun z =>
      is_const_of_deriv_eq_zero (fun w => (hq_deriv w).differentiableAt)
        (fun w => (hq_deriv w).deriv) z 0
    have hq0 : q 0 = 1 := by
      dsimp [q]
      rw [hf0, hg0, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg,
        Real.exp_log hW_pos, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (ne_of_gt hW_pos), Complex.ofReal_one]
    intro z
    have hqz : f z * Complex.exp (-g z) = 1 := (hq_const z).trans hq0
    calc Complex.exp (g z)
      _ = (f z * Complex.exp (-g z)) * Complex.exp (g z) := by rw [hqz, one_mul]
      _ = f z * Complex.exp (-g z + g z) := by rw [mul_assoc, ← Complex.exp_add]
      _ = f z := by simp
  -- Real-part linear growth of g
  obtain ⟨C, hC_pos, hC_bound⟩ := expSum_norm_le_exp_linear (by omega) hw lam
  have hre_g : ∀ z : ℂ, (g z).re ≤ C * (1 + ‖z‖) := by
    intro z
    have hnorm : Real.exp (g z).re ≤ Real.exp (C * (1 + ‖z‖)) := by
      rw [← Complex.norm_exp, hexp_g z]
      exact hC_bound z
    exact Real.exp_le_exp.mp hnorm
  -- Borel-Carathéodory on ball(0, 2L) + Cauchy derivative estimate on sphere(0, L)
  have hvanish : ∀ j : ℕ, 2 ≤ j → iteratedDeriv j g 0 = 0 := by
    intro j hj
    by_contra hj_ne
    have hnorm_pos : 0 < ‖iteratedDeriv j g 0‖ := norm_pos_iff.mpr hj_ne
    -- For every L ≥ 1, on sphere(0, L) inside ball(0, 2L), M(2L) = C * (1 + 2L) > 0
    have hL_bound : ∀ L : ℝ, 1 ≤ L →
        ‖iteratedDeriv j g 0‖ * L ^ 2 ≤
          (Nat.factorial j : ℝ) * (6 * C + 3 * ‖g 0‖) * L := by
      intro L hL1
      have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
      let R : ℝ := 2 * L
      have hR_pos : 0 < R := by dsimp [R]; positivity
      let M : ℝ := C * (1 + R)
      have hM_pos : 0 < M := by dsimp [M]; positivity
      have hsphere : ∀ z ∈ sphere (0 : ℂ) L, ‖g z‖ ≤ (6 * C + 3 * ‖g 0‖) * L := by
        intro z hz
        have hznorm : ‖z‖ = L := by simpa using hz
        have hz_ball : z ∈ ball (0 : ℂ) R := by
          rw [mem_ball_zero_iff, hznorm]
          dsimp [R]; linarith
        have hmaps : Set.MapsTo g (ball (0 : ℂ) R) {w : ℂ | w.re ≤ M} := by
          intro w hw
          have hwnorm : ‖w‖ < R := mem_ball_zero_iff.mp hw
          show (g w).re ≤ M
          calc (g w).re ≤ C * (1 + ‖w‖) := hre_g w
            _ ≤ C * (1 + R) := by gcongr
        have hbc := Complex.borelCaratheodory hM_pos hg_diff.differentiableOn hmaps hR_pos hz_ball
        rw [hznorm] at hbc
        have hsub : R - L = L := by dsimp [R]; ring
        have hadd : R + L = 3 * L := by dsimp [R]; ring
        rw [hsub, hadd] at hbc
        have hsimp : 2 * M * L / L + ‖g 0‖ * (3 * L) / L = 2 * M + 3 * ‖g 0‖ := by
          field_simp [ne_of_gt hL_pos]
        rw [hsimp] at hbc
        have h2M : 2 * M ≤ 6 * C * L := by
          dsimp [M, R]
          nlinarith
        have h3g : 3 * ‖g 0‖ ≤ 3 * ‖g 0‖ * L := by
          nlinarith [norm_nonneg (g 0)]
        linarith
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
        (c := (0 : ℂ)) (R := L) (C := (6 * C + 3 * ‖g 0‖) * L)
        j hL_pos hg_diff.diffContOnCl hsphere
      have hLj_pos : 0 < L ^ j := pow_pos hL_pos j
      have hmul := (le_div_iff₀ hLj_pos).mp hcauchy
      have hpow : L ^ 2 ≤ L ^ j := pow_le_pow_right₀ hL1 hj
      calc ‖iteratedDeriv j g 0‖ * L ^ 2
        _ ≤ ‖iteratedDeriv j g 0‖ * L ^ j :=
          mul_le_mul_of_nonneg_left hpow (le_of_lt hnorm_pos)
        _ ≤ (Nat.factorial j : ℝ) * ((6 * C + 3 * ‖g 0‖) * L) := hmul
        _ = (Nat.factorial j : ℝ) * (6 * C + 3 * ‖g 0‖) * L := by ring
    let K : ℝ := (Nat.factorial j : ℝ) * (6 * C + 3 * ‖g 0‖)
    let L_big : ℝ := max 1 ((K + 1) / ‖iteratedDeriv j g 0‖)
    have hL1 : 1 ≤ L_big := le_max_left _ _
    have hL_pos : 0 < L_big := lt_of_lt_of_le zero_lt_one hL1
    have hineq := hL_bound L_big hL1
    have h1 : (‖iteratedDeriv j g 0‖ * L_big) * L_big ≤ K * L_big := by
      simpa [K, sq, mul_assoc] using hineq
    have h2 : ‖iteratedDeriv j g 0‖ * L_big ≤ K := le_of_mul_le_mul_right h1 hL_pos
    have h3 : K + 1 ≤ ‖iteratedDeriv j g 0‖ * L_big := by
      have := (div_le_iff₀ hnorm_pos).mp (le_max_right 1 ((K + 1) / ‖iteratedDeriv j g 0‖))
      linarith
    linarith
  -- Hence g is affine on ℂ: g z = g 0 + deriv g 0 * z
  have hg_aff : ∀ z : ℂ, g z = g 0 + deriv g 0 * z := by
    intro z
    have hts := Complex.hasSum_taylorSeries_of_entire hg_diff 0 z
    simp only [sub_zero, smul_eq_mul] at hts
    have hsum : HasSum (fun n : ℕ => (Nat.factorial n : ℂ)⁻¹ * (z ^ n * iteratedDeriv n g 0))
        (∑ n ∈ Finset.range 2, (Nat.factorial n : ℂ)⁻¹ * (z ^ n * iteratedDeriv n g 0)) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
      simp only [Finset.mem_range] at hn
      have hn2 : 2 ≤ n := by omega
      rw [hvanish n hn2, mul_zero, mul_zero]
    rw [hts.unique hsum]
    simp [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one, mul_comm]
  -- Restrict to real axis: realPartSum w lam t = exp ((deriv g 0).re * t + (g 0).re)
  apply realPartSum_not_exp_affine hm hlam hw
  refine ⟨(deriv g 0).re, (g 0).re, fun t => ?_⟩
  have hpos_t : 0 < realPartSum w lam t := realPartSum_pos (by omega) hw lam t
  have hnorm_eq : ‖f (t : ℂ)‖ = realPartSum w lam t := by
    dsimp only [f]
    rw [expSum_ofReal_eq_realPartSum, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos_t)]
  rw [← hnorm_eq, ← hexp_g (t : ℂ), Complex.norm_exp, hg_aff (t : ℂ)]
  congr 1
  simp [add_comm]

/-! ## 4. Theorem C: Leibniz Zero-Order Identity and Rational Coprime Dimension Bounds -/

/-- Leibniz `N`-th derivative formula for the product of two complex exponential sums. -/
lemma iteratedDeriv_cExpSum_mul {m₁ m₂ : ℕ}
    (c₁ : Fin m₁ → ℂ) (lam₁ : Fin m₁ → ℝ)
    (c₂ : Fin m₂ → ℂ) (lam₂ : Fin m₂ → ℝ) (N : ℕ) (z₀ : ℂ) :
    iteratedDeriv N (fun z : ℂ => cExpSum c₁ lam₁ z * cExpSum c₂ lam₂ z) z₀ =
      ∑ i ∈ Finset.range (N + 1),
        (Nat.choose N i : ℂ) *
          iteratedDeriv i (cExpSum c₁ lam₁) z₀ *
          iteratedDeriv (N - i) (cExpSum c₂ lam₂) z₀ := by
  let cP : Fin (m₁ * m₂) → ℂ :=
    fun p => c₁ (finProdFinEquiv.symm p).1 * c₂ (finProdFinEquiv.symm p).2
  let lamP : Fin (m₁ * m₂) → ℝ :=
    fun p => lam₁ (finProdFinEquiv.symm p).1 + lam₂ (finProdFinEquiv.symm p).2
  have hprod_eq : (fun z : ℂ => cExpSum c₁ lam₁ z * cExpSum c₂ lam₂ z) = cExpSum cP lamP := by
    ext z
    unfold cExpSum
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, cP, lamP, Fintype.sum_prod_type, Complex.ofReal_add,
      mul_add, Complex.exp_add]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hprod_eq, iteratedDeriv_cExpSum]
  simp_rw [iteratedDeriv_cExpSum]
  unfold cExpSum
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, cP, lamP, Fintype.sum_prod_type, Complex.ofReal_add]
  have hexpand : ∀ (a : Fin m₁) (b : Fin m₂),
      c₁ a * c₂ b * ((lam₁ a : ℂ) + (lam₂ b : ℂ)) ^ N *
          Complex.exp (z₀ * ((lam₁ a : ℂ) + (lam₂ b : ℂ))) =
        ∑ i ∈ Finset.range (N + 1),
          (Nat.choose N i : ℂ) *
            (c₁ a * (lam₁ a : ℂ) ^ i * Complex.exp (z₀ * (lam₁ a : ℂ))) *
            (c₂ b * (lam₂ b : ℂ) ^ (N - i) * Complex.exp (z₀ * (lam₂ b : ℂ))) := by
    intro a b
    rw [add_pow, mul_add z₀, Complex.exp_add, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]

lemma const_mul_cExpSum {m : ℕ} (α : ℂ) (c : Fin m → ℂ) (lam : Fin m → ℝ) (z : ℂ) :
    α * cExpSum c lam z = cExpSum (fun a => α * c a) lam z := by
  unfold cExpSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- If `f'_X f_Y = r f'_Y f_X` (`r ≠ 0`) and `z₀` is a zero of `f_X`, then `z₀` is automatically
    a zero of `f_Y` as well! -/
lemma expSum_common_zero_of_diff_eq {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁)
    {w₁ lam₁ : Fin m₁ → ℝ} (hlam₁ : Function.Injective lam₁) (hw₁ : ∀ a, 0 < w₁ a)
    (w₂ lam₂ : Fin m₂ → ℝ)
    {r : ℝ} (hdiffeq : ∀ z : ℂ,
      deriv (expSum w₁ lam₁) z * expSum w₂ lam₂ z =
        (r : ℂ) * deriv (expSum w₂ lam₂) z * expSum w₁ lam₁ z)
    {z₀ : ℂ} (hz₁ : expSum w₁ lam₁ z₀ = 0) :
    expSum w₂ lam₂ z₀ = 0 := by
  obtain ⟨hk₁_pos, _, hk₁_min, hk₁_ne⟩ := expSum_zeroOrder_bounds hm₁ hlam₁ hw₁ hz₁
  set k₁ := analyticZeroOrder (expSum w₁ lam₁) z₀
  let N : ℕ := k₁ - 1
  have hN1 : N + 1 = k₁ := by omega
  -- Take N-th derivative of both sides at z₀
  have hd1 : deriv (expSum w₁ lam₁) = cExpSum (fun a => (w₁ a : ℂ) * (lam₁ a : ℂ)) lam₁ :=
    deriv_cExpSum _ _
  have hd2 : deriv (expSum w₂ lam₂) = cExpSum (fun b => (w₂ b : ℂ) * (lam₂ b : ℂ)) lam₂ :=
    deriv_cExpSum _ _
  have hL : iteratedDeriv N (fun z => deriv (expSum w₁ lam₁) z * expSum w₂ lam₂ z) z₀ =
      iteratedDeriv k₁ (expSum w₁ lam₁) z₀ * expSum w₂ lam₂ z₀ := by
    have hrwL : (fun z => deriv (expSum w₁ lam₁) z * expSum w₂ lam₂ z) =
        fun z => cExpSum (fun a => (w₁ a : ℂ) * (lam₁ a : ℂ)) lam₁ z *
          cExpSum (fun b => (w₂ b : ℂ)) lam₂ z := by
      ext z; rw [hd1, expSum]
    rw [hrwL, iteratedDeriv_cExpSum_mul, Finset.sum_eq_single N]
    · have hsub : N - N = 0 := Nat.sub_self N
      rw [hsub, Nat.choose_self, Nat.cast_one, one_mul, iteratedDeriv_zero]
      congr 1
      rw [← hd1, ← iteratedDeriv_succ', hN1]
    · intro i hi hne
      have hi_lt : i < N := by
        simp only [Finset.mem_range] at hi
        omega
      have hi1_lt : i + 1 < k₁ := by omega
      have h0 : iteratedDeriv i (cExpSum (fun a => (w₁ a : ℂ) * (lam₁ a : ℂ)) lam₁) z₀ = 0 := by
        rw [← hd1, ← iteratedDeriv_succ']
        exact hk₁_min (i + 1) hi1_lt
      rw [h0, mul_zero, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self N)))
  have hR : iteratedDeriv N
      (fun z => (r : ℂ) * deriv (expSum w₂ lam₂) z * expSum w₁ lam₁ z) z₀ = 0 := by
    have hrw : (fun z => (r : ℂ) * deriv (expSum w₂ lam₂) z * expSum w₁ lam₁ z) =
        fun z => cExpSum (fun b => (r : ℂ) * ((w₂ b : ℂ) * (lam₂ b : ℂ))) lam₂ z *
          cExpSum (fun a => (w₁ a : ℂ)) lam₁ z := by
      ext z
      rw [hd2, expSum, const_mul_cExpSum (r : ℂ)]
    rw [hrw, iteratedDeriv_cExpSum_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hsub_lt : N - i < k₁ := by omega
    have h0 : iteratedDeriv (N - i) (cExpSum (fun a => (w₁ a : ℂ)) lam₁) z₀ = 0 :=
      hk₁_min (N - i) hsub_lt
    rw [h0, mul_zero]
  have heq_fn : (fun z => deriv (expSum w₁ lam₁) z * expSum w₂ lam₂ z) =
      (fun z => (r : ℂ) * deriv (expSum w₂ lam₂) z * expSum w₁ lam₁ z) := funext hdiffeq
  have h0 : iteratedDeriv k₁ (expSum w₁ lam₁) z₀ * expSum w₂ lam₂ z₀ = 0 := by
    rw [← hL, heq_fn, hR]
  exact (mul_eq_zero.mp h0).resolve_left hk₁_ne

/-- Binomial identity `k₂ * C(k₁ + k₂ - 1, k₁ - 1) = k₁ * C(k₁ + k₂ - 1, k₂ - 1)` for `k₁, k₂ ≥ 1`. -/
lemma mul_choose_zeroOrder_symm {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    k₂ * Nat.choose (k₁ + k₂ - 1) (k₁ - 1) =
      k₁ * Nat.choose (k₁ + k₂ - 1) (k₂ - 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk₁
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hk₂
  have h1 : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
  have h2 : a + 1 - 1 = a := by omega
  have h3 : b + 1 - 1 = b := by omega
  rw [h1, h2, h3]
  -- Use (b + 1) * choose (a + b + 1) a vs (a + 1) * choose (a + b + 1) b
  -- Note choose (a + b + 1) a = choose (a + b + 1) (b + 1), and
  -- (b + 1) * choose (a + b + 1) (b + 1) = (a + b + 1) * choose (a + b) b
  have hca : Nat.choose (a + b + 1) a = Nat.choose (a + b + 1) (b + 1) := by
    rw [← Nat.choose_symm_of_eq_add (show a + b + 1 = a + (b + 1) by omega)]
  have hcb : Nat.choose (a + b + 1) b = Nat.choose (a + b + 1) (a + 1) := by
    rw [← Nat.choose_symm_of_eq_add (show a + b + 1 = b + (a + 1) by omega)]
  rw [hca, hcb]
  have lhs_id : Nat.choose (a + b + 1) (b + 1) * (b + 1) =
      (a + b + 1) * Nat.choose (a + b) b :=
    Nat.add_one_mul_choose_eq (a + b) b ▸ by ring
  have rhs_id : Nat.choose (a + b + 1) (a + 1) * (a + 1) =
      (a + b + 1) * Nat.choose (a + b) a :=
    Nat.add_one_mul_choose_eq (a + b) a ▸ by ring
  have hsym : Nat.choose (a + b) b = Nat.choose (a + b) a := by
    rw [← Nat.choose_symm_of_eq_add (show a + b = b + a by omega)]
  nlinarith

/-- **Theorem C.1 (Zero-Order Ratio Theorem `k_X = r * k_Y` at Any Common Zero)**:
    If `f'_X(z) f_Y(z) = r f'_Y(z) f_X(z)` and `z₀` is a common complex zero of `f_X` and `f_Y`,
    then their positive integer zero multiplicities `k_X, k_Y` satisfy `(k_X : ℝ) = r * (k_Y : ℝ)`. -/
theorem expSum_zeroOrder_eq_mul_of_diff_eq {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    {w₁ lam₁ : Fin m₁ → ℝ} (hlam₁ : Function.Injective lam₁) (hw₁ : ∀ a, 0 < w₁ a)
    {w₂ lam₂ : Fin m₂ → ℝ} (hlam₂ : Function.Injective lam₂) (hw₂ : ∀ b, 0 < w₂ b)
    {r : ℝ}
    (hdiffeq : ∀ z : ℂ,
      deriv (expSum w₁ lam₁) z * expSum w₂ lam₂ z =
        (r : ℂ) * deriv (expSum w₂ lam₂) z * expSum w₁ lam₁ z)
    {z₀ : ℂ} (hz₁ : expSum w₁ lam₁ z₀ = 0) (hz₂ : expSum w₂ lam₂ z₀ = 0) :
    (analyticZeroOrder (expSum w₁ lam₁) z₀ : ℝ) =
      r * (analyticZeroOrder (expSum w₂ lam₂) z₀ : ℝ) := by
  obtain ⟨hk₁_pos, _, hk₁_min, hk₁_ne⟩ := expSum_zeroOrder_bounds hm₁ hlam₁ hw₁ hz₁
  obtain ⟨hk₂_pos, _, hk₂_min, hk₂_ne⟩ := expSum_zeroOrder_bounds hm₂ hlam₂ hw₂ hz₂
  set k₁ := analyticZeroOrder (expSum w₁ lam₁) z₀
  set k₂ := analyticZeroOrder (expSum w₂ lam₂) z₀
  let N : ℕ := k₁ + k₂ - 1
  have hd1 : deriv (expSum w₁ lam₁) = cExpSum (fun a => (w₁ a : ℂ) * (lam₁ a : ℂ)) lam₁ :=
    deriv_cExpSum _ _
  have hd2 : deriv (expSum w₂ lam₂) = cExpSum (fun b => (w₂ b : ℂ) * (lam₂ b : ℂ)) lam₂ :=
    deriv_cExpSum _ _
  -- Evaluate N-th derivative of f'_X f_Y at z₀: only i = k₁ - 1 survives
  have hLHS : iteratedDeriv N (fun z => deriv (expSum w₁ lam₁) z * expSum w₂ lam₂ z) z₀ =
      (Nat.choose N (k₁ - 1) : ℂ) *
        iteratedDeriv k₁ (expSum w₁ lam₁) z₀ *
        iteratedDeriv k₂ (expSum w₂ lam₂) z₀ := by
    have hrwL : (fun z => deriv (expSum w₁ lam₁) z * expSum w₂ lam₂ z) =
        fun z => cExpSum (fun a => (w₁ a : ℂ) * (lam₁ a : ℂ)) lam₁ z *
          cExpSum (fun b => (w₂ b : ℂ)) lam₂ z := by
      ext z; rw [hd1, expSum]
    rw [hrwL, iteratedDeriv_cExpSum_mul, Finset.sum_eq_single (k₁ - 1)]
    · have h1 : k₁ - 1 + 1 = k₁ := by omega
      have h2 : N - (k₁ - 1) = k₂ := by omega
      rw [← hd1, ← iteratedDeriv_succ', h1, h2]
      rfl
    · intro i hi hne
      simp only [Finset.mem_range] at hi
      by_cases hlt : i < k₁ - 1
      · have h0 : iteratedDeriv i (cExpSum (fun a => (w₁ a : ℂ) * (lam₁ a : ℂ)) lam₁) z₀ = 0 := by
          rw [← hd1, ← iteratedDeriv_succ']
          exact hk₁_min (i + 1) (by omega)
        rw [h0, mul_zero, zero_mul]
      · have hsub_lt : N - i < k₂ := by omega
        have h0 : iteratedDeriv (N - i) (cExpSum (fun b => (w₂ b : ℂ)) lam₂) z₀ = 0 :=
          hk₂_min (N - i) hsub_lt
        rw [h0, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  -- Evaluate N-th derivative of r f'_Y f_X at z₀: only i = k₂ - 1 survives
  have hRHS : iteratedDeriv N
      (fun z => (r : ℂ) * deriv (expSum w₂ lam₂) z * expSum w₁ lam₁ z) z₀ =
      (r : ℂ) * (Nat.choose N (k₂ - 1) : ℂ) *
        iteratedDeriv k₂ (expSum w₂ lam₂) z₀ *
        iteratedDeriv k₁ (expSum w₁ lam₁) z₀ := by
    have hrw : (fun z => (r : ℂ) * deriv (expSum w₂ lam₂) z * expSum w₁ lam₁ z) =
        fun z => cExpSum (fun b => (r : ℂ) * ((w₂ b : ℂ) * (lam₂ b : ℂ))) lam₂ z *
          cExpSum (fun a => (w₁ a : ℂ)) lam₁ z := by
      ext z
      rw [hd2, expSum, const_mul_cExpSum (r : ℂ)]
    have hscale : ∀ j : ℕ,
        iteratedDeriv j (cExpSum (fun b => (r : ℂ) * ((w₂ b : ℂ) * (lam₂ b : ℂ))) lam₂) z₀ =
          (r : ℂ) * iteratedDeriv (j + 1) (expSum w₂ lam₂) z₀ := by
      intro j
      rw [iteratedDeriv_cExpSum, iteratedDeriv_succ', hd2, iteratedDeriv_cExpSum]
      unfold cExpSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hrw, iteratedDeriv_cExpSum_mul, Finset.sum_eq_single (k₂ - 1)]
    · have h1 : k₂ - 1 + 1 = k₂ := by omega
      have h2 : N - (k₂ - 1) = k₁ := by omega
      rw [hscale (k₂ - 1), h1, h2]
      change (Nat.choose N (k₂ - 1) : ℂ) * ((r : ℂ) * iteratedDeriv k₂ (expSum w₂ lam₂) z₀) *
          iteratedDeriv k₁ (expSum w₁ lam₁) z₀ = _
      ring
    · intro i hi hne
      simp only [Finset.mem_range] at hi
      by_cases hlt : i < k₂ - 1
      · rw [hscale i, hk₂_min (i + 1) (by omega), mul_zero, mul_zero, zero_mul]
      · have hsub_lt : N - i < k₁ := by omega
        have h0 : iteratedDeriv (N - i) (cExpSum (fun a => (w₁ a : ℂ)) lam₁) z₀ = 0 :=
          hk₁_min (N - i) hsub_lt
        rw [h0, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  have heq_fn : (fun z => deriv (expSum w₁ lam₁) z * expSum w₂ lam₂ z) =
      (fun z => (r : ℂ) * deriv (expSum w₂ lam₂) z * expSum w₁ lam₁ z) := funext hdiffeq
  have hcomb : ((Nat.choose N (k₁ - 1) : ℂ) - (r : ℂ) * (Nat.choose N (k₂ - 1) : ℂ)) *
      (iteratedDeriv k₁ (expSum w₁ lam₁) z₀ * iteratedDeriv k₂ (expSum w₂ lam₂) z₀) = 0 := by
    have h := hLHS.symm.trans ((congrArg (fun F => iteratedDeriv N F z₀) heq_fn).trans hRHS)
    linear_combination h
  have hprod_ne : iteratedDeriv k₁ (expSum w₁ lam₁) z₀ *
      iteratedDeriv k₂ (expSum w₂ lam₂) z₀ ≠ 0 := mul_ne_zero hk₁_ne hk₂_ne
  have hchoose_c : (Nat.choose N (k₁ - 1) : ℂ) = (r : ℂ) * (Nat.choose N (k₂ - 1) : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hprod_ne)
  have hchoose_r : (Nat.choose N (k₁ - 1) : ℝ) = r * (Nat.choose N (k₂ - 1) : ℝ) := by
    have hre := congrArg Complex.re hchoose_c
    simpa using hre
  have hbinom : (k₂ : ℝ) * (Nat.choose N (k₁ - 1) : ℝ) =
      (k₁ : ℝ) * (Nat.choose N (k₂ - 1) : ℝ) := by
    exact_mod_cast mul_choose_zeroOrder_symm hk₁_pos hk₂_pos
  have hc2_pos : 0 < (Nat.choose N (k₂ - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k₂ - 1 ≤ N by omega)
  have hmul_c2 : (k₁ : ℝ) * (Nat.choose N (k₂ - 1) : ℝ) =
      (r * (k₂ : ℝ)) * (Nat.choose N (k₂ - 1) : ℝ) := by
    calc (k₁ : ℝ) * (Nat.choose N (k₂ - 1) : ℝ)
      _ = (k₂ : ℝ) * (Nat.choose N (k₁ - 1) : ℝ) := hbinom.symm
      _ = (k₂ : ℝ) * (r * (Nat.choose N (k₂ - 1) : ℝ)) := by rw [hchoose_r]
      _ = (r * (k₂ : ℝ)) * (Nat.choose N (k₂ - 1) : ℝ) := by ring
  exact mul_right_cancel₀ (ne_of_gt hc2_pos) hmul_c2

/-- **Theorem C.2 (Differential Identity `f'_X f_Y = r f'_Y f_X` Forces Rational Coprime Bounds)**:
    Given positive exponential sums `f_X` (`2 ≤ m_X ≤ d_X`) and `f_Y` (`2 ≤ m_Y ≤ d_Y`)
    satisfying `f'_X(z) f_Y(z) = r f'_Y(z) f_X(z)` on `ℂ`, there exist coprime positive integers
    `p, q` with `r = p / q`, `1 ≤ p ≤ m_X - 1 ≤ d_X - 1`, and `1 ≤ q ≤ m_Y - 1 ≤ d_Y - 1`!
    (Proved unconditionally using `expSum_exists_complex_zero`!) -/
theorem expSum_diff_eq_forces_rational_coprime_bounds
    {m_X m_Y d_X d_Y : ℕ}
    (hmX : 2 ≤ m_X) (hdX : m_X ≤ d_X)
    (hmY : 2 ≤ m_Y) (hdY : m_Y ≤ d_Y)
    {w_X lam_X : Fin m_X → ℝ} (hlamX : Function.Injective lam_X) (hwX : ∀ a, 0 < w_X a)
    {w_Y lam_Y : Fin m_Y → ℝ} (hlamY : Function.Injective lam_Y) (hwY : ∀ b, 0 < w_Y b)
    {r : ℝ}
    (hdiffeq : ∀ z : ℂ,
      deriv (expSum w_X lam_X) z * expSum w_Y lam_Y z =
        (r : ℂ) * deriv (expSum w_Y lam_Y) z * expSum w_X lam_X z) :
    ∃ p q : ℕ,
      Nat.Coprime p q ∧
      r = (p : ℝ) / (q : ℝ) ∧
      1 ≤ p ∧ p ≤ m_X - 1 ∧ m_X - 1 ≤ d_X - 1 ∧
      1 ≤ q ∧ q ≤ m_Y - 1 ∧ m_Y - 1 ≤ d_Y - 1 := by
  obtain ⟨z₀, hzX⟩ := expSum_exists_complex_zero hmX hlamX hwX
  have hzY : expSum w_Y lam_Y z₀ = 0 :=
    expSum_common_zero_of_diff_eq hmX hlamX hwX w_Y lam_Y hdiffeq hzX
  obtain ⟨hkX_pos, hkX_ub, _, _⟩ := expSum_zeroOrder_bounds hmX hlamX hwX hzX
  obtain ⟨hkY_pos, hkY_ub, _, _⟩ := expSum_zeroOrder_bounds hmY hlamY hwY hzY
  have hk_ratio := expSum_zeroOrder_eq_mul_of_diff_eq hmX hmY hlamX hwX hlamY hwY hdiffeq hzX hzY
  set kX := analyticZeroOrder (expSum w_X lam_X) z₀
  set kY := analyticZeroOrder (expSum w_Y lam_Y) z₀
  let g : ℕ := Nat.gcd kX kY
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left kY (by omega)
  let p : ℕ := kX / g
  let q : ℕ := kY / g
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg_pos
  have hp_mul : p * g = kX := Nat.div_mul_cancel (Nat.gcd_dvd_left kX kY)
  have hq_mul : q * g = kY := Nat.div_mul_cancel (Nat.gcd_dvd_right kX kY)
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero fun hp0 => by
    have h0 : 0 = kX := by simpa [hp0] using hp_mul
    omega
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 => by
    have h0 : 0 = kY := by simpa [hq0] using hq_mul
    omega
  have hp_le_kX : p ≤ kX := Nat.div_le_self kX g
  have hq_le_kY : q ≤ kY := Nat.div_le_self kY g
  have hr_eq : r = (p : ℝ) / (q : ℝ) := by
    have hkY_rpos : (0 : ℝ) < (kY : ℝ) := by exact_mod_cast (show 0 < kY by omega)
    have hg_rpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have hr1 : r = (kX : ℝ) / (kY : ℝ) := by
      rw [eq_div_iff (ne_of_gt hkY_rpos)]
      linarith
    rw [hr1, ← hp_mul, ← hq_mul, Nat.cast_mul, Nat.cast_mul]
    exact mul_div_mul_right (p : ℝ) (q : ℝ) (ne_of_gt hg_rpos)
  exact ⟨p, q, hcop, hr_eq, hp_pos, le_trans hp_le_kX hkX_ub, by omega,
    hq_pos, le_trans hq_le_kY hkY_ub, by omega⟩

/-- Identity theorem from `ℝ` to `ℂ` for entire functions: if `F : ℂ → ℂ` is entire and vanishes
    at every real number `(t : ℂ)`, then `F` vanishes identically on `ℂ`. -/
lemma entire_eq_zero_of_forall_real {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hreal : ∀ t : ℝ, F (t : ℂ) = 0) :
    ∀ z : ℂ, F z = 0 := by
  have hiter_real : ∀ n : ℕ, ∀ t : ℝ, iteratedDeriv n F (t : ℂ) = 0 := by
    intro n
    induction n with
    | zero =>
      intro t; simpa [iteratedDeriv_zero] using hreal t
    | succ n ih =>
      intro t
      have hdiff_n : Differentiable ℂ (iteratedDeriv n F) :=
        (hF.contDiff (n := ((n + 1 : ℕ) : _))).differentiable_iteratedDeriv n
          (by exact_mod_cast Nat.lt_succ_self n)
      have hd1 : HasDerivAt (fun s : ℝ => iteratedDeriv n F (s : ℂ))
          (deriv (iteratedDeriv n F) (t : ℂ)) t := by
        simpa using ((hdiff_n (t : ℂ)).hasDerivAt.comp_ofReal)
      have hzero_fn : (fun s : ℝ => iteratedDeriv n F (s : ℂ)) = fun _ => 0 := funext ih
      have hd0 : HasDerivAt (fun s : ℝ => iteratedDeriv n F (s : ℂ)) 0 t := by
        rw [hzero_fn]; exact hasDerivAt_const t (0 : ℂ)
      rw [iteratedDeriv_succ]
      exact hd1.unique hd0
  intro z
  have hts := Complex.hasSum_taylorSeries_of_entire hF 0 z
  have h0 : HasSum
      (fun n : ℕ => (Nat.factorial n : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n F 0) 0 := by
    convert hasSum_zero (α := ℂ) (β := ℕ) with n
    have hn0 := hiter_real n 0
    simp only [Complex.ofReal_zero] at hn0
    simp [hn0]
  exact hts.unique h0

/-- Analytic continuation from the real-axis log-ratio `log f_X(t) = r log f_Y(t)` (`t ∈ ℝ`)
    to the global complex differential identity `f'_X(z) f_Y(z) = r f'_Y(z) f_X(z)` (`z ∈ ℂ`). -/
theorem expSum_diff_eq_of_real_log_ratio {m_X m_Y : ℕ}
    (hmX : 1 ≤ m_X) (hmY : 1 ≤ m_Y)
    {w_X lam_X : Fin m_X → ℝ} (hwX : ∀ a, 0 < w_X a)
    {w_Y lam_Y : Fin m_Y → ℝ} (hwY : ∀ b, 0 < w_Y b)
    {r : ℝ}
    (hlog : ∀ t : ℝ, Real.log (realPartSum w_X lam_X t) = r * Real.log (realPartSum w_Y lam_Y t)) :
    ∀ z : ℂ,
      deriv (expSum w_X lam_X) z * expSum w_Y lam_Y z =
        (r : ℂ) * deriv (expSum w_Y lam_Y) z * expSum w_X lam_X z := by
  let F : ℂ → ℂ := fun z =>
    deriv (expSum w_X lam_X) z * expSum w_Y lam_Y z -
      (r : ℂ) * deriv (expSum w_Y lam_Y) z * expSum w_X lam_X z
  have hF_diff : Differentiable ℂ F := by
    have hX := differentiable_expSum w_X lam_X
    have hY := differentiable_expSum w_Y lam_Y
    exact ((hX.deriv).mul hY).sub (((hY.deriv).const_mul (r : ℂ)).mul hX)
  suffices hall : ∀ z : ℂ, F z = 0 from fun z => sub_eq_zero.mp (hall z)
  apply entire_eq_zero_of_forall_real hF_diff
  intro t
  have hlog_fn : logPartFn w_X lam_X = fun s => r * logPartFn w_Y lam_Y s := funext hlog
  have hd_eq : deriv (logPartFn w_X lam_X) t = r * deriv (logPartFn w_Y lam_Y) t := by
    have hdY := hasDerivAt_logPartFn hmY hwY lam_Y t
    rw [hlog_fn, (hdY.const_mul r).deriv, hdY.deriv]
  rw [deriv_logPartFn hmX hwX lam_X, deriv_logPartFn hmY hwY lam_Y] at hd_eq
  have hZX_pos : realPartSum w_X lam_X t ≠ 0 := ne_of_gt (realPartSum_pos hmX hwX lam_X t)
  have hZY_pos : realPartSum w_Y lam_Y t ≠ 0 := ne_of_gt (realPartSum_pos hmY hwY lam_Y t)
  have hμX : gibbsMean w_X lam_X t =
      (∑ a : Fin m_X, w_X a * lam_X a * Real.exp (t * lam_X a)) / realPartSum w_X lam_X t := by
    unfold gibbsMean gibbsProb
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hμY : gibbsMean w_Y lam_Y t =
      (∑ b : Fin m_Y, w_Y b * lam_Y b * Real.exp (t * lam_Y b)) / realPartSum w_Y lam_Y t := by
    unfold gibbsMean gibbsProb
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hμX, hμY] at hd_eq
  set SX := ∑ a : Fin m_X, w_X a * lam_X a * Real.exp (t * lam_X a)
  set SY := ∑ b : Fin m_Y, w_Y b * lam_Y b * Real.exp (t * lam_Y b)
  have hcross_real :
      SX * realPartSum w_Y lam_Y t =
      r * SY * realPartSum w_X lam_X t := by
    have hd_eq' : SX / realPartSum w_X lam_X t = (r * SY) / realPartSum w_Y lam_Y t := by
      simpa [mul_div_assoc] using hd_eq
    have := (div_eq_div_iff hZX_pos hZY_pos).mp hd_eq'
    linarith
  have hdX_t : deriv (expSum w_X lam_X) (t : ℂ) = (SX : ℂ) := by
    rw [show expSum w_X lam_X = cExpSum (fun a => (w_X a : ℂ)) lam_X from rfl, deriv_cExpSum]
    unfold cExpSum
    simp [SX, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_exp]
  have hdY_t : deriv (expSum w_Y lam_Y) (t : ℂ) = (SY : ℂ) := by
    rw [show expSum w_Y lam_Y = cExpSum (fun b => (w_Y b : ℂ)) lam_Y from rfl, deriv_cExpSum]
    unfold cExpSum
    simp [SY, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_exp]
  dsimp [F]
  rw [hdX_t, hdY_t, expSum_ofReal_eq_realPartSum, expSum_ofReal_eq_realPartSum]
  exact_mod_cast sub_eq_zero.mpr hcross_real

/-! ## 5. Theorem D: Three-Way Equivalence Master Theorem for Identification-Complete Families -/

/-- An identification-complete family `ℱ` of legitimate interior experiment monotones for two
    faithful non-trivial `m`-hypothesis experiments `X` (dimension `d_X`) and `Y` (dimension `d_Y`):
    1. Nonempty and takes interior values `(0, 1)` on `X` and `Y`;
    2. **Complete Tensor-Power Identification**: equality of all readings `φ(X^{⊗ q}) = φ(Y^{⊗ p})`
       implies exact bidirectional unassisted CPTP interconvertibility `X^{⊗ q} ↔ Y^{⊗ p}`;
    3. **Analytic Exponential-Sum Projection**: uniform log-ratio proportionality
       `∀ φ ∈ ℱ, log φ(X) = r log φ(Y)` (`r > 0`) induces non-degenerate spectral exponential
       sums (`2 ≤ m_X ≤ d_X`, `2 ≤ m_Y ≤ d_Y`) satisfying `log f_X(t) = r log f_Y(t)` on `ℝ`. -/
structure IdentificationCompleteFamily {m d_X d_Y : ℕ}
    (X : QuantumExperiment m d_X) (Y : QuantumExperiment m d_Y) where
  family : Set (InteriorExperimentMonotone m)
  nonempty : family.Nonempty
  interior_on : ∀ φ : InteriorExperimentMonotone m, φ ∈ family →
    φ.IsInteriorOn X ∧ φ.IsInteriorOn Y
  identifies_blocks : ∀ {p q : ℕ}, 1 ≤ p → 1 ≤ q →
    (∀ φ : InteriorExperimentMonotone m, φ ∈ family →
      φ.val (expTensorPow X q) = φ.val (expTensorPow Y p)) →
    ExactConvertible (expTensorPow X q) (expTensorPow Y p) ∧
    ExactConvertible (expTensorPow Y p) (expTensorPow X q)
  analytic_projection : ∀ {r : ℝ}, 0 < r →
    (∀ φ : InteriorExperimentMonotone m, φ ∈ family →
      Real.log (φ.val X) = r * Real.log (φ.val Y)) →
    ∃ (m_X m_Y : ℕ) (w_X lam_X : Fin m_X → ℝ) (w_Y lam_Y : Fin m_Y → ℝ),
      2 ≤ m_X ∧ m_X ≤ d_X ∧
      2 ≤ m_Y ∧ m_Y ≤ d_Y ∧
      Function.Injective lam_X ∧ (∀ a, 0 < w_X a) ∧
      Function.Injective lam_Y ∧ (∀ b, 0 < w_Y b) ∧
      (∀ t : ℝ, Real.log (realPartSum w_X lam_X t) = r * Real.log (realPartSum w_Y lam_Y t))

/-- **Theorem D (Three-Way Equivalence Master Theorem for Asymptotic Zero-Error Reversibility)**:
    For valid experiments `X` (dimension `d_X`) and `Y` (dimension `d_Y`) equipped with an
    identification-complete monotone test family `ℱ`, the following are mutually equivalent:
    1. Lossless zero-error round-trip asymptotic rate: `asymptoticRate X Y * asymptoticRate Y X = 1`
       (and equivalently same-support catalytic `asymptoticRateCatalytic X Y * asymptoticRateCatalytic Y X = 1`);
    2. Global monotone log-ratio proportionality: `∃ r > 0, ∀ φ ∈ ℱ, log φ(X) = r log φ(Y)`;
    3. Bounded coprime integer-block exact CPTP interconversion:
       `∃ p q, Nat.Coprime p q ∧ 1 ≤ p ≤ d_X - 1 ∧ 1 ≤ q ≤ d_Y - 1 ∧ X^{⊗ q} ↔ Y^{⊗ p}`. -/
theorem asymptotic_reversibility_three_way_equiv {m d_X d_Y : ℕ}
    {X : QuantumExperiment m d_X} {Y : QuantumExperiment m d_Y}
    (hXvalid : IsValidExperiment X) (hYvalid : IsValidExperiment Y)
    (𝒞 : IdentificationCompleteFamily X Y) :
    ((asymptoticRate X Y * asymptoticRate Y X = 1) ↔
      (∃ r : ℝ, 0 < r ∧ ∀ φ ∈ 𝒞.family, Real.log (φ.val X) = r * Real.log (φ.val Y))) ∧
    ((∃ r : ℝ, 0 < r ∧ ∀ φ ∈ 𝒞.family, Real.log (φ.val X) = r * Real.log (φ.val Y)) ↔
      (∃ p q : ℕ,
        Nat.Coprime p q ∧
        1 ≤ p ∧ p ≤ d_X - 1 ∧
        1 ≤ q ∧ q ≤ d_Y - 1 ∧
        ExactConvertible (expTensorPow X q) (expTensorPow Y p) ∧
        ExactConvertible (expTensorPow Y p) (expTensorPow X q))) ∧
    ((asymptoticRateCatalytic X Y * asymptoticRateCatalytic Y X = 1) ↔
      (asymptoticRate X Y * asymptoticRate Y X = 1)) := by
  have h1_to_2 : (asymptoticRate X Y * asymptoticRate Y X = 1) →
      (∃ r : ℝ, 0 < r ∧ ∀ φ ∈ 𝒞.family, Real.log (φ.val X) = r * Real.log (φ.val Y)) := by
    intro hround
    obtain ⟨hr_pos, hall, _⟩ :=
      global_monotone_roundtrip_ratio_lock 𝒞.family hXvalid hYvalid 𝒞.nonempty 𝒞.interior_on hround
    exact ⟨asymptoticRate X Y, hr_pos, hall⟩
  have h1cat_to_2 : (asymptoticRateCatalytic X Y * asymptoticRateCatalytic Y X = 1) →
      (∃ r : ℝ, 0 < r ∧ ∀ φ ∈ 𝒞.family, Real.log (φ.val X) = r * Real.log (φ.val Y)) := by
    intro hround
    obtain ⟨hr_pos, hall, _⟩ :=
      global_monotone_roundtrip_ratio_lock_catalytic
        𝒞.family hXvalid hYvalid 𝒞.nonempty 𝒞.interior_on hround
    exact ⟨asymptoticRateCatalytic X Y, hr_pos, hall⟩
  have h2_to_3 : (∃ r : ℝ, 0 < r ∧ ∀ φ ∈ 𝒞.family, Real.log (φ.val X) = r * Real.log (φ.val Y)) →
      (∃ p q : ℕ,
        Nat.Coprime p q ∧
        1 ≤ p ∧ p ≤ d_X - 1 ∧
        1 ≤ q ∧ q ≤ d_Y - 1 ∧
        ExactConvertible (expTensorPow X q) (expTensorPow Y p) ∧
        ExactConvertible (expTensorPow Y p) (expTensorPow X q)) := by
    rintro ⟨r, hr_pos, hall⟩
    obtain ⟨m_X, m_Y, w_X, lam_X, w_Y, lam_Y,
        hmX, hdX, hmY, hdY, hlamX, hwX, hlamY, hwY, hlog⟩ :=
      𝒞.analytic_projection hr_pos hall
    have hdiffeq := expSum_diff_eq_of_real_log_ratio (by omega) (by omega) hwX hwY hlog
    obtain ⟨p, q, hcop, hr_eq, hp1, hp_m, hm_dX, hq1, hq_m, hm_dY⟩ :=
      expSum_diff_eq_forces_rational_coprime_bounds hmX hdX hmY hdY hlamX hwX hlamY hwY hdiffeq
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hblocks_eq : ∀ φ ∈ 𝒞.family, φ.val (expTensorPow X q) = φ.val (expTensorPow Y p) := by
      intro φ hφ
      rcases 𝒞.interior_on φ hφ with ⟨hXi, hYi⟩
      rw [φ.val_tensorPow hXi.1 q, φ.val_tensorPow hYi.1 p]
      have hlog_φ := hall φ hφ
      rw [hr_eq] at hlog_φ
      have hmul_log : (q : ℝ) * Real.log (φ.val X) = (p : ℝ) * Real.log (φ.val Y) := by
        have := congrArg (fun x => (q : ℝ) * x) hlog_φ
        field_simp [hq_ne] at this
        linarith
      have hlog_pow : Real.log ((φ.val X) ^ q) = Real.log ((φ.val Y) ^ p) := by
        simp only [Real.log_pow, hmul_log]
      exact Real.log_injOn_pos (pow_pos hXi.2.1 q) (pow_pos hYi.2.1 p) hlog_pow
    obtain ⟨hXY, hYX⟩ := 𝒞.identifies_blocks hp1 hq1 hblocks_eq
    exact ⟨p, q, hcop, hp1, le_trans hp_m hm_dX, hq1, le_trans hq_m hm_dY, hXY, hYX⟩
  have h3_to_1_both :
      (∃ p q : ℕ,
        Nat.Coprime p q ∧
        1 ≤ p ∧ p ≤ d_X - 1 ∧
        1 ≤ q ∧ q ≤ d_Y - 1 ∧
        ExactConvertible (expTensorPow X q) (expTensorPow Y p) ∧
        ExactConvertible (expTensorPow Y p) (expTensorPow X q)) →
      (asymptoticRate X Y * asymptoticRate Y X = 1 ∧
       asymptoticRateCatalytic X Y * asymptoticRateCatalytic Y X = 1) := by
    rintro ⟨p, q, _, hp1, _, hq1, _, hXY, hYX⟩
    rcases 𝒞.nonempty with ⟨φ₀, hφ₀⟩
    rcases 𝒞.interior_on φ₀ hφ₀ with ⟨hXi, hYi⟩
    obtain ⟨_, _, _, _, hprod1, hprod2⟩ :=
      block_interconversion_rate_lock_of_monotone φ₀ hXvalid hYvalid hXi hYi hp1 hq1 hXY hYX
    exact ⟨hprod1, hprod2⟩
  refine ⟨⟨h1_to_2, fun h2 => (h3_to_1_both (h2_to_3 h2)).1⟩,
    ⟨h2_to_3, fun h3 => h1_to_2 (h3_to_1_both h3).1⟩,
    ⟨fun hcat => (h3_to_1_both (h2_to_3 (h1cat_to_2 hcat))).1,
     fun hexact => (h3_to_1_both (h2_to_3 (h1_to_2 hexact))).2⟩⟩

end QuantumReversibility

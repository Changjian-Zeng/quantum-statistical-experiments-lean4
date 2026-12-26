import PureBoundaryPower.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Pure-State Boundary Measure Rigidity and Operator Geometric Mean Realization

This file establishes Pillar I of the library:
1. The exponential certainty-equivalent boundary kernel `boundaryKernel t v Q` on unit vectors `v`
   and strictly positive matrices `Q ≻ 0`, its continuity across `t = 0`, monotonicity in `t ∈ ℝ`,
   and pure-state sandwich bounds `(vᴴ Q⁻¹ v)⁻¹ ≤ exp(K_t(v, Q)) ≤ vᴴ Q v` on `[-1, 1]`.
2. Two-class structural rigidity for general Borel probability measures on `[-1, 1]` satisfying the
   quantum decoherence mixture inequality `G(p X ⊔ (1 - p) Y) ≤ p^s G(X) + (1 - p)^s G(Y)`:
   - At most a single point atom `u δ_r` can exist on `(0, 1]`;
   - Whenever a positive atom `u δ_r` (`u > 0, 0 < r ≤ 1`) is present, `μ({0}) = 0`, the negative
     inverse moment `∫_{[-1, 0)} |t|⁻¹ dμ(t)` is finite, and `q u / r ≥ s + q ∫_{[-1, 0)} |t|⁻¹ dμ`.
3. Exact realization of both classes of finite atomic probability measures on arbitrary finite
   dimensions `Matrix (Fin d) (Fin d) ℂ` via true Kubo-Ando weighted operator geometric means and
   sandwiched trace functionals, together with the rank-one pure-state limit identity
   `lim_{ε ↓ 0} ((v vᴴ + ε I) #_θ T) = (vᴴ T⁻¹ v)^(-θ) v vᴴ`.
-/

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal Topology ENNReal
open Matrix MeasureTheory Filter Set

namespace PureBoundaryPower

/-! ## Part 1: Finite Spectral Distributions and Pure-State Boundary Kernel -/

/-- A finitely supported real probability distribution, representing the spectral distribution of
`log Q` with respect to a unit vector `v`, and conversely realizable by a diagonal positive-definite
matrix and real unit vector. -/
structure FinProbDist where
  n : ℕ
  val : Fin n → ℝ
  prob : Fin n → ℝ
  prob_nonneg : ∀ i, 0 ≤ prob i
  sum_prob : ∑ i, prob i = 1

namespace FinProbDist

lemma n_pos (D : FinProbDist) : 0 < D.n := by
  by_contra h
  have hn : D.n = 0 := Nat.eq_zero_of_not_pos h
  rcases D with ⟨n, val, prob, _, hsum⟩
  subst hn
  simp at hsum

/-- Exponential certainty-equivalent kernel `K_t(D)` of a finite probability distribution `D`. -/
def distKernel (t : ℝ) (D : FinProbDist) : ℝ :=
  if t = 0 then ∑ i : Fin D.n, D.prob i * D.val i
  else Real.log (∑ i : Fin D.n, D.prob i * Real.exp (t * D.val i)) / t

@[simp]
lemma distKernel_zero (D : FinProbDist) :
    distKernel 0 D = ∑ i : Fin D.n, D.prob i * D.val i := by
  simp [distKernel]

lemma distKernel_of_ne_zero {t : ℝ} (ht : t ≠ 0) (D : FinProbDist) :
    distKernel t D = Real.log (∑ i : Fin D.n, D.prob i * Real.exp (t * D.val i)) / t := by
  simp [distKernel, ht]

/-- Negated distribution `-D`. -/
def neg (D : FinProbDist) : FinProbDist where
  n := D.n
  val := fun i => -D.val i
  prob := D.prob
  prob_nonneg := D.prob_nonneg
  sum_prob := D.sum_prob

lemma distKernel_neg (t : ℝ) (D : FinProbDist) :
    distKernel (-t) D = -distKernel t D.neg := by
  by_cases ht : t = 0
  · subst ht
    rw [neg_zero, distKernel_zero, distKernel_zero]
    dsimp [neg]
    simp only [mul_neg, Finset.sum_neg_distrib, neg_neg]
    rfl
  · have hnt : -t ≠ 0 := neg_ne_zero.mpr ht
    rw [distKernel_of_ne_zero hnt, distKernel_of_ne_zero ht]
    have hsum : (∑ i : Fin D.n, D.prob i * Real.exp (-t * D.val i)) =
        ∑ i : Fin D.n, D.prob i * Real.exp (t * (-D.val i)) := by
      refine Finset.sum_congr rfl fun i _ => by ring_nf
    change Real.log (∑ i : Fin D.n, D.prob i * Real.exp (-t * D.val i)) / (-t) =
      -(Real.log (∑ i : Fin D.n, D.prob i * Real.exp (t * (-D.val i))) / t)
    rw [hsum, div_neg]

lemma mgf_pos (D : FinProbDist) (t : ℝ) :
    0 < ∑ i : Fin D.n, D.prob i * Real.exp (t * D.val i) := by
  have hex : ∃ i : Fin D.n, 0 < D.prob i := by
    by_contra h
    have hall : ∀ i : Fin D.n, D.prob i ≤ 0 := fun i => le_of_not_gt fun hi => h ⟨i, hi⟩
    have hzero : ∑ i : Fin D.n, D.prob i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (D.prob_nonneg i)
    linarith [D.sum_prob]
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_pos' (fun i _ => mul_nonneg (D.prob_nonneg i) (Real.exp_pos _).le) ?_
  exact ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (Real.exp_pos _)⟩

lemma tendsto_distKernel_zero (D : FinProbDist) :
    Tendsto (fun t => distKernel t D) (𝓝[≠] 0) (𝓝 (distKernel 0 D)) := by
  let f : ℝ → ℝ := fun t => ∑ i : Fin D.n, D.prob i * Real.exp (t * D.val i)
  have hf0 : f 0 = 1 := by
    simp [f, D.sum_prob]
  have hdf : HasDerivAt f (∑ i : Fin D.n, D.prob i * D.val i) 0 := by
    have h_each : ∀ i ∈ (Finset.univ : Finset (Fin D.n)),
        HasDerivAt (fun t : ℝ => D.prob i * Real.exp (t * D.val i)) (D.prob i * D.val i) 0 := by
      intro i _
      have h1 : HasDerivAt (fun t : ℝ => t * D.val i) (1 * D.val i) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (D.val i)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (t * D.val i))
          (Real.exp (0 * D.val i) * (1 * D.val i)) 0 := h1.exp
      have h3 := h2.const_mul (D.prob i)
      simpa using h3
    exact HasDerivAt.fun_sum h_each
  have hdg : HasDerivAt (fun t => Real.log (f t)) (distKernel 0 D) 0 := by
    have h1 := hdf.log (by linarith : f 0 ≠ 0)
    rw [hf0, div_one] at h1
    simpa [distKernel_zero] using h1
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdg
  have hg0 : Real.log (f 0) = 0 := by rw [hf0, Real.log_one]
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Set.mem_compl_singleton_iff] at ht
  rw [zero_add, hg0, sub_zero, smul_eq_mul, distKernel_of_ne_zero ht, div_eq_inv_mul]

lemma continuous_distKernel (D : FinProbDist) : Continuous (fun t => distKernel t D) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases ht₀ : t₀ = 0
  · subst ht₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have h1 := (Metric.tendsto_nhds.mp (tendsto_distKernel_zero D)) ε hε
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with t ht
    by_cases h0 : t = 0
    · subst h0; simpa using hε
    · exact ht h0
  · have h_sum : Continuous (fun t : ℝ => ∑ i : Fin D.n, D.prob i * Real.exp (t * D.val i)) := by
      fun_prop
    have h_cont_f : ContinuousAt (fun t : ℝ =>
        Real.log (∑ i : Fin D.n, D.prob i * Real.exp (t * D.val i)) / t) t₀ :=
      (h_sum.continuousAt.log (mgf_pos D t₀).ne').div continuousAt_id ht₀
    refine h_cont_f.congr ?_
    filter_upwards [compl_singleton_mem_nhds ht₀] with t ht
    exact (distKernel_of_ne_zero ht D).symm

lemma distKernel_zero_le_pos (D : FinProbDist) {t : ℝ} (ht : 0 < t) :
    distKernel 0 D ≤ distKernel t D := by
  have h_jensen := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := D.prob) (p := fun i => t * D.val i)
    (fun i _ => D.prob_nonneg i) (by simpa using D.sum_prob) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h_jensen
  have h_lhs : ∑ i : Fin D.n, D.prob i * (t * D.val i) = t * distKernel 0 D := by
    rw [distKernel_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h_lhs] at h_jensen
  have h_log := Real.log_le_log (Real.exp_pos _) h_jensen
  rw [Real.log_exp] at h_log
  rw [distKernel_of_ne_zero ht.ne', le_div_iff₀ ht, mul_comm]
  exact h_log

lemma distKernel_pos_mono (D : FinProbDist) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂) :
    distKernel t₁ D ≤ distKernel t₂ D := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h12
  let α : ℝ := t₂ / t₁
  have hα : 1 ≤ α := (one_le_div ht₁).mpr h12
  have h_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ α) := convexOn_rpow hα
  have h_jensen := h_conv.map_sum_le (t := Finset.univ)
    (w := D.prob) (p := fun i => Real.exp (t₁ * D.val i))
    (fun i _ => D.prob_nonneg i) (by simpa using D.sum_prob)
    (fun i _ => (Real.exp_pos _).le)
  simp only [smul_eq_mul] at h_jensen
  have h_rhs : (∑ i : Fin D.n, D.prob i * (Real.exp (t₁ * D.val i)) ^ α) =
      ∑ i : Fin D.n, D.prob i * Real.exp (t₂ * D.val i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.exp_mul]
    have hexp : t₁ * D.val i * α = t₂ * D.val i := by
      dsimp [α]
      field_simp [ht₁.ne']
    rw [hexp]
  rw [h_rhs] at h_jensen
  have h_pos1 : 0 < ∑ i : Fin D.n, D.prob i * Real.exp (t₁ * D.val i) := mgf_pos D t₁
  have h_log := Real.log_le_log (Real.rpow_pos_of_pos h_pos1 α) h_jensen
  rw [Real.log_rpow h_pos1] at h_log
  rw [distKernel_of_ne_zero ht₁.ne', distKernel_of_ne_zero ht₂.ne']
  rw [div_le_div_iff₀ ht₁ ht₂]
  have h_log' : (t₂ / t₁) * Real.log (∑ i : Fin D.n, D.prob i * Real.exp (t₁ * D.val i)) ≤
      Real.log (∑ i : Fin D.n, D.prob i * Real.exp (t₂ * D.val i)) := h_log
  have h_mul := mul_le_mul_of_nonneg_right h_log' ht₁.le
  have h_cancel : (t₂ / t₁) * Real.log (∑ i : Fin D.n, D.prob i * Real.exp (t₁ * D.val i)) * t₁ =
      Real.log (∑ i : Fin D.n, D.prob i * Real.exp (t₁ * D.val i)) * t₂ := by
    field_simp [ht₁.ne']
  linarith

lemma monotone_distKernel (D : FinProbDist) : Monotone (fun t => distKernel t D) := by
  intro t₁ t₂ h12
  rcases lt_trichotomy t₁ 0 with ht₁_neg | rfl | ht₁_pos
  · rcases lt_trichotomy t₂ 0 with ht₂_neg | rfl | ht₂_pos
    · have h1 : 0 < -t₂ := neg_pos.mpr ht₂_neg
      have h2 : -t₂ ≤ -t₁ := neg_le_neg h12
      have hm := distKernel_pos_mono D.neg h1 h2
      have e1 := distKernel_neg (-t₁) D
      have e2 := distKernel_neg (-t₂) D
      simp only [neg_neg] at e1 e2
      linarith
    · have h1 : 0 < -t₁ := neg_pos.mpr ht₁_neg
      have hm := distKernel_zero_le_pos D.neg h1
      have e1 := distKernel_neg (-t₁) D
      have e0 := distKernel_neg 0 D
      simp only [neg_neg, neg_zero] at e1 e0
      linarith
    · have h_left : distKernel t₁ D ≤ distKernel 0 D := by
        have h1 : 0 < -t₁ := neg_pos.mpr ht₁_neg
        have hm := distKernel_zero_le_pos D.neg h1
        have e1 := distKernel_neg (-t₁) D
        have e0 := distKernel_neg 0 D
        simp only [neg_neg, neg_zero] at e1 e0
        linarith
      exact le_trans h_left (distKernel_zero_le_pos D ht₂_pos)
  · rcases eq_or_lt_of_le h12 with rfl | ht₂_pos
    · exact le_rfl
    · exact distKernel_zero_le_pos D ht₂_pos
  · exact distKernel_pos_mono D ht₁_pos h12

/-- Canonical unit vector `v_D : Fin D.n → ℂ` realizing `D : FinProbDist`. -/
def unitVec (D : FinProbDist) : Fin D.n → ℂ :=
  fun i => (Real.sqrt (D.prob i) : ℂ)

/-- Canonical positive-definite diagonal matrix `Q_D` realizing `D : FinProbDist`. -/
def diagMat (D : FinProbDist) : Matrix (Fin D.n) (Fin D.n) ℂ :=
  Matrix.diagonal (fun i => (Real.exp (D.val i) : ℂ))

lemma isUnitVec_unitVec (D : FinProbDist) : IsUnitVec D.unitVec := by
  unfold IsUnitVec unitVec
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  have h : (∑ i : Fin D.n, (Real.sqrt (D.prob i) : ℂ) * (Real.sqrt (D.prob i) : ℂ)) =
      ((∑ i : Fin D.n, D.prob i : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_cast
    exact Real.mul_self_sqrt (D.prob_nonneg i)
  rw [h, D.sum_prob, Complex.ofReal_one]

lemma posDef_diagMat (D : FinProbDist) : D.diagMat.PosDef := by
  unfold diagMat
  rw [Matrix.posDef_diagonal_iff]
  intro i
  exact RCLike.pos_iff.mpr ⟨by simp only [RCLike.re_to_complex, Complex.ofReal_re]; exact Real.exp_pos (D.val i),
    by simp only [RCLike.im_to_complex, Complex.ofReal_im]⟩

private lemma matExp_diagonal_ofReal {m : ℕ} (u : Fin m → ℝ) :
    matExp (Matrix.diagonal (fun i => (u i : ℂ))) =
      Matrix.diagonal (fun i => (Real.exp (u i) : ℂ)) := by
  unfold matExp
  rw [Matrix.exp_diagonal]
  congr 1
  ext i
  let ev : (Fin m → ℂ) →ₐ[ℚ] ℂ := Pi.evalAlgHom ℚ (fun _ : Fin m => ℂ) i
  have hev : NormedSpace.exp (fun j : Fin m => (u j : ℂ)) i =
      NormedSpace.exp (u i : ℂ) :=
    NormedSpace.map_exp ev (continuous_apply i) (fun j : Fin m => (u j : ℂ))
  rw [hev, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]

lemma diagMat_eq_matExp (D : FinProbDist) :
    D.diagMat = matExp (Matrix.diagonal (fun i : Fin D.n => (D.val i : ℂ))) :=
  (matExp_diagonal_ofReal D.val).symm

/-- Mixture distribution `p X ⊔ (1 - p) Y` on `Fin (X.n + Y.n)`. -/
def mix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X Y : FinProbDist) : FinProbDist where
  n := X.n + Y.n
  val := Fin.addCases X.val Y.val
  prob := Fin.addCases (fun i => p * X.prob i) (fun j => (1 - p) * Y.prob j)
  prob_nonneg := fun k => by
    refine Fin.addCases (motive := fun k =>
        (0 : ℝ) ≤ Fin.addCases (fun i => p * X.prob i) (fun j => (1 - p) * Y.prob j) k)
      (fun i => by rw [Fin.addCases_left]; exact mul_nonneg hp0 (X.prob_nonneg i))
      (fun j => by rw [Fin.addCases_right]; exact mul_nonneg (sub_nonneg.mpr hp1) (Y.prob_nonneg j)) k
  sum_prob := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, X.sum_prob, Y.sum_prob]
    ring

lemma mix_mgf (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X Y : FinProbDist) (t : ℝ) :
    (∑ k : Fin (X.mix p hp0 hp1 Y).n,
        (X.mix p hp0 hp1 Y).prob k * Real.exp (t * (X.mix p hp0 hp1 Y).val k)) =
      p * (∑ i : Fin X.n, X.prob i * Real.exp (t * X.val i)) +
      (1 - p) * (∑ j : Fin Y.n, Y.prob j * Real.exp (t * Y.val j)) := by
  change (∑ k : Fin (X.n + Y.n), _) = _
  rw [Fin.sum_univ_add]
  simp only [mix, Fin.addCases_left, Fin.addCases_right, Finset.mul_sum, mul_assoc]

lemma mix_mean (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X Y : FinProbDist) :
    distKernel 0 (X.mix p hp0 hp1 Y) = p * distKernel 0 X + (1 - p) * distKernel 0 Y := by
  simp only [distKernel_zero]
  change (∑ k : Fin (X.n + Y.n), _) = _
  rw [Fin.sum_univ_add]
  simp only [mix, Fin.addCases_left, Fin.addCases_right, Finset.mul_sum, mul_assoc]

end FinProbDist

/-! ### Pure-state matrix boundary kernel `K_t(v, Q)` and sandwich bounds -/

/-- The pure-state exponential certainty-equivalent boundary kernel
`K_t(v, Q) = t⁻¹ log(vᴴ Q^t v)` for `t ≠ 0`, and `K_0(v, Q) = vᴴ (log Q) v` for `t = 0`. -/
def boundaryKernel {d : ℕ} (t : ℝ) (v : Fin d → ℂ) (Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  if t = 0 then quadForm v (matLog Q)
  else Real.log (quadForm v (matRpow Q t)) / t

@[simp]
lemma boundaryKernel_zero {d : ℕ} (v : Fin d → ℂ) (Q : Matrix (Fin d) (Fin d) ℂ) :
    boundaryKernel 0 v Q = quadForm v (matLog Q) := by
  simp [boundaryKernel]

lemma boundaryKernel_of_ne_zero {d : ℕ} {t : ℝ} (ht : t ≠ 0)
    (v : Fin d → ℂ) (Q : Matrix (Fin d) (Fin d) ℂ) :
    boundaryKernel t v Q = Real.log (quadForm v (matRpow Q t)) / t := by
  simp [boundaryKernel, ht]

/-- The spectral distribution of `log Q` associated with `(v, Q)` for unit `v` and `Q ≻ 0`. -/
def spectralDist {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q.PosDef) : FinProbDist where
  n := d
  val := fun i => Real.log (hQ.isHermitian.eigenvalues i)
  prob := fun i => specWeight hQ.isHermitian v i
  prob_nonneg := specWeight_nonneg hQ.isHermitian v
  sum_prob := sum_specWeight_eq_one hQ.isHermitian hv

lemma boundaryKernel_eq_distKernel {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q.PosDef) (t : ℝ) :
    boundaryKernel t v Q = (spectralDist hv hQ).distKernel t := by
  by_cases ht : t = 0
  · subst ht
    rw [boundaryKernel_zero, FinProbDist.distKernel_zero, matLog_eq_hermitian_cfc hQ.isHermitian,
      quadForm_hermitian_cfc_eq]
    rfl
  · rw [boundaryKernel_of_ne_zero ht, FinProbDist.distKernel_of_ne_zero ht,
      matRpow_eq_hermitian_cfc hQ.posSemidef, quadForm_hermitian_cfc_eq]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [spectralDist]
    rw [Real.rpow_def_of_pos (hQ.eigenvalues_pos i), mul_comm t]

lemma boundaryKernel_realize_dist (D : FinProbDist) (t : ℝ) :
    boundaryKernel t D.unitVec D.diagMat = D.distKernel t := by
  let H : Matrix (Fin D.n) (Fin D.n) ℂ := Matrix.diagonal (fun i => (D.val i : ℂ))
  have hH : H.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [H]
    · simp [H, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have h_quad_diag : ∀ f : Fin D.n → ℝ,
      quadForm D.unitVec (Matrix.diagonal (fun i => (f i : ℂ))) =
        ∑ i : Fin D.n, D.prob i * f i := by
    intro f
    unfold quadForm FinProbDist.unitVec
    have h1 : (star (fun i => (Real.sqrt (D.prob i) : ℂ))) ⬝ᵥ
        (Matrix.diagonal (fun i => (f i : ℂ)) *ᵥ fun i => (Real.sqrt (D.prob i) : ℂ)) =
        ((∑ i : Fin D.n, D.prob i * f i : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def,
        Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsq : Real.sqrt (D.prob i) * (f i * Real.sqrt (D.prob i)) = D.prob i * f i := by
        calc
          Real.sqrt (D.prob i) * (f i * Real.sqrt (D.prob i))
              = (Real.sqrt (D.prob i) * Real.sqrt (D.prob i)) * f i := by ring
          _ = D.prob i * f i := by rw [Real.mul_self_sqrt (D.prob_nonneg i)]
      exact_mod_cast hsq
    rw [h1, Complex.ofReal_re]
  by_cases ht : t = 0
  · subst ht
    rw [boundaryKernel_zero, FinProbDist.distKernel_zero, D.diagMat_eq_matExp, matLog_matExp hH]
    exact h_quad_diag D.val
  · rw [boundaryKernel_of_ne_zero ht, FinProbDist.distKernel_of_ne_zero ht,
      D.diagMat_eq_matExp, matRpow_matExp hH t]
    have h_smul : (t : ℂ) • H = Matrix.diagonal (fun i => ((t * D.val i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [H]
      · simp [H, Matrix.diagonal_apply_ne _ hij]
    rw [h_smul, FinProbDist.matExp_diagonal_ofReal, h_quad_diag]

/-- Continuity at `t = 0`: `lim_{t → 0, t ≠ 0} K_t(v, Q) = K_0(v, Q)`. -/
theorem tendsto_boundaryKernel_zero {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q.PosDef) :
    Tendsto (fun t => boundaryKernel t v Q) (𝓝[≠] 0) (𝓝 (boundaryKernel 0 v Q)) := by
  simp_rw [boundaryKernel_eq_distKernel hv hQ]
  exact (spectralDist hv hQ).tendsto_distKernel_zero

/-- Global continuity of `t ↦ K_t(v, Q)` on `ℝ`. -/
theorem continuous_boundaryKernel {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q.PosDef) :
    Continuous (fun t => boundaryKernel t v Q) := by
  simp_rw [boundaryKernel_eq_distKernel hv hQ]
  exact (spectralDist hv hQ).continuous_distKernel

/-- Monotonicity of `t ↦ K_t(v, Q)` across the entire real line `ℝ`. -/
theorem monotone_boundaryKernel {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q.PosDef) :
    Monotone (fun t => boundaryKernel t v Q) := by
  intro t₁ t₂ h12
  dsimp only
  rw [boundaryKernel_eq_distKernel hv hQ t₁, boundaryKernel_eq_distKernel hv hQ t₂]
  exact (spectralDist hv hQ).monotone_distKernel h12

/-- Pure-state boundary sandwich bounds:
for every unit vector `v`, `Q ≻ 0`, and `t ∈ [-1, 1]`,
`(vᴴ Q⁻¹ v)⁻¹ ≤ exp(K_t(v, Q)) ≤ vᴴ Q v`. -/
theorem pure_boundary_sandwich_bounds {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (quadForm v Q⁻¹)⁻¹ ≤ Real.exp (boundaryKernel t v Q) ∧
      Real.exp (boundaryKernel t v Q) ≤ quadForm v Q := by
  have h_low := monotone_boundaryKernel hv hQ ht.1
  have h_high := monotone_boundaryKernel hv hQ ht.2
  have hK1 : Real.exp (boundaryKernel 1 v Q) = quadForm v Q := by
    rw [boundaryKernel_of_ne_zero one_ne_zero, div_one, matRpow_one hQ.posSemidef,
      Real.exp_log (quadForm_pos_of_posDef hv hQ)]
  have hKm1 : Real.exp (boundaryKernel (-1) v Q) = (quadForm v Q⁻¹)⁻¹ := by
    rw [boundaryKernel_of_ne_zero (by norm_num : (-1 : ℝ) ≠ 0), matRpow_neg_one hQ,
      div_neg, div_one, Real.exp_neg, Real.exp_log (quadForm_pos_of_posDef hv hQ.inv)]
  exact ⟨hKm1 ▸ Real.exp_le_exp.mpr h_low, hK1 ▸ Real.exp_le_exp.mpr h_high⟩

/-! ## Part 2: Quantum Decoherence Mixture Inequality and Two-Class Borel Measure Rigidity -/

/-- The pure-state boundary reading `G_{μ, q}(X) = exp(q ∫ K_t(X) dμ(t))` generated by a Borel
measure `μ` on `ℝ`. -/
def boundaryMeasureFunctional (μ : Measure ℝ) (q : ℝ) (X : FinProbDist) : ℝ :=
  Real.exp (q * ∫ t, X.distKernel t ∂μ)

/-- The quantum direct-sum decoherence mixture constraint:
`G(p X ⊔ (1 - p) Y) ≤ p^s G(X) + (1 - p)^s G(Y)` for all `p ∈ (0, 1)` and finite spectral
distributions `X, Y`. -/
def SatisfiesDecoherenceBound (μ : Measure ℝ) (s : ℝ) : Prop :=
  ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (X Y : FinProbDist),
    boundaryMeasureFunctional μ (1 - s) (X.mix p hp0.le hp1.le Y) ≤
      p ^ s * boundaryMeasureFunctional μ (1 - s) X +
      (1 - p) ^ s * boundaryMeasureFunctional μ (1 - s) Y

lemma integrable_distKernel_of_supp_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (D : FinProbDist) :
    Integrable (fun t => D.distKernel t) μ := by
  have h_on : IntegrableOn (fun t => D.distKernel t) (Set.Icc (-1 : ℝ) 1) μ :=
    D.continuous_distKernel.continuousOn.integrableOn_compact isCompact_Icc
  have h_res : μ.restrict (Set.Icc (-1 : ℝ) 1) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
  simpa [IntegrableOn, h_res] using h_on

lemma integrable_continuous_of_supp_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  have h_on : IntegrableOn f (Set.Icc (-1 : ℝ) 1) μ :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have h_res : μ.restrict (Set.Icc (-1 : ℝ) 1) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
  simpa [IntegrableOn, h_res] using h_on

lemma integral_mono_on_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, f t ≤ g t) :
    ∫ t, f t ∂μ ≤ ∫ t, g t ∂μ := by
  refine integral_mono_ae hf hg ?_
  have hae : ∀ᵐ t ∂μ, t ∈ Set.Icc (-1 : ℝ) 1 := ae_iff.mpr hsupp
  filter_upwards [hae] with t ht using hfg t ht

/-! ### Exponential-decay two-point distributions and single positive atom rigidity -/

/-- Two-point nonnegative exponential-decay distribution taking `a * n` with probability
`exp(-α * n)` and `0` with probability `1 - exp(-α * n)`. -/
def twoPtPosDist (a α : ℝ) (hα : 0 < α) (n : ℕ) (hn : 1 ≤ n) : FinProbDist where
  n := 2
  val := ![a * (n : ℝ), 0]
  prob := ![Real.exp (-α * (n : ℝ)), 1 - Real.exp (-α * (n : ℝ))]
  prob_nonneg := fun i => by
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact (Real.exp_pos _).le
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      have hneg : -α * (n : ℝ) < 0 := by nlinarith
      have hlt : Real.exp (-α * (n : ℝ)) < 1 := Real.exp_lt_one_iff.mpr hneg
      linarith
  sum_prob := by
    rw [Fin.sum_univ_two]
    simp

lemma twoPtPosDist_mgf (a α : ℝ) (hα : 0 < α) (n : ℕ) (hn : 1 ≤ n) (s : ℝ) :
    (∑ i : Fin (twoPtPosDist a α hα n hn).n,
        (twoPtPosDist a α hα n hn).prob i * Real.exp (s * (twoPtPosDist a α hα n hn).val i)) =
      Real.exp ((s * a - α) * (n : ℝ)) + (1 - Real.exp (-α * (n : ℝ))) := by
  change (∑ i : Fin 2, _) = _
  rw [Fin.sum_univ_two]
  simp only [twoPtPosDist, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, Real.exp_zero, mul_one, ← Real.exp_add]
  congr 2
  ring

/-- Asymptotic rate function `(a - α / t)_+` for `t > 0` and `0` for `t ≤ 0`, expressed globally
without division by zero so it is manifestly continuous on `ℝ`. -/
def expDecayRate (a α : ℝ) (t : ℝ) : ℝ :=
  max 0 (a - α / max t (α / (a + 1)))

lemma expDecayRate_continuous {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    Continuous (expDecayRate a α) := by
  unfold expDecayRate
  have h_floor : 0 < α / (a + 1) := div_pos hα (by linarith)
  have h_denom : Continuous (fun t : ℝ => max t (α / (a + 1))) :=
    continuous_id.max continuous_const
  have h_ne : ∀ t : ℝ, max t (α / (a + 1)) ≠ 0 := fun t =>
    (lt_of_lt_of_le h_floor (le_max_right t _)).ne'
  exact continuous_const.max (continuous_const.sub (continuous_const.div h_denom h_ne))

lemma expDecayRate_nonneg (a α t : ℝ) : 0 ≤ expDecayRate a α t :=
  le_max_left 0 _

lemma expDecayRate_eq_zero_of_le {a α : ℝ} (ha : 0 < a) (hα : 0 < α)
    {t : ℝ} (ht : t ≤ α / a) : expDecayRate a α t = 0 := by
  unfold expDecayRate
  refine max_eq_left ?_
  have h_floor : 0 < α / (a + 1) := div_pos hα (by linarith)
  have h_lt : α / (a + 1) < α / a :=
    div_lt_div_of_pos_left hα ha (by linarith)
  have h_max_pos : 0 < max t (α / (a + 1)) := lt_of_lt_of_le h_floor (le_max_right _ _)
  have h_max_le : max t (α / (a + 1)) ≤ α / a := max_le ht h_lt.le
  have h_div : a ≤ α / max t (α / (a + 1)) := by
    rw [le_div_iff₀ h_max_pos]
    have h1 : a * (α / a) = α := mul_div_cancel₀ α ha.ne'
    nlinarith
  linarith

lemma expDecayRate_eq_of_gt {a α : ℝ} (ha : 0 < a) (hα : 0 < α)
    {t : ℝ} (ht : α / a < t) : expDecayRate a α t = a - α / t := by
  unfold expDecayRate
  have h_lt : α / (a + 1) < α / a :=
    div_lt_div_of_pos_left hα ha (by linarith)
  have h_max : max t (α / (a + 1)) = t := max_eq_left (lt_trans h_lt ht).le
  rw [h_max]
  have ht_pos : 0 < t := lt_trans (div_pos hα ha) ht
  have h_pos : 0 < a - α / t := by
    have h1 : α / t < a := (div_lt_iff₀ ht_pos).mpr
      ((div_lt_iff₀ ha).mp ht |>.trans_eq (mul_comm t a))
    linarith
  exact max_eq_right h_pos.le

lemma distKernel_nonneg_of_val_nonneg (D : FinProbDist) (hval : ∀ i, 0 ≤ D.val i) :
    ∀ t : ℝ, 0 ≤ D.distKernel t := by
  intro t
  by_cases ht : t < 0
  · have h_le_one : ∑ i : Fin D.n, D.prob i * Real.exp (t * D.val i) ≤ 1 := by
      calc
        ∑ i : Fin D.n, D.prob i * Real.exp (t * D.val i)
            ≤ ∑ i : Fin D.n, D.prob i * 1 := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (D.prob_nonneg i)
              exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht.le (hval i))
        _ = 1 := by simp [D.sum_prob]
    have hlog : Real.log (∑ i : Fin D.n, D.prob i * Real.exp (t * D.val i)) ≤ 0 :=
      Real.log_nonpos (D.mgf_pos t).le h_le_one
    rw [D.distKernel_of_ne_zero ht.ne]
    exact div_nonneg_of_nonpos hlog ht.le
  · have ht0 : 0 ≤ t := le_of_not_gt ht
    have h0 : 0 ≤ D.distKernel 0 := by
      rw [FinProbDist.distKernel_zero]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (D.prob_nonneg i) (hval i)
    exact le_trans h0 (D.monotone_distKernel ht0)

lemma twoPtPosDist_uniform_bounds {a α : ℝ} (ha : 0 < a) (hα : 0 < α)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} :
    expDecayRate a α t ≤ (twoPtPosDist a α hα n hn).distKernel t / (n : ℝ) ∧
      (twoPtPosDist a α hα n hn).distKernel t / (n : ℝ) ≤
        expDecayRate a α t + (a / α) * Real.log 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hD_val : ∀ i : Fin (twoPtPosDist a α hα n hn).n, 0 ≤ (twoPtPosDist a α hα n hn).val i := by
    intro i
    fin_cases i
    · exact mul_nonneg ha.le hn_pos.le
    · simp [twoPtPosDist]
  constructor
  · by_cases h_case : t ≤ α / a
    · rw [expDecayRate_eq_zero_of_le ha hα h_case]
      exact div_nonneg (distKernel_nonneg_of_val_nonneg _ hD_val t) hn_pos.le
    · have h_gt : α / a < t := lt_of_not_ge h_case
      rw [expDecayRate_eq_of_gt ha hα h_gt]
      have ht_pos : 0 < t := lt_trans (div_pos hα ha) h_gt
      rw [(twoPtPosDist a α hα n hn).distKernel_of_ne_zero ht_pos.ne', div_div]
      have h_low : Real.exp ((t * a - α) * (n : ℝ)) ≤
          ∑ i, (twoPtPosDist a α hα n hn).prob i *
            Real.exp (t * (twoPtPosDist a α hα n hn).val i) := by
        rw [twoPtPosDist_mgf]
        have h1 : Real.exp (-α * (n : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        linarith
      have h_log := Real.log_le_log (Real.exp_pos _) h_low
      rw [Real.log_exp] at h_log
      rw [le_div_iff₀ (mul_pos ht_pos hn_pos)]
      have heq : (a - α / t) * (t * (n : ℝ)) = (t * a - α) * (n : ℝ) := by
        field_simp [ht_pos.ne']
      linarith
  · by_cases h_case : t ≤ α / a
    · rw [expDecayRate_eq_zero_of_le ha hα h_case, zero_add]
      have h_mono : (twoPtPosDist a α hα n hn).distKernel t ≤
          (twoPtPosDist a α hα n hn).distKernel (α / a) :=
        (twoPtPosDist a α hα n hn).monotone_distKernel h_case
      have h_at : (twoPtPosDist a α hα n hn).distKernel (α / a) ≤ (a / α) * Real.log 2 := by
        have hαa_pos : 0 < α / a := div_pos hα ha
        rw [(twoPtPosDist a α hα n hn).distKernel_of_ne_zero hαa_pos.ne', twoPtPosDist_mgf]
        have hcancel : (α / a * a - α) * (n : ℝ) = 0 := by
          rw [div_mul_cancel₀ α ha.ne', sub_self, zero_mul]
        rw [hcancel, Real.exp_zero]
        have h_le2 : (1 : ℝ) + (1 - Real.exp (-α * (n : ℝ))) ≤ 2 := by
          linarith [Real.exp_pos (-α * (n : ℝ))]
        have h_pos_sum : 0 < (1 : ℝ) + (1 - Real.exp (-α * (n : ℝ))) := by
          have h1 : Real.exp (-α * (n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          linarith
        have h_log := Real.log_le_log h_pos_sum h_le2
        rw [div_eq_inv_mul, inv_div]
        exact mul_le_mul_of_nonneg_left h_log (div_pos ha hα).le
      exact div_le_div_of_nonneg_right (le_trans h_mono h_at) hn_pos.le
    · have h_gt : α / a < t := lt_of_not_ge h_case
      rw [expDecayRate_eq_of_gt ha hα h_gt]
      have ht_pos : 0 < t := lt_trans (div_pos hα ha) h_gt
      rw [(twoPtPosDist a α hα n hn).distKernel_of_ne_zero ht_pos.ne', div_div]
      have h_up : ∑ i, (twoPtPosDist a α hα n hn).prob i *
          Real.exp (t * (twoPtPosDist a α hα n hn).val i) ≤
          2 * Real.exp ((t * a - α) * (n : ℝ)) := by
        rw [twoPtPosDist_mgf]
        have h_ta : 0 < (t * a - α) * (n : ℝ) := by
          have : α < t * a := (div_lt_iff₀ ha).mp h_gt
          nlinarith
        have h1 : 1 ≤ Real.exp ((t * a - α) * (n : ℝ)) :=
          Real.one_le_exp h_ta.le
        have h2 : 1 - Real.exp (-α * (n : ℝ)) ≤ 1 := by
          linarith [Real.exp_pos (-α * (n : ℝ))]
        linarith
      have h_log := Real.log_le_log ((twoPtPosDist a α hα n hn).mgf_pos t) h_up
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h_log
      have h1 : Real.log (∑ i, (twoPtPosDist a α hα n hn).prob i *
          Real.exp (t * (twoPtPosDist a α hα n hn).val i)) / (t * (n : ℝ)) ≤
          (a - α / t) + Real.log 2 / (t * (n : ℝ)) := by
        rw [← sub_nonneg]
        have h_eq : (a - α / t + Real.log 2 / (t * (n : ℝ))) -
            Real.log (∑ i, (twoPtPosDist a α hα n hn).prob i *
              Real.exp (t * (twoPtPosDist a α hα n hn).val i)) / (t * (n : ℝ)) =
            (Real.log 2 + (t * a - α) * (n : ℝ) -
              Real.log (∑ i, (twoPtPosDist a α hα n hn).prob i *
                Real.exp (t * (twoPtPosDist a α hα n hn).val i))) / (t * (n : ℝ)) := by
          field_simp [ht_pos.ne', hn_pos.ne']
          ring
        rw [h_eq]
        exact div_nonneg (by linarith) (mul_pos ht_pos hn_pos).le
      have h2 : Real.log 2 / (t * (n : ℝ)) ≤ (a / α) * Real.log 2 / (n : ℝ) := by
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have h_inv : t⁻¹ ≤ a / α := by
          rw [← inv_div]
          exact inv_anti₀ (div_pos hα ha) h_gt.le
        calc
          Real.log 2 / (t * (n : ℝ)) = (t⁻¹ * Real.log 2) / (n : ℝ) := by ring
          _ ≤ ((a / α) * Real.log 2) / (n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h_inv hlog2) hn_pos.le
      linarith

lemma twoPtPosDist_mix_lower_bound {c r₀ : ℝ} (hc : 0 < c) (hr₀ : c < r₀)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} :
    max (expDecayRate 1 c t) (expDecayRate 2 (c + r₀) t) - (Real.log 2 / c) / (n : ℝ) ≤
      ((twoPtPosDist 1 c hc n hn).mix (1 / 2) (by norm_num) (by norm_num)
        (twoPtPosDist 2 (c + r₀) (by linarith) n hn)).distKernel t / (n : ℝ) := by
  let X := twoPtPosDist 1 c hc n hn
  let Y := twoPtPosDist 2 (c + r₀) (by linarith) n hn
  let Z := X.mix (1 / 2) (by norm_num) (by norm_num) Y
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_err_nonneg : 0 ≤ (Real.log 2 / c) / (n : ℝ) :=
    div_nonneg (div_nonneg hlog2_pos hc.le) hn_pos.le
  have hX_val : ∀ i : Fin X.n, 0 ≤ X.val i := by
    intro i; fin_cases i
    · exact mul_nonneg zero_le_one hn_pos.le
    · simp [X, twoPtPosDist]
  have hY_val : ∀ j : Fin Y.n, 0 ≤ Y.val j := by
    intro j; fin_cases j
    · exact mul_nonneg zero_le_two hn_pos.le
    · simp [Y, twoPtPosDist]
  have hZ_val : ∀ k : Fin Z.n, 0 ≤ Z.val k := by
    intro k
    refine Fin.addCases (motive := fun k => (0 : ℝ) ≤ Fin.addCases X.val Y.val k)
      (fun i => by rw [Fin.addCases_left]; exact hX_val i)
      (fun j => by rw [Fin.addCases_right]; exact hY_val j) k
  have hZ_nonneg : 0 ≤ Z.distKernel t / (n : ℝ) :=
    div_nonneg (distKernel_nonneg_of_val_nonneg Z hZ_val t) hn_pos.le
  rw [sub_le_iff_le_add, max_le_iff]
  constructor
  · by_cases h1 : t ≤ c / 1
    · rw [expDecayRate_eq_zero_of_le zero_lt_one hc h1]
      linarith
    · have h1_gt : c / 1 < t := lt_of_not_ge h1
      rw [expDecayRate_eq_of_gt zero_lt_one hc h1_gt]
      have ht_pos : 0 < t := lt_trans (div_pos hc zero_lt_one) h1_gt
      have h_mgf_Z : Real.exp ((t - c) * (n : ℝ)) / 2 ≤
          ∑ k : Fin Z.n, Z.prob k * Real.exp (t * Z.val k) := by
        rw [FinProbDist.mix_mgf]
        have hX_low : Real.exp ((t - c) * (n : ℝ)) ≤
            ∑ i : Fin X.n, X.prob i * Real.exp (t * X.val i) := by
          dsimp only [X]
          rw [twoPtPosDist_mgf]
          have hle : Real.exp (-c * (n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have hexp_eq : (t * 1 - c) * (n : ℝ) = (t - c) * (n : ℝ) := by ring
          rw [hexp_eq]
          linarith
        have hY_nn : 0 ≤ ∑ j : Fin Y.n, Y.prob j * Real.exp (t * Y.val j) := (Y.mgf_pos t).le
        linarith
      have h_log := Real.log_le_log (div_pos (Real.exp_pos _) two_pos) h_mgf_Z
      rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h_log
      rw [Z.distKernel_of_ne_zero ht_pos.ne', div_div]
      have h_step : 1 - c / t - Real.log 2 / (t * (n : ℝ)) ≤
          Real.log (∑ k : Fin Z.n, Z.prob k * Real.exp (t * Z.val k)) / (t * (n : ℝ)) := by
        rw [le_div_iff₀ (mul_pos ht_pos hn_pos)]
        have h_eq : (1 - c / t - Real.log 2 / (t * (n : ℝ))) * (t * (n : ℝ)) =
            (t - c) * (n : ℝ) - Real.log 2 := by
          field_simp [ht_pos.ne', hn_pos.ne']
        linarith
      have h_inv : Real.log 2 / (t * (n : ℝ)) ≤ (Real.log 2 / c) / (n : ℝ) := by
        have htc : c < t := by simpa using h1_gt
        have h_t_inv : t⁻¹ ≤ c⁻¹ := inv_anti₀ hc htc.le
        calc
          Real.log 2 / (t * (n : ℝ)) = (Real.log 2 * t⁻¹) / (n : ℝ) := by ring
          _ ≤ (Real.log 2 * c⁻¹) / (n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_t_inv hlog2_pos) hn_pos.le
          _ = (Real.log 2 / c) / (n : ℝ) := by ring
      linarith
  · by_cases h2 : t ≤ (c + r₀) / 2
    · rw [expDecayRate_eq_zero_of_le two_pos (by linarith) h2]
      linarith
    · have h2_gt : (c + r₀) / 2 < t := lt_of_not_ge h2
      rw [expDecayRate_eq_of_gt two_pos (by linarith) h2_gt]
      have htc : c < t := lt_trans (by linarith : c < (c + r₀) / 2) h2_gt
      have ht_pos : 0 < t := lt_trans hc htc
      have h_mgf_Z : Real.exp ((2 * t - (c + r₀)) * (n : ℝ)) / 2 ≤
          ∑ k : Fin Z.n, Z.prob k * Real.exp (t * Z.val k) := by
        rw [FinProbDist.mix_mgf]
        have hY_low : Real.exp ((2 * t - (c + r₀)) * (n : ℝ)) ≤
            ∑ j : Fin Y.n, Y.prob j * Real.exp (t * Y.val j) := by
          dsimp only [Y]
          rw [twoPtPosDist_mgf]
          have hle : Real.exp (-(c + r₀) * (n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have hexp_eq : (t * 2 - (c + r₀)) * (n : ℝ) = (2 * t - (c + r₀)) * (n : ℝ) := by ring
          rw [hexp_eq]
          linarith
        have hX_nn : 0 ≤ ∑ i : Fin X.n, X.prob i * Real.exp (t * X.val i) := (X.mgf_pos t).le
        linarith
      have h_log := Real.log_le_log (div_pos (Real.exp_pos _) two_pos) h_mgf_Z
      rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h_log
      rw [Z.distKernel_of_ne_zero ht_pos.ne', div_div]
      have h_step : 2 - (c + r₀) / t - Real.log 2 / (t * (n : ℝ)) ≤
          Real.log (∑ k : Fin Z.n, Z.prob k * Real.exp (t * Z.val k)) / (t * (n : ℝ)) := by
        rw [le_div_iff₀ (mul_pos ht_pos hn_pos)]
        have h_eq : (2 - (c + r₀) / t - Real.log 2 / (t * (n : ℝ))) * (t * (n : ℝ)) =
            (2 * t - (c + r₀)) * (n : ℝ) - Real.log 2 := by
          field_simp [ht_pos.ne', hn_pos.ne']
        linarith
      have h_inv : Real.log 2 / (t * (n : ℝ)) ≤ (Real.log 2 / c) / (n : ℝ) := by
        have h_t_inv : t⁻¹ ≤ c⁻¹ := inv_anti₀ hc htc.le
        calc
          Real.log 2 / (t * (n : ℝ)) = (Real.log 2 * t⁻¹) / (n : ℝ) := by ring
          _ ≤ (Real.log 2 * c⁻¹) / (n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_t_inv hlog2_pos) hn_pos.le
          _ = (Real.log 2 / c) / (n : ℝ) := by ring
      linarith

/-- **Separated Positive Intervals Violation Theorem**:
If a Borel probability measure `μ` supported on `[-1, 1]` assigns strictly positive mass to two
separated positive intervals `[r₁, r₂]` and `[r₃, 1]` (`0 < r₁ ≤ r₂ < r₃ ≤ 1`), then the
exponential-decay random variable families `X_n` (taking `n` with probability `e^(-c n)`) and
`Y_n` (taking `2 n` with probability `e^(-(c + r₀) n)`), where `c = r₁ / 2` and
`r₀ = (r₂ + r₃) / 2`, strictly violate the equal-weight decoherence mixture inequality for all
sufficiently large `n`. -/
theorem separated_positive_intervals_violation {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {r₁ r₂ r₃ : ℝ} (hr₁ : 0 < r₁) (hr12 : r₁ ≤ r₂) (hr23 : r₂ < r₃) (_hr₃ : r₃ ≤ 1)
    (hm1 : 0 < μ (Set.Icc r₁ r₂)) (hm2 : 0 < μ (Set.Icc r₃ 1)) :
    let c := r₁ / 2
    let r₀ := (r₂ + r₃) / 2
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ) (hn1 : 1 ≤ n), N₀ ≤ n →
      let Xn := twoPtPosDist 1 c (half_pos hr₁) n hn1
      let Yn := twoPtPosDist 2 (c + r₀) (add_pos (half_pos hr₁)
        (half_pos (add_pos (lt_of_lt_of_le hr₁ hr12)
          (lt_trans (lt_of_lt_of_le hr₁ hr12) hr23)))) n hn1
      (2 : ℝ) ^ (-s) *
          (boundaryMeasureFunctional μ (1 - s) Xn + boundaryMeasureFunctional μ (1 - s) Yn) <
        boundaryMeasureFunctional μ (1 - s) (Xn.mix (1 / 2) (by norm_num) (by norm_num) Yn) := by
  intro c r₀
  have hc : 0 < c := half_pos hr₁
  have hcr₀ : c < r₀ := by dsimp [c, r₀]; linarith
  have hcr₀_pos : 0 < c + r₀ := add_pos (half_pos hr₁)
    (half_pos (add_pos (lt_of_lt_of_le hr₁ hr12)
      (lt_trans (lt_of_lt_of_le hr₁ hr12) hr23)))
  have hq : 0 < 1 - s := sub_pos.mpr hs1
  let f1 := expDecayRate 1 c
  let f2 := expDecayRate 2 (c + r₀)
  let fmax := fun t => max (f1 t) (f2 t)
  have hf1_cont : Continuous f1 := expDecayRate_continuous zero_lt_one hc
  have hf2_cont : Continuous f2 := expDecayRate_continuous two_pos hcr₀_pos
  have hfmax_cont : Continuous fmax := hf1_cont.max hf2_cont
  have hf1_int : Integrable f1 μ := integrable_continuous_of_supp_Icc hsupp hf1_cont
  have hf2_int : Integrable f2 μ := integrable_continuous_of_supp_Icc hsupp hf2_cont
  have hfmax_int : Integrable fmax μ := integrable_continuous_of_supp_Icc hsupp hfmax_cont
  let δ₁ : ℝ := min (1 - c / r₁) (r₀ / r₂ - 1)
  have hδ₁_pos : 0 < δ₁ := by
    refine lt_min ?_ ?_
    · have : c / r₁ = 1 / 2 := by dsimp [c]; field_simp [hr₁.ne']
      linarith
    · have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁ hr12
      have : 1 < r₀ / r₂ := (one_lt_div hr₂_pos).mpr (by dsimp [r₀]; linarith)
      linarith
  have h_gap1_pt : ∀ t ∈ Set.Icc r₁ r₂, δ₁ ≤ fmax t - f2 t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hr₁ ht.1
    have hct : c / 1 < t := by dsimp [c]; linarith [ht.1]
    have hf1_t : f1 t = 1 - c / t := expDecayRate_eq_of_gt zero_lt_one hc hct
    by_cases h2t : t ≤ (c + r₀) / 2
    · have hf2_t : f2 t = 0 := expDecayRate_eq_zero_of_le two_pos hcr₀_pos h2t
      have h_c_inv : c / t ≤ c / r₁ := div_le_div_of_nonneg_left hc.le hr₁ ht.1
      have h_f1_ge : 1 - c / r₁ ≤ f1 t := by linarith
      have h_fmax_eq : fmax t = f1 t :=
        max_eq_left (by rw [hf2_t]; linarith [hδ₁_pos, min_le_left (1 - c / r₁) (r₀ / r₂ - 1)])
      rw [h_fmax_eq, hf2_t, sub_zero]
      exact le_trans (min_le_left _ _) h_f1_ge
    · have h2t_gt : (c + r₀) / 2 < t := lt_of_not_ge h2t
      have hf2_t : f2 t = 2 - (c + r₀) / t := expDecayRate_eq_of_gt two_pos hcr₀_pos h2t_gt
      have h_diff : f1 t - f2 t = r₀ / t - 1 := by
        rw [hf1_t, hf2_t]
        field_simp [ht_pos.ne']
        ring
      have h_r0_div : r₀ / r₂ ≤ r₀ / t :=
        div_le_div_of_nonneg_left (by linarith : 0 ≤ r₀) ht_pos ht.2
      have h_ge : δ₁ ≤ f1 t - f2 t := le_trans (min_le_right _ _) (by linarith)
      have h_fmax : f1 t ≤ fmax t := le_max_left _ _
      linarith
  let δ₂ : ℝ := 1 - r₀ / r₃
  have hδ₂_pos : 0 < δ₂ := by
    have hr₃_pos : 0 < r₃ := lt_trans (lt_of_lt_of_le hr₁ hr12) hr23
    have : r₀ / r₃ < 1 := (div_lt_one hr₃_pos).mpr (by dsimp [r₀]; linarith)
    linarith
  have h_gap2_pt : ∀ t ∈ Set.Icc r₃ 1, δ₂ ≤ fmax t - f1 t := by
    intro t ht
    have hr₃_pos : 0 < r₃ := lt_trans (lt_of_lt_of_le hr₁ hr12) hr23
    have ht_pos : 0 < t := lt_of_lt_of_le hr₃_pos ht.1
    have hct : c / 1 < t := by dsimp [c]; linarith [ht.1]
    have h2t : (c + r₀) / 2 < t := by dsimp [c, r₀]; linarith [ht.1]
    have hf1_t : f1 t = 1 - c / t := expDecayRate_eq_of_gt zero_lt_one hc hct
    have hf2_t : f2 t = 2 - (c + r₀) / t := expDecayRate_eq_of_gt two_pos hcr₀_pos h2t
    have h_diff : f2 t - f1 t = 1 - r₀ / t := by
      rw [hf1_t, hf2_t]
      field_simp [ht_pos.ne']
      ring
    have h_r0_div : r₀ / t ≤ r₀ / r₃ :=
      div_le_div_of_nonneg_left (by linarith : 0 ≤ r₀) hr₃_pos ht.1
    have h_fmax : f2 t ≤ fmax t := le_max_right _ _
    linarith
  have hm1_real : 0 < (μ (Set.Icc r₁ r₂)).toReal :=
    ENNReal.toReal_pos hm1.ne' (measure_ne_top μ _)
  have hm2_real : 0 < (μ (Set.Icc r₃ 1)).toReal :=
    ENNReal.toReal_pos hm2.ne' (measure_ne_top μ _)
  have h_int_gap1 : δ₁ * (μ (Set.Icc r₁ r₂)).toReal ≤ ∫ t, fmax t ∂μ - ∫ t, f2 t ∂μ := by
    rw [← integral_sub hfmax_int hf2_int]
    have h_ind_le : Set.indicator (Set.Icc r₁ r₂) (fun _ => δ₁) ≤ fun t => fmax t - f2 t := by
      intro t
      by_cases ht : t ∈ Set.Icc r₁ r₂
      · rw [Set.indicator_of_mem ht]; exact h_gap1_pt t ht
      · rw [Set.indicator_of_notMem ht]; exact sub_nonneg.mpr (le_max_right _ _)
    have h_ind_int : Integrable (Set.indicator (Set.Icc r₁ r₂) (fun _ => δ₁)) μ :=
      (integrable_const δ₁).indicator measurableSet_Icc
    have h_le := integral_mono h_ind_int (hfmax_int.sub hf2_int) h_ind_le
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real, smul_eq_mul,
      mul_comm] at h_le
    exact h_le
  have h_int_gap2 : δ₂ * (μ (Set.Icc r₃ 1)).toReal ≤ ∫ t, fmax t ∂μ - ∫ t, f1 t ∂μ := by
    rw [← integral_sub hfmax_int hf1_int]
    have h_ind_le : Set.indicator (Set.Icc r₃ 1) (fun _ => δ₂) ≤ fun t => fmax t - f1 t := by
      intro t
      by_cases ht : t ∈ Set.Icc r₃ 1
      · rw [Set.indicator_of_mem ht]; exact h_gap2_pt t ht
      · rw [Set.indicator_of_notMem ht]; exact sub_nonneg.mpr (le_max_left _ _)
    have h_ind_int : Integrable (Set.indicator (Set.Icc r₃ 1) (fun _ => δ₂)) μ :=
      (integrable_const δ₂).indicator measurableSet_Icc
    have h_le := integral_mono h_ind_int (hfmax_int.sub hf1_int) h_ind_le
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real, smul_eq_mul,
      mul_comm] at h_le
    exact h_le
  let Δ : ℝ := min (δ₁ * (μ (Set.Icc r₁ r₂)).toReal) (δ₂ * (μ (Set.Icc r₃ 1)).toReal)
  have hΔ_pos : 0 < Δ := lt_min (mul_pos hδ₁_pos hm1_real) (mul_pos hδ₂_pos hm2_real)
  let C_err : ℝ := (1 - s) * (3 * Real.log 2 / c) + (1 + s) * Real.log 2 + 1
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C_err / ((1 - s) * Δ))
  let N₀ := max 1 N₁
  refine ⟨N₀, le_max_left 1 N₁, fun n hn1 hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hn_gt : C_err / ((1 - s) * Δ) < (n : ℝ) :=
    lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_right 1 N₁) hn))
  have h_large : C_err < (1 - s) * Δ * (n : ℝ) :=
    (div_lt_iff₀ (mul_pos hq hΔ_pos)).mp hn_gt |>.trans_eq (by ring)
  let Xn := twoPtPosDist 1 c hc n hn1
  let Yn := twoPtPosDist 2 (c + r₀) hcr₀_pos n hn1
  let Zn := Xn.mix (1 / 2) (by norm_num) (by norm_num) Yn
  have hX_int : Integrable (fun t => Xn.distKernel t) μ :=
    integrable_distKernel_of_supp_Icc hsupp Xn
  have hY_int : Integrable (fun t => Yn.distKernel t) μ :=
    integrable_distKernel_of_supp_Icc hsupp Yn
  have hZ_int : Integrable (fun t => Zn.distKernel t) μ :=
    integrable_distKernel_of_supp_Icc hsupp Zn
  have hX_up : ∫ t, Xn.distKernel t ∂μ ≤ (n : ℝ) * ∫ t, f1 t ∂μ + Real.log 2 / c := by
    have h_pt : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        Xn.distKernel t ≤ (n : ℝ) * f1 t + Real.log 2 / c := by
      intro t _
      have hb := (twoPtPosDist_uniform_bounds zero_lt_one hc hn1 (t := t)).2
      have hmul := mul_le_mul_of_nonneg_right hb hn_pos.le
      rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
      have hrhs : (f1 t + (1 / c) * Real.log 2 / (n : ℝ)) * (n : ℝ) =
          (n : ℝ) * f1 t + Real.log 2 / c := by
        field_simp [hn_pos.ne', hc.ne']
      linarith
    have h_int := integral_mono_on_Icc hsupp hX_int
      ((hf1_int.const_mul (n : ℝ)).add (integrable_const (Real.log 2 / c))) h_pt
    dsimp only [Pi.add_apply] at h_int
    rw [integral_add (hf1_int.const_mul (n : ℝ)) (integrable_const (Real.log 2 / c)),
      integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      one_smul] at h_int
    exact h_int
  have hY_up : ∫ t, Yn.distKernel t ∂μ ≤ (n : ℝ) * ∫ t, f2 t ∂μ + 2 * Real.log 2 / c := by
    have h_pt : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        Yn.distKernel t ≤ (n : ℝ) * f2 t + 2 * Real.log 2 / c := by
      intro t _
      have hb := (twoPtPosDist_uniform_bounds two_pos hcr₀_pos hn1 (t := t)).2
      have hmul := mul_le_mul_of_nonneg_right hb hn_pos.le
      rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
      have h_cr : 2 / (c + r₀) ≤ 2 / c :=
        div_le_div_of_nonneg_left two_pos.le hc (by linarith)
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hrhs : (f2 t + (2 / (c + r₀)) * Real.log 2 / (n : ℝ)) * (n : ℝ) ≤
          (n : ℝ) * f2 t + 2 * Real.log 2 / c := by
        have h1 : ((2 / (c + r₀)) * Real.log 2 / (n : ℝ)) * (n : ℝ) =
            (2 / (c + r₀)) * Real.log 2 := div_mul_cancel₀ _ hn_pos.ne'
        have h2 : (2 / (c + r₀)) * Real.log 2 ≤ 2 * Real.log 2 / c := by
          calc
            (2 / (c + r₀)) * Real.log 2 ≤ (2 / c) * Real.log 2 :=
              mul_le_mul_of_nonneg_right h_cr hlog2
            _ = 2 * Real.log 2 / c := by ring
        linarith [ (by ring : (f2 t + (2 / (c + r₀)) * Real.log 2 / (n : ℝ)) * (n : ℝ) =
          (n : ℝ) * f2 t + ((2 / (c + r₀)) * Real.log 2 / (n : ℝ)) * (n : ℝ)) ]
      exact le_trans hmul hrhs
    have h_int := integral_mono_on_Icc hsupp hY_int
      ((hf2_int.const_mul (n : ℝ)).add (integrable_const (2 * Real.log 2 / c))) h_pt
    dsimp only [Pi.add_apply] at h_int
    rw [integral_add (hf2_int.const_mul (n : ℝ)) (integrable_const (2 * Real.log 2 / c)),
      integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      one_smul] at h_int
    exact h_int
  have hZ_low : (n : ℝ) * ∫ t, fmax t ∂μ - Real.log 2 / c ≤ ∫ t, Zn.distKernel t ∂μ := by
    have h_pt : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        (n : ℝ) * fmax t - Real.log 2 / c ≤ Zn.distKernel t := by
      intro t _
      have hb := twoPtPosDist_mix_lower_bound hc hcr₀ hn1 (t := t)
      have hmul := mul_le_mul_of_nonneg_right hb hn_pos.le
      rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
      have hlhs : (fmax t - (Real.log 2 / c) / (n : ℝ)) * (n : ℝ) =
          (n : ℝ) * fmax t - Real.log 2 / c := by
        field_simp [hn_pos.ne', hc.ne']
      linarith
    have h_int := integral_mono_on_Icc hsupp
      ((hfmax_int.const_mul (n : ℝ)).sub (integrable_const (Real.log 2 / c))) hZ_int h_pt
    dsimp only [Pi.sub_apply] at h_int
    rw [integral_sub (hfmax_int.const_mul (n : ℝ)) (integrable_const (Real.log 2 / c)),
      integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      one_smul] at h_int
    exact h_int
  let M_int : ℝ := max (∫ t, f1 t ∂μ) (∫ t, f2 t ∂μ)
  have h_fmax_ge : M_int + Δ ≤ ∫ t, fmax t ∂μ := by
    have h1 : ∫ t, f2 t ∂μ + Δ ≤ ∫ t, fmax t ∂μ := by
      linarith [min_le_left (δ₁ * (μ (Set.Icc r₁ r₂)).toReal) (δ₂ * (μ (Set.Icc r₃ 1)).toReal)]
    have h2 : ∫ t, f1 t ∂μ + Δ ≤ ∫ t, fmax t ∂μ := by
      linarith [min_le_right (δ₁ * (μ (Set.Icc r₁ r₂)).toReal) (δ₂ * (μ (Set.Icc r₃ 1)).toReal)]
    rcases max_choice (∫ t, f1 t ∂μ) (∫ t, f2 t ∂μ) with hM1 | hM2
    · dsimp [M_int]; rw [hM1]; linarith
    · dsimp [M_int]; rw [hM2]; linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hGX : boundaryMeasureFunctional μ (1 - s) Xn ≤
      Real.exp ((1 - s) * ((n : ℝ) * M_int + 2 * Real.log 2 / c)) := by
    unfold boundaryMeasureFunctional
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hq.le)
    have hleM : ∫ t, f1 t ∂μ ≤ M_int := le_max_left _ _
    have h1 : (n : ℝ) * ∫ t, f1 t ∂μ ≤ (n : ℝ) * M_int :=
      mul_le_mul_of_nonneg_left hleM hn_pos.le
    have h2 : Real.log 2 / c ≤ 2 * Real.log 2 / c :=
      div_le_div_of_nonneg_right (by linarith) hc.le
    linarith
  have hGY : boundaryMeasureFunctional μ (1 - s) Yn ≤
      Real.exp ((1 - s) * ((n : ℝ) * M_int + 2 * Real.log 2 / c)) := by
    unfold boundaryMeasureFunctional
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hq.le)
    have hleM : ∫ t, f2 t ∂μ ≤ M_int := le_max_right _ _
    have h1 : (n : ℝ) * ∫ t, f2 t ∂μ ≤ (n : ℝ) * M_int :=
      mul_le_mul_of_nonneg_left hleM hn_pos.le
    linarith
  have h_rhs_le : (2 : ℝ) ^ (-s) *
      (boundaryMeasureFunctional μ (1 - s) Xn + boundaryMeasureFunctional μ (1 - s) Yn) ≤
      Real.exp ((1 - s) * ((n : ℝ) * M_int + 2 * Real.log 2 / c) + (1 - s) * Real.log 2) := by
    have h2pow : (2 : ℝ) ^ (-s) = Real.exp (-s * Real.log 2) := by
      rw [Real.rpow_def_of_pos two_pos, mul_comm]
    calc
      (2 : ℝ) ^ (-s) *
          (boundaryMeasureFunctional μ (1 - s) Xn + boundaryMeasureFunctional μ (1 - s) Yn)
          ≤ Real.exp (-s * Real.log 2) *
              (2 * Real.exp ((1 - s) * ((n : ℝ) * M_int + 2 * Real.log 2 / c))) := by
            rw [h2pow]
            exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = (Real.exp (-s * Real.log 2) * Real.exp (Real.log 2)) *
            Real.exp ((1 - s) * ((n : ℝ) * M_int + 2 * Real.log 2 / c)) := by
            rw [Real.exp_log two_pos]
            ring
      _ = Real.exp ((1 - s) * ((n : ℝ) * M_int + 2 * Real.log 2 / c) + (1 - s) * Real.log 2) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
  have h_lhs_ge :
      Real.exp ((1 - s) * ((n : ℝ) * M_int + (n : ℝ) * Δ - Real.log 2 / c)) ≤
        boundaryMeasureFunctional μ (1 - s) Zn := by
    unfold boundaryMeasureFunctional
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hq.le)
    have h1 : (n : ℝ) * (M_int + Δ) ≤ (n : ℝ) * ∫ t, fmax t ∂μ :=
      mul_le_mul_of_nonneg_left h_fmax_ge hn_pos.le
    linarith
  refine lt_of_le_of_lt h_rhs_le (lt_of_lt_of_le ?_ h_lhs_ge)
  refine Real.exp_lt_exp.mpr ?_
  dsimp [C_err] at h_large
  have hs_log : (1 - s) * Real.log 2 ≤ (1 + s) * Real.log 2 := by nlinarith
  have h_diff_exp :
      (1 - s) * ((n : ℝ) * M_int + (n : ℝ) * Δ - Real.log 2 / c) -
        ((1 - s) * ((n : ℝ) * M_int + 2 * Real.log 2 / c) + (1 - s) * Real.log 2) =
      (1 - s) * Δ * (n : ℝ) - ((1 - s) * (3 * Real.log 2 / c) + (1 - s) * Real.log 2) := by
    ring
  linarith

/-- **Positive-Side Single-Atom Rigidity Theorem**:
For any Borel probability measure `μ` on `[-1, 1]` satisfying the quantum decoherence mixture
inequality (`0 < s < 1`), `μ` has at most a single point atom on `(0, 1]`: either
`μ((0, 1]) = 0`, or there exists a unique `r ∈ (0, 1]` such that `μ({r}) > 0`,
`μ((0, 1] \ {r}) = 0`, and `μ.restrict (0, 1] = μ({r}) • δ_r`. -/
theorem positive_side_single_atom_rigidity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hdec : SatisfiesDecoherenceBound μ s) :
    μ (Set.Ioc (0 : ℝ) 1) = 0 ∨
      ∃! r : ℝ, r ∈ Set.Ioc (0 : ℝ) 1 ∧
        0 < μ {r} ∧
        μ (Set.Ioc (0 : ℝ) 1 \ {r}) = 0 ∧
        μ.restrict (Set.Ioc (0 : ℝ) 1) = (μ {r}) • Measure.dirac r := by
  have h_no_sep : ∀ {r₁ r₂ r₃ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → r₂ < r₃ → r₃ ≤ 1 →
      0 < μ (Set.Icc r₁ r₂) → 0 < μ (Set.Icc r₃ 1) → False := by
    intro r₁ r₂ r₃ hr₁ hr12 hr23 hr₃ hm1 hm2
    obtain ⟨N₀, hN₀, hviol⟩ := separated_positive_intervals_violation hsupp hs0 hs1
      hr₁ hr12 hr23 hr₃ hm1 hm2
    have hlt := hviol N₀ hN₀ le_rfl
    let X0 := twoPtPosDist 1 (r₁ / 2) (half_pos hr₁) N₀ hN₀
    let Y0 := twoPtPosDist 2 (r₁ / 2 + (r₂ + r₃) / 2)
      (add_pos (half_pos hr₁) (half_pos (add_pos (lt_of_lt_of_le hr₁ hr12)
        (lt_trans (lt_of_lt_of_le hr₁ hr12) hr23)))) N₀ hN₀
    have hle := hdec (1 / 2) (by norm_num) (by norm_num) X0 Y0
    have h2pow : (1 / 2 : ℝ) ^ s = (2 : ℝ) ^ (-s) := by
      rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]
    have h_rhs : (1 / 2 : ℝ) ^ s * boundaryMeasureFunctional μ (1 - s) X0 +
        (1 - 1 / 2 : ℝ) ^ s * boundaryMeasureFunctional μ (1 - s) Y0 =
        (2 : ℝ) ^ (-s) * (boundaryMeasureFunctional μ (1 - s) X0 +
          boundaryMeasureFunctional μ (1 - s) Y0) := by
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h12, h2pow, ← mul_add]
    rw [h_rhs] at hle
    exact not_lt_of_ge hle hlt
  by_cases h_zero : μ (Set.Ioc (0 : ℝ) 1) = 0
  · exact Or.inl h_zero
  · refine Or.inr ?_
    have h_pos : 0 < μ (Set.Ioc (0 : ℝ) 1) := pos_iff_ne_zero.mpr h_zero
    let S : Set ℝ := {x ∈ Set.Icc (0 : ℝ) 1 | μ (Set.Ioc x 1) = 0}
    have h1_mem : (1 : ℝ) ∈ S := by simp [S]
    have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
    have hS_bdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
    let r : ℝ := sInf S
    have hr_ge0 : 0 ≤ r := le_csInf hS_ne fun x hx => hx.1.1
    have hr_le1 : r ≤ 1 := csInf_le hS_bdd h1_mem
    have h_right_null : μ (Set.Ioc r 1) = 0 := by
      have h_gt_null : ∀ y : ℝ, r < y → μ (Set.Ioc y 1) = 0 := by
        intro y hy
        obtain ⟨x, hxS, hxy⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hy
        exact measure_mono_null (Set.Ioc_subset_Ioc_left hxy.le) hxS.2
      have h_union : Set.Ioc r 1 = ⋃ k : ℕ, Set.Ioc (r + 1 / ((k : ℝ) + 1)) 1 := by
        ext t
        simp only [Set.mem_Ioc, Set.mem_iUnion]
        constructor
        · rintro ⟨htr, ht1⟩
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / (t - r))
          refine ⟨k, ?_, ht1⟩
          have htr_pos : 0 < t - r := sub_pos.mpr htr
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have h1 : 1 / ((k : ℝ) + 1) < t - r := by
            rw [div_lt_iff₀ hk_pos]
            have h2 : 1 < (t - r) * (k : ℝ) :=
              (div_lt_iff₀ htr_pos).mp hk |>.trans_eq (mul_comm _ _)
            linarith
          linarith
        · rintro ⟨k, htk, ht1⟩
          have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          exact ⟨by linarith, ht1⟩
      rw [h_union]
      exact measure_iUnion_null fun k =>
        h_gt_null _ (lt_add_of_pos_right r (by positivity))
    have hr_pos : 0 < r := by
      refine lt_of_le_of_ne hr_ge0 ?_
      intro hr0
      rw [← hr0] at h_right_null
      exact h_zero h_right_null
    have h_left_null : μ (Set.Ioo 0 r) = 0 := by
      have h_sub_null : ∀ k : ℕ,
          μ (Set.Icc (r / ((k : ℝ) + 3)) (r - r / ((k : ℝ) + 3))) = 0 := by
        intro k
        by_contra h_ne
        have hm1 : 0 < μ (Set.Icc (r / ((k : ℝ) + 3)) (r - r / ((k : ℝ) + 3))) :=
          pos_iff_ne_zero.mpr h_ne
        let a_k := r / ((k : ℝ) + 3)
        let b_k := r - r / ((k : ℝ) + 3)
        let r₃ := r - r / (2 * ((k : ℝ) + 3))
        have hk3 : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have ha_pos : 0 < a_k := div_pos hr_pos (by linarith)
        have hab : a_k ≤ b_k := by
          dsimp [a_k, b_k]
          have : 2 * (r / ((k : ℝ) + 3)) ≤ r := by
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]
            nlinarith
          linarith
        have hbr3 : b_k < r₃ := by
          dsimp [b_k, r₃]
          have : r / (2 * ((k : ℝ) + 3)) < r / ((k : ℝ) + 3) :=
            div_lt_div_of_pos_left hr_pos (by linarith) (by linarith)
          linarith
        have hr3_lt_r : r₃ < r := by
          dsimp [r₃]
          have : 0 < r / (2 * ((k : ℝ) + 3)) := div_pos hr_pos (by linarith)
          linarith
        have hr3_ge0 : 0 ≤ r₃ := le_trans ha_pos.le (le_trans hab hbr3.le)
        have hr3_le1 : r₃ ≤ 1 := le_trans hr3_lt_r.le hr_le1
        have hr3_not_S : r₃ ∉ S := fun hmem => not_le_of_gt hr3_lt_r (csInf_le hS_bdd hmem)
        have hm2_ioc : μ (Set.Ioc r₃ 1) ≠ 0 := by
          intro h0
          exact hr3_not_S ⟨⟨hr3_ge0, hr3_le1⟩, h0⟩
        have hm2 : 0 < μ (Set.Icc r₃ 1) :=
          lt_of_lt_of_le (pos_iff_ne_zero.mpr hm2_ioc) (measure_mono Set.Ioc_subset_Icc_self)
        exact h_no_sep ha_pos hab hbr3 hr3_le1 hm1 hm2
      have h_union : Set.Ioo 0 r =
          ⋃ k : ℕ, Set.Icc (r / ((k : ℝ) + 3)) (r - r / ((k : ℝ) + 3)) := by
        ext t
        simp only [Set.mem_Ioo, Set.mem_iUnion, Set.mem_Icc]
        constructor
        · rintro ⟨ht0, htr⟩
          let δ := min t (r - t)
          have hδ : 0 < δ := lt_min ht0 (sub_pos.mpr htr)
          obtain ⟨k, hk⟩ := exists_nat_gt (r / δ)
          refine ⟨k, ?_, ?_⟩
          · have hk3 : r / δ < (k : ℝ) + 3 := lt_trans hk (by linarith)
            have h1 : r / ((k : ℝ) + 3) < δ :=
              (div_lt_iff₀ (by positivity)).mpr
                ((div_lt_iff₀ hδ).mp hk3 |>.trans_eq (mul_comm _ _))
            exact le_trans h1.le (min_le_left _ _)
          · have hk3 : r / δ < (k : ℝ) + 3 := lt_trans hk (by linarith)
            have h1 : r / ((k : ℝ) + 3) < δ :=
              (div_lt_iff₀ (by positivity)).mpr
                ((div_lt_iff₀ hδ).mp hk3 |>.trans_eq (mul_comm _ _))
            have h2 : r / ((k : ℝ) + 3) ≤ r - t := le_trans h1.le (min_le_right _ _)
            linarith
        · rintro ⟨k, h1, h2⟩
          have ha_pos : 0 < r / ((k : ℝ) + 3) := div_pos hr_pos (by positivity)
          exact ⟨lt_of_lt_of_le ha_pos h1, by linarith⟩
      rw [h_union]
      exact measure_iUnion_null h_sub_null
    have h_diff_null : μ (Set.Ioc (0 : ℝ) 1 \ {r}) = 0 := by
      have h_sub : Set.Ioc (0 : ℝ) 1 \ {r} ⊆ Set.Ioo 0 r ∪ Set.Ioc r 1 := by
        intro t ⟨⟨ht0, ht1⟩, htr⟩
        simp only [Set.mem_singleton_iff] at htr
        rcases lt_or_gt_of_ne htr with hlt | hgt
        · exact Or.inl ⟨ht0, hlt⟩
        · exact Or.inr ⟨hgt, ht1⟩
      exact measure_mono_null h_sub (measure_union_null h_left_null h_right_null)
    have hr_atom_pos : 0 < μ {r} := by
      have h_le : μ (Set.Ioc (0 : ℝ) 1) ≤ μ (Set.Ioc (0 : ℝ) 1 \ {r}) + μ {r} := by
        calc
          μ (Set.Ioc (0 : ℝ) 1) ≤ μ ((Set.Ioc (0 : ℝ) 1 \ {r}) ∪ {r}) :=
            measure_mono (by intro x hx; by_cases h : x = r <;> simp [hx, h])
          _ ≤ μ (Set.Ioc (0 : ℝ) 1 \ {r}) + μ {r} := measure_union_le _ _
      rw [h_diff_null, zero_add] at h_le
      exact lt_of_lt_of_le h_pos h_le
    have h_restrict : μ.restrict (Set.Ioc (0 : ℝ) 1) = (μ {r}) • Measure.dirac r := by
      ext E hE
      rw [Measure.restrict_apply hE, smul_apply, Measure.dirac_apply' r hE, smul_eq_mul]
      by_cases hrE : r ∈ E
      · simp only [Set.indicator_of_mem hrE, Pi.one_apply, mul_one]
        have h_sub1 : ({r} : Set ℝ) ⊆ E ∩ Set.Ioc (0 : ℝ) 1 := by
          intro x hx
          rw [Set.mem_singleton_iff] at hx
          subst hx
          exact ⟨hrE, hr_pos, hr_le1⟩
        have h_sub2 : E ∩ Set.Ioc (0 : ℝ) 1 ⊆ ({r} : Set ℝ) ∪ (Set.Ioc (0 : ℝ) 1 \ {r}) := by
          intro x hx
          by_cases hxr : x = r
          · exact Or.inl hxr
          · exact Or.inr ⟨hx.2, hxr⟩
        refine le_antisymm ?_ (measure_mono h_sub1)
        calc
          μ (E ∩ Set.Ioc (0 : ℝ) 1) ≤ μ (({r} : Set ℝ) ∪ (Set.Ioc (0 : ℝ) 1 \ {r})) :=
            measure_mono h_sub2
          _ ≤ μ {r} + μ (Set.Ioc (0 : ℝ) 1 \ {r}) := measure_union_le _ _
          _ = μ {r} := by rw [h_diff_null, add_zero]
      · rw [Set.indicator_of_notMem hrE, mul_zero]
        have h_sub : E ∩ Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioc (0 : ℝ) 1 \ {r} := by
          intro x hx
          refine ⟨hx.2, ?_⟩
          intro hxr
          rw [Set.mem_singleton_iff] at hxr
          exact hrE (hxr ▸ hx.1)
        exact measure_mono_null h_sub h_diff_null
    refine ⟨r, ⟨⟨hr_pos, hr_le1⟩, hr_atom_pos, h_diff_null, h_restrict⟩, ?_⟩
    rintro r' ⟨hr'_mem, hr'_pos, -, -⟩
    by_contra hne
    have h_sub : ({r'} : Set ℝ) ⊆ Set.Ioc (0 : ℝ) 1 \ {r} := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨hr'_mem, hne⟩
    have h0 : μ {r'} = 0 := measure_mono_null h_sub h_diff_null
    exact hr'_pos.ne' h0

/-! ### Heavy left-tail test family, zero atomlessness, and negative inverse-moment bound -/

/-- Heavy left-tail two-point distribution taking `-n` with probability `1 - 1/n` and `C * n`
with probability `1/n`. -/
def heavyLeftTailDist (C : ℝ) (n : ℕ) (hn : 2 ≤ n) : FinProbDist where
  n := 2
  val := ![-(n : ℝ), C * (n : ℝ)]
  prob := ![1 - 1 / (n : ℝ), 1 / (n : ℝ)]
  prob_nonneg := fun i => by
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact div_nonneg zero_le_one (by linarith)
  sum_prob := by
    rw [Fin.sum_univ_two]
    simp

lemma heavyLeftTailDist_mgf (C : ℝ) (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    (∑ i : Fin (heavyLeftTailDist C n hn).n,
        (heavyLeftTailDist C n hn).prob i * Real.exp (t * (heavyLeftTailDist C n hn).val i)) =
      (1 - 1 / (n : ℝ)) * Real.exp (-(t * (n : ℝ))) +
      (1 / (n : ℝ)) * Real.exp (t * C * (n : ℝ)) := by
  change (∑ i : Fin 2, _) = _
  rw [Fin.sum_univ_two]
  simp only [heavyLeftTailDist, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  congr 2 <;> ring_nf

lemma heavyLeftTailDist_mean (C : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    (heavyLeftTailDist C n hn).distKernel 0 = -((n : ℝ) - 1 - C) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hn)
  rw [FinProbDist.distKernel_zero]
  change (∑ i : Fin 2, _) = _
  rw [Fin.sum_univ_two]
  simp only [heavyLeftTailDist, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp [hn_pos.ne']
  ring

/-- Degenerate point-mass distribution identically equal to `0`. -/
def zeroDist : FinProbDist where
  n := 1
  val := ![0]
  prob := ![1]
  prob_nonneg := fun i => by fin_cases i; norm_num
  sum_prob := by rw [Fin.sum_univ_one]; simp

@[simp]
lemma zeroDist_mgf (t : ℝ) :
    (∑ j : Fin zeroDist.n, zeroDist.prob j * Real.exp (t * zeroDist.val j)) = 1 := by
  change (∑ j : Fin 1, _) = _
  rw [Fin.sum_univ_one]
  simp [zeroDist]

@[simp]
lemma zeroDist_distKernel (t : ℝ) : zeroDist.distKernel t = 0 := by
  by_cases ht : t = 0
  · subst ht
    rw [FinProbDist.distKernel_zero]
    change (∑ j : Fin 1, _) = _
    rw [Fin.sum_univ_one]
    simp [zeroDist]
  · rw [FinProbDist.distKernel_of_ne_zero ht, zeroDist_mgf, Real.log_one, zero_div]

@[simp]
lemma boundaryMeasureFunctional_zeroDist (μ : Measure ℝ) (q : ℝ) :
    boundaryMeasureFunctional μ q zeroDist = 1 := by
  simp [boundaryMeasureFunctional]

private lemma three_part_integral_decomp {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    {r u : ℝ} (_hr : r ∈ Set.Ioc (0 : ℝ) 1) (hu : 0 ≤ u)
    (hpos : μ.restrict (Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal u • Measure.dirac r)
    {f : ℝ → ℝ} (hf : Integrable f μ) :
    ∫ t, f t ∂μ = (∫ t in Set.Ico (-1 : ℝ) 0, f t ∂μ) + (μ {0}).toReal * f 0 + u * f r := by
  have h_res : μ.restrict (Set.Icc (-1 : ℝ) 1) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
  have h_split1 : Set.Icc (-1 : ℝ) 1 = Set.Ico (-1 : ℝ) 0 ∪ ({0} ∪ Set.Ioc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨hx1, hx2⟩
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · exact Or.inl ⟨hx1, hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hgt, hx2⟩)
    · rintro (⟨hx1, hx2⟩ | rfl | ⟨hx1, hx2⟩) <;> constructor <;> linarith
  have h_disj1 : Disjoint (Set.Ico (-1 : ℝ) 0) ({0} ∪ Set.Ioc (0 : ℝ) 1) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hx0⟩ (rfl | ⟨hgt, _⟩) <;> linarith
  have h_disj2 : Disjoint ({0} : Set ℝ) (Set.Ioc (0 : ℝ) 1) := by
    rw [Set.disjoint_left]
    rintro x rfl ⟨hgt, _⟩
    linarith
  have h_tot : ∫ t, f t ∂μ = ∫ t in Set.Icc (-1 : ℝ) 1, f t ∂μ := by
    simp [h_res]
  rw [h_tot, h_split1,
    setIntegral_union h_disj1 (measurableSet_singleton 0 |>.union measurableSet_Ioc)
      hf.integrableOn hf.integrableOn,
    setIntegral_union h_disj2 measurableSet_Ioc hf.integrableOn hf.integrableOn]
  have h_zero_pt : ∫ t in ({0} : Set ℝ), f t ∂μ = (μ {0}).toReal * f 0 := by
    have hae : ∀ᵐ x ∂(μ.restrict ({0} : Set ℝ)), f x = f 0 := by
      rw [ae_restrict_iff' (measurableSet_singleton 0)]
      exact Eventually.of_forall fun x hx => by rw [Set.mem_singleton_iff.mp hx]
    rw [integral_congr_ae hae, setIntegral_const, Measure.real, smul_eq_mul]
  have h_pos_pt : ∫ t in Set.Ioc (0 : ℝ) 1, f t ∂μ = u * f r := by
    rw [hpos, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hu, smul_eq_mul]
  rw [h_zero_pt, h_pos_pt, add_assoc]

private lemma heavyLeftTail_GX_lower_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    {q r u : ℝ} (hq : 0 < q) (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hu : u ∈ Set.Ioc (0 : ℝ) 1)
    (hpos : μ.restrict (Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal u • Measure.dirac r)
    {n : ℕ} (hn2 : 2 ≤ n) (hnC : 2 / u + 3 ≤ (n : ℝ)) :
    Real.exp (q * ((1 / 2) * (n : ℝ) - (u / r) * (-Real.log (r / (2 * u))))) ≤
      boundaryMeasureFunctional μ q (heavyLeftTailDist (2 / u) n hn2) := by
  let C : ℝ := 2 / u
  have hr_pos : 0 < r := hr.1
  have hu_pos : 0 < u := hu.1
  have hC_pos : 0 < C := div_pos two_pos hu_pos
  have huC : u * C = 2 := mul_div_cancel₀ 2 hu_pos.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hn2)
  let Xn := heavyLeftTailDist C n hn2
  have h_mass_nonpos : (μ (Set.Ico (-1 : ℝ) 0)).toReal + (μ {0}).toReal = 1 - u := by
    have h1 := three_part_integral_decomp hsupp hr hu_pos.le hpos (integrable_const (1 : ℝ))
    rw [integral_const, setIntegral_const] at h1
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one] at h1
    linarith
  have hKm1 : -(n : ℝ) ≤ Xn.distKernel (-1) := by
    rw [Xn.distKernel_of_ne_zero (by norm_num : (-1 : ℝ) ≠ 0)]
    have h_mgf_m1 : ∑ i : Fin Xn.n, Xn.prob i * Real.exp ((-1) * Xn.val i) ≤
        Real.exp (n : ℝ) := by
      dsimp only [Xn]
      rw [heavyLeftTailDist_mgf]
      have h1 : -((-1 : ℝ) * (n : ℝ)) = (n : ℝ) := by ring
      have h2 : Real.exp ((-1) * C * (n : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have h3 : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp hn_pos.le
      have h4 : 0 ≤ 1 / (n : ℝ) := by positivity
      rw [h1]
      nlinarith
    have h_log := Real.log_le_log (Xn.mgf_pos (-1)) h_mgf_m1
    rw [Real.log_exp] at h_log
    linarith [ (by ring : Real.log (∑ i : Fin Xn.n, Xn.prob i * Real.exp (-1 * Xn.val i)) / (-1) =
      -Real.log (∑ i : Fin Xn.n, Xn.prob i * Real.exp (-1 * Xn.val i))) ]
  have hKr : C * (n : ℝ) - Real.log (n : ℝ) / r ≤ Xn.distKernel r := by
    rw [Xn.distKernel_of_ne_zero hr_pos.ne']
    have h_mgf_r : (1 / (n : ℝ)) * Real.exp (r * C * (n : ℝ)) ≤
        ∑ i : Fin Xn.n, Xn.prob i * Real.exp (r * Xn.val i) := by
      dsimp only [Xn]
      rw [heavyLeftTailDist_mgf]
      have h_nn : 0 ≤ (1 - 1 / (n : ℝ)) * Real.exp (-(r * (n : ℝ))) := by
        have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
        have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
      linarith
    have h_log := Real.log_le_log (mul_pos (one_div_pos.mpr hn_pos) (Real.exp_pos _)) h_mgf_r
    rw [one_div, Real.log_mul (inv_ne_zero hn_pos.ne') (Real.exp_pos _).ne',
      ← one_div, Real.log_div one_ne_zero hn_pos.ne', Real.log_one, zero_sub,
      Real.log_exp] at h_log
    rw [le_div_iff₀ hr_pos]
    have heq : (C * (n : ℝ) - Real.log (n : ℝ) / r) * r =
        r * C * (n : ℝ) - Real.log (n : ℝ) := by
      field_simp [hr_pos.ne']
    linarith
  have hX_int : Integrable (fun t => Xn.distKernel t) μ :=
    integrable_distKernel_of_supp_Icc hsupp Xn
  unfold boundaryMeasureFunctional
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hq.le)
  rw [three_part_integral_decomp hsupp hr hu_pos.le hpos hX_int]
  have h_neg_int : (-(n : ℝ)) * (μ (Set.Ico (-1 : ℝ) 0)).toReal ≤
      ∫ t in Set.Ico (-1 : ℝ) 0, Xn.distKernel t ∂μ := by
    have h_ae : ∀ᵐ t ∂(μ.restrict (Set.Ico (-1 : ℝ) 0)), -(n : ℝ) ≤ Xn.distKernel t := by
      rw [ae_restrict_iff' measurableSet_Ico]
      exact Eventually.of_forall fun t ht =>
        le_trans hKm1 (Xn.monotone_distKernel ht.1)
    have h_le := integral_mono_ae (integrable_const _) hX_int.integrableOn h_ae
    rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm] at h_le
    exact h_le
  have h_zero_low : (-(n : ℝ)) * (μ {0}).toReal ≤ (μ {0}).toReal * Xn.distKernel 0 := by
    have h1 : -(n : ℝ) ≤ Xn.distKernel 0 :=
      le_trans hKm1 (Xn.monotone_distKernel (by norm_num))
    nlinarith [ENNReal.toReal_nonneg (a := μ {0})]
  have h_log_n : Real.log (n : ℝ) ≤ (r / (2 * u)) * (n : ℝ) - Real.log (r / (2 * u)) := by
    let α := r / (2 * u)
    have hα : 0 < α := div_pos hr_pos (by positivity)
    have h_exp : α * (n : ℝ) ≤ Real.exp (α * (n : ℝ)) :=
      le_trans (by linarith) (Real.add_one_le_exp (α * (n : ℝ)))
    have h_l := Real.log_le_log (mul_pos hα hn_pos) h_exp
    rw [Real.log_mul hα.ne' hn_pos.ne', Real.log_exp] at h_l
    linarith
  have h_ur_log : (u / r) * Real.log (n : ℝ) ≤
      (1 / 2) * (n : ℝ) + (u / r) * (-Real.log (r / (2 * u))) := by
    have h_mul := mul_le_mul_of_nonneg_left h_log_n (div_pos hu_pos hr_pos).le
    have h_c : (u / r) * ((r / (2 * u)) * (n : ℝ)) = (1 / 2) * (n : ℝ) := by
      field_simp [hr_pos.ne', hu_pos.ne']
    linarith
  have h_sum_neg : (-(n : ℝ)) * (μ (Set.Ico (-1 : ℝ) 0)).toReal +
      (-(n : ℝ)) * (μ {0}).toReal = (-(n : ℝ)) * (1 - u) := by
    calc
      (-(n : ℝ)) * (μ (Set.Ico (-1 : ℝ) 0)).toReal + (-(n : ℝ)) * (μ {0}).toReal
          = (-(n : ℝ)) * ((μ (Set.Ico (-1 : ℝ) 0)).toReal + (μ {0}).toReal) := by ring
      _ = (-(n : ℝ)) * (1 - u) := by rw [h_mass_nonpos]
  have h_ur_eq : u * (C * (n : ℝ) - Real.log (n : ℝ) / r) =
      2 * (n : ℝ) - (u / r) * Real.log (n : ℝ) := by
    calc
      u * (C * (n : ℝ) - Real.log (n : ℝ) / r)
          = (u * C) * (n : ℝ) - (u / r) * Real.log (n : ℝ) := by ring
      _ = 2 * (n : ℝ) - (u / r) * Real.log (n : ℝ) := by rw [huC]
  have hu_Kr : u * (C * (n : ℝ) - Real.log (n : ℝ) / r) ≤ u * Xn.distKernel r :=
    mul_le_mul_of_nonneg_left hKr hu_pos.le
  have hun : 0 ≤ u * (n : ℝ) := mul_nonneg hu_pos.le hn_pos.le
  have h_alg : (-(n : ℝ)) * (1 - u) + (2 * (n : ℝ) - (u / r) * Real.log (n : ℝ)) =
      (n : ℝ) + u * (n : ℝ) - (u / r) * Real.log (n : ℝ) := by ring
  linarith

private lemma heavyLeftTail_mix_ineq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    {s : ℝ} (hs1 : s < 1)
    (hdec : SatisfiesDecoherenceBound μ s)
    {r u : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hu : u ∈ Set.Ioc (0 : ℝ) 1)
    (hpos : μ.restrict (Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal u • Measure.dirac r)
    {ε : ℝ} (hε0 : 0 < ε) {n : ℕ} (hn2 : 2 ≤ n) (hnC : 2 / u + 3 ≤ (n : ℝ)) :
    let q := 1 - s
    let C := 2 / u
    let p := Real.exp (-1)
    let Xn := heavyLeftTailDist C n hn2
    q * (1 - p) * ((n : ℝ) - 1 - C) * (μ {0}).toReal +
      q * (-Real.log (p + (1 - p) * Real.exp (-ε * ((n : ℝ) - 1 - C)))) *
        (∫ t in Set.Icc (-1 : ℝ) (-ε), |t|⁻¹ ∂μ) -
      q * u / r ≤
      Real.log (p ^ s + (1 - p) ^ s / boundaryMeasureFunctional μ q Xn) := by
  intro q C p Xn
  have hq : 0 < q := sub_pos.mpr hs1
  have hr_pos : 0 < r := hr.1
  have hu_pos : 0 < u := hu.1
  have hm_pos : 0 < (n : ℝ) - 1 - C := by dsimp [C]; linarith
  have hp0 : 0 < p := Real.exp_pos (-1)
  have hp1 : p < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlog_p : Real.log p = -1 := Real.log_exp (-1)
  have hK0 : Xn.distKernel 0 = -((n : ℝ) - 1 - C) := heavyLeftTailDist_mean C n hn2
  let Zn := Xn.mix p hp0.le hp1.le zeroDist
  have hX_int : Integrable (fun t => Xn.distKernel t) μ :=
    integrable_distKernel_of_supp_Icc hsupp Xn
  have hZ_int : Integrable (fun t => Zn.distKernel t) μ :=
    integrable_distKernel_of_supp_Icc hsupp Zn
  have h_diff_0 : Zn.distKernel 0 - Xn.distKernel 0 = (1 - p) * ((n : ℝ) - 1 - C) := by
    rw [FinProbDist.mix_mean, zeroDist_distKernel, mul_zero, add_zero, hK0]
    ring
  have h_diff_r : -1 / r ≤ Zn.distKernel r - Xn.distKernel r := by
    rw [Zn.distKernel_of_ne_zero hr_pos.ne', Xn.distKernel_of_ne_zero hr_pos.ne', ← sub_div]
    have h_mgf_Z : p * (∑ i : Fin Xn.n, Xn.prob i * Real.exp (r * Xn.val i)) ≤
        ∑ k : Fin Zn.n, Zn.prob k * Real.exp (r * Zn.val k) := by
      rw [FinProbDist.mix_mgf, zeroDist_mgf, mul_one]
      linarith [sub_nonneg.mpr hp1.le]
    have h_log := Real.log_le_log (mul_pos hp0 (Xn.mgf_pos r)) h_mgf_Z
    rw [Real.log_mul hp0.ne' (Xn.mgf_pos r).ne', hlog_p] at h_log
    exact (div_le_div_iff_of_pos_right hr_pos).mpr (by linarith)
  have h_diff_neg_nn : ∀ t ∈ Set.Ico (-1 : ℝ) 0, 0 ≤ Zn.distKernel t - Xn.distKernel t := by
    intro t ht
    have ht_neg : t < 0 := ht.2
    have hKt_le0 : Xn.distKernel t ≤ Xn.distKernel 0 := Xn.monotone_distKernel ht_neg.le
    have hKt_neg : Xn.distKernel t < 0 := by linarith
    have h_log_pos : 0 < Real.log (∑ i : Fin Xn.n, Xn.prob i * Real.exp (t * Xn.val i)) := by
      by_contra hle
      have hL : Real.log (∑ i : Fin Xn.n, Xn.prob i * Real.exp (t * Xn.val i)) ≤ 0 :=
        le_of_not_gt hle
      have hnn : 0 ≤ Xn.distKernel t := by
        rw [Xn.distKernel_of_ne_zero ht_neg.ne]
        exact div_nonneg_of_nonpos hL ht_neg.le
      linarith
    have h_mgf_gt1 : 1 < ∑ i : Fin Xn.n, Xn.prob i * Real.exp (t * Xn.val i) := by
      by_contra hle
      exact not_le_of_gt h_log_pos (Real.log_nonpos (Xn.mgf_pos t).le (le_of_not_gt hle))
    have h_mgf_Z_le : ∑ k : Fin Zn.n, Zn.prob k * Real.exp (t * Zn.val k) ≤
        ∑ i : Fin Xn.n, Xn.prob i * Real.exp (t * Xn.val i) := by
      rw [FinProbDist.mix_mgf, zeroDist_mgf, mul_one]
      nlinarith [sub_pos.mpr hp1]
    have h_log_le := Real.log_le_log (Zn.mgf_pos t) h_mgf_Z_le
    rw [Zn.distKernel_of_ne_zero ht_neg.ne, Xn.distKernel_of_ne_zero ht_neg.ne, ← sub_div]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr h_log_le) ht_neg.le
  let c_n : ℝ := -Real.log (p + (1 - p) * Real.exp (-ε * ((n : ℝ) - 1 - C)))
  have h_diff_eps : ∀ t ∈ Set.Icc (-1 : ℝ) (-ε),
      c_n * |t|⁻¹ ≤ Zn.distKernel t - Xn.distKernel t := by
    intro t ht
    have ht_neg : t < 0 := lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hε0)
    have h_abs_t : |t| = -t := abs_of_neg ht_neg
    have hKt_le : Xn.distKernel t ≤ -((n : ℝ) - 1 - C) := by
      rw [← hK0]
      exact Xn.monotone_distKernel ht_neg.le
    have h_log_ge : (-t) * ((n : ℝ) - 1 - C) ≤
        Real.log (∑ i : Fin Xn.n, Xn.prob i * Real.exp (t * Xn.val i)) := by
      rw [Xn.distKernel_of_ne_zero ht_neg.ne] at hKt_le
      have hmul := mul_le_mul_of_nonneg_right (neg_le_neg hKt_le) (neg_pos.mpr ht_neg).le
      have h_lhs : -(Real.log (∑ i : Fin Xn.n, Xn.prob i * Real.exp (t * Xn.val i)) / t) * (-t) =
          Real.log (∑ i : Fin Xn.n, Xn.prob i * Real.exp (t * Xn.val i)) := by
        field_simp [ht_neg.ne]
      linarith
    have h_eps_le : ε * ((n : ℝ) - 1 - C) ≤ (-t) * ((n : ℝ) - 1 - C) :=
      mul_le_mul_of_nonneg_right (by linarith [ht.2]) hm_pos.le
    have h_exp_ge : Real.exp (ε * ((n : ℝ) - 1 - C)) ≤
        ∑ i : Fin Xn.n, Xn.prob i * Real.exp (t * Xn.val i) := by
      calc
        Real.exp (ε * ((n : ℝ) - 1 - C))
            ≤ Real.exp (Real.log (∑ i : Fin Xn.n, Xn.prob i * Real.exp (t * Xn.val i))) :=
              Real.exp_le_exp.mpr (le_trans h_eps_le h_log_ge)
        _ = ∑ i : Fin Xn.n, Xn.prob i * Real.exp (t * Xn.val i) :=
              Real.exp_log (Xn.mgf_pos t)
    have h_one_le : (1 : ℝ) ≤ (∑ i : Fin Xn.n, Xn.prob i * Real.exp (t * Xn.val i)) *
        Real.exp (-ε * ((n : ℝ) - 1 - C)) := by
      have := mul_le_mul_of_nonneg_right h_exp_ge (Real.exp_pos (-ε * ((n : ℝ) - 1 - C))).le
      rw [← Real.exp_add, (by ring : ε * ((n : ℝ) - 1 - C) + -ε * ((n : ℝ) - 1 - C) = 0),
        Real.exp_zero] at this
      exact this
    have h_mgf_Z_up : ∑ k : Fin Zn.n, Zn.prob k * Real.exp (t * Zn.val k) ≤
        (∑ i : Fin Xn.n, Xn.prob i * Real.exp (t * Xn.val i)) *
          (p + (1 - p) * Real.exp (-ε * ((n : ℝ) - 1 - C))) := by
      rw [FinProbDist.mix_mgf, zeroDist_mgf, mul_one]
      nlinarith [sub_pos.mpr hp1]
    have h_log_up := Real.log_le_log (Zn.mgf_pos t) h_mgf_Z_up
    have h_pos_fac : 0 < p + (1 - p) * Real.exp (-ε * ((n : ℝ) - 1 - C)) :=
      add_pos_of_pos_of_nonneg hp0 (mul_nonneg (sub_nonneg.mpr hp1.le) (Real.exp_pos _).le)
    rw [Real.log_mul (Xn.mgf_pos t).ne' h_pos_fac.ne'] at h_log_up
    rw [Zn.distKernel_of_ne_zero ht_neg.ne, Xn.distKernel_of_ne_zero ht_neg.ne, ← sub_div,
      h_abs_t]
    have h_nt_pos : 0 < -t := neg_pos.mpr ht_neg
    have h_step : c_n ≤
        -(Real.log (∑ k : Fin Zn.n, Zn.prob k * Real.exp (t * Zn.val k)) -
          Real.log (∑ i : Fin Xn.n, Xn.prob i * Real.exp (t * Xn.val i))) := by
      dsimp [c_n]
      linarith
    have h_div := div_le_div_of_nonneg_right h_step h_nt_pos.le
    have h_eq : -(Real.log (∑ k : Fin Zn.n, Zn.prob k * Real.exp (t * Zn.val k)) -
        Real.log (∑ i : Fin Xn.n, Xn.prob i * Real.exp (t * Xn.val i))) / (-t) =
        (Real.log (∑ k : Fin Zn.n, Zn.prob k * Real.exp (t * Zn.val k)) -
          Real.log (∑ i : Fin Xn.n, Xn.prob i * Real.exp (t * Xn.val i))) / t := by
      field_simp [ht_neg.ne]
    rw [h_eq] at h_div
    simpa only [div_eq_mul_inv] using h_div
  have h_inv_int_eps : IntegrableOn (fun t : ℝ => |t|⁻¹) (Set.Icc (-1 : ℝ) (-ε)) μ := by
    have h_cont : ContinuousOn (fun t : ℝ => |t|⁻¹) (Set.Icc (-1 : ℝ) (-ε)) :=
      (continuous_abs.continuousOn).inv₀ fun t ht =>
        abs_ne_zero.mpr (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hε0)).ne
    exact h_cont.integrableOn_compact isCompact_Icc
  have h_int_neg_part :
      c_n * (∫ t in Set.Icc (-1 : ℝ) (-ε), |t|⁻¹ ∂μ) ≤
        ∫ t in Set.Ico (-1 : ℝ) 0, (Zn.distKernel t - Xn.distKernel t) ∂μ := by
    have h_sub_set : Set.Icc (-1 : ℝ) (-ε) ⊆ Set.Ico (-1 : ℝ) 0 :=
      fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hε0)⟩
    have h_ind_le : ∀ᵐ t ∂(μ.restrict (Set.Ico (-1 : ℝ) 0)),
        Set.indicator (Set.Icc (-1 : ℝ) (-ε)) (fun x => c_n * |x|⁻¹) t ≤
          Zn.distKernel t - Xn.distKernel t := by
      rw [ae_restrict_iff' measurableSet_Ico]
      exact Eventually.of_forall fun t ht => by
        by_cases hte : t ∈ Set.Icc (-1 : ℝ) (-ε)
        · rw [Set.indicator_of_mem hte]; exact h_diff_eps t hte
        · rw [Set.indicator_of_notMem hte]; exact h_diff_neg_nn t ht
    have h_ind_int : Integrable
        (Set.indicator (Set.Icc (-1 : ℝ) (-ε)) (fun x => c_n * |x|⁻¹))
        (μ.restrict (Set.Ico (-1 : ℝ) 0)) := by
      rw [integrable_indicator_iff measurableSet_Icc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr h_sub_set]
      exact h_inv_int_eps.const_mul c_n
    have h_le := integral_mono_ae h_ind_int (hZ_int.sub hX_int).integrableOn h_ind_le
    rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr h_sub_set, integral_const_mul] at h_le
    exact h_le
  have h_dec_n := hdec p hp0 hp1 Xn zeroDist
  rw [boundaryMeasureFunctional_zeroDist, mul_one] at h_dec_n
  have hGX_pos : 0 < boundaryMeasureFunctional μ q Xn := Real.exp_pos _
  have h_div_dec : boundaryMeasureFunctional μ q Zn / boundaryMeasureFunctional μ q Xn ≤
      p ^ s + (1 - p) ^ s / boundaryMeasureFunctional μ q Xn := by
    have h1 := div_le_div_of_nonneg_right h_dec_n hGX_pos.le
    have h2 : (p ^ s * boundaryMeasureFunctional μ q Xn + (1 - p) ^ s) /
        boundaryMeasureFunctional μ q Xn =
        p ^ s + (1 - p) ^ s / boundaryMeasureFunctional μ q Xn := by
      rw [add_div, mul_div_cancel_right₀ _ hGX_pos.ne']
    rwa [h2] at h1
  have h_log_dec := Real.log_le_log (div_pos (Real.exp_pos _) hGX_pos) h_div_dec
  change Real.log (boundaryMeasureFunctional μ q Zn / boundaryMeasureFunctional μ q Xn) ≤
    Real.log (p ^ s + (1 - p) ^ s / boundaryMeasureFunctional μ q Xn) at h_log_dec
  have hdiff_int : Integrable (fun t => Zn.distKernel t - Xn.distKernel t) μ :=
    Integrable.sub hZ_int hX_int
  have h_lhs_eq : Real.log (boundaryMeasureFunctional μ q Zn / boundaryMeasureFunctional μ q Xn) =
      q * ((∫ t in Set.Ico (-1 : ℝ) 0, (Zn.distKernel t - Xn.distKernel t) ∂μ) +
        (μ {0}).toReal * (Zn.distKernel 0 - Xn.distKernel 0) +
        u * (Zn.distKernel r - Xn.distKernel r)) := by
    rw [boundaryMeasureFunctional, boundaryMeasureFunctional, ← Real.exp_sub, Real.log_exp,
      ← mul_sub, ← integral_sub hZ_int hX_int]
    exact congrArg (q * ·) (three_part_integral_decomp hsupp hr hu_pos.le hpos hdiff_int)
  rw [h_lhs_eq, h_diff_0] at h_log_dec
  have h2 : -(u / r) ≤ u * (Zn.distKernel r - Xn.distKernel r) := by
    have := mul_le_mul_of_nonneg_left h_diff_r hu_pos.le
    have heq : u * (-1 / r) = -(u / r) := by ring
    linarith
  have h_sum_low : c_n * (∫ t in Set.Icc (-1 : ℝ) (-ε), |t|⁻¹ ∂μ) +
      (μ {0}).toReal * ((1 - p) * ((n : ℝ) - 1 - C)) - (u / r) ≤
      (∫ t in Set.Ico (-1 : ℝ) 0, (Zn.distKernel t - Xn.distKernel t) ∂μ) +
        (μ {0}).toReal * ((1 - p) * ((n : ℝ) - 1 - C)) +
        u * (Zn.distKernel r - Xn.distKernel r) := by
    linarith
  have hq_mul := mul_le_mul_of_nonneg_left h_sum_low hq.le
  have h_alg : q * (1 - p) * ((n : ℝ) - 1 - C) * (μ {0}).toReal +
      q * c_n * (∫ t in Set.Icc (-1 : ℝ) (-ε), |t|⁻¹ ∂μ) - q * u / r =
      q * (c_n * (∫ t in Set.Icc (-1 : ℝ) (-ε), |t|⁻¹ ∂μ) +
        (μ {0}).toReal * ((1 - p) * ((n : ℝ) - 1 - C)) - (u / r)) := by
    ring
  change q * (1 - p) * ((n : ℝ) - 1 - C) * (μ {0}).toReal +
    q * c_n * (∫ t in Set.Icc (-1 : ℝ) (-ε), |t|⁻¹ ∂μ) - q * u / r ≤ _
  rw [h_alg]
  exact le_trans hq_mul h_log_dec

/-- **Positive-Atom Zero-Atomlessness and Negative Inverse-Moment Bound Theorem**:
If a Borel probability measure `μ` on `[-1, 1]` satisfies the decoherence mixture inequality
(`0 < s < 1`, `q = 1 - s`) and its positive part on `(0, 1]` is `u δ_r` with `0 < u ≤ 1` and
`0 < r ≤ 1`, then:
1. `μ({0}) = 0` (there is no atom at zero);
2. `t ↦ |t|⁻¹` is `μ`-integrable on `[-1, 0)` (the negative-side inverse moment is finite);
3. `s + q ∫_{[-1, 0)} |t|⁻¹ dμ(t) ≤ q u / r`. -/
theorem positive_atom_zero_atomless_and_inverse_moment_bound
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hdec : SatisfiesDecoherenceBound μ s)
    {r u : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hu : u ∈ Set.Ioc (0 : ℝ) 1)
    (hpos : μ.restrict (Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal u • Measure.dirac r) :
    μ {0} = 0 ∧
      IntegrableOn (fun t : ℝ => |t|⁻¹) (Set.Ico (-1 : ℝ) 0) μ ∧
      s + (1 - s) * (∫ t in Set.Ico (-1 : ℝ) 0, |t|⁻¹ ∂μ) ≤ (1 - s) * u / r := by
  let q := 1 - s
  have hq : 0 < q := sub_pos.mpr hs1
  have hr_pos : 0 < r := hr.1
  have hu_pos : 0 < u := hu.1
  let C : ℝ := 2 / u
  let p : ℝ := Real.exp (-1)
  have hp0 : 0 < p := Real.exp_pos (-1)
  have hp1 : p < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlog_p : Real.log p = -1 := Real.log_exp (-1)
  have hps : p ^ s = Real.exp (-s) := by
    rw [Real.rpow_def_of_pos hp0, hlog_p]
    ring_nf
  -- Step 1: Deduce `μ {0} = 0`
  have h_zero_atom : μ {0} = 0 := by
    suffices h_real : (μ {0}).toReal = 0 by
      by_contra hne
      exact (ENNReal.toReal_pos hne (measure_ne_top μ {0})).ne' h_real
    by_contra hne
    have h_m0_pos : 0 < (μ {0}).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    let B_const := (u / r) * (-Real.log (r / (2 * u)))
    let M_rhs := Real.log (p ^ s + (1 - p) ^ s)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt
      (max (max 2 (C + 3)) (max (2 * |B_const| + 1)
        (C + 1 + (M_rhs + q * u / r + 1) / (q * (1 - p) * (μ {0}).toReal))))
    have hn2 : 2 ≤ N₁ := by
      have : (2 : ℝ) < (N₁ : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_left 2 (C + 3)) (le_max_left _ _)) hN₁
      exact_mod_cast this.le
    have hnC : 2 / u + 3 ≤ (N₁ : ℝ) :=
      (le_trans (le_max_right 2 (C + 3)) (le_max_left _ _)).trans hN₁.le
    have hnB : 2 * |B_const| + 1 < (N₁ : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN₁
    have hnBig : C + 1 + (M_rhs + q * u / r + 1) / (q * (1 - p) * (μ {0}).toReal) < (N₁ : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN₁
    have hGX_low := heavyLeftTail_GX_lower_bound hsupp hq hr hu hpos hn2 hnC
    have h_ineq := heavyLeftTail_mix_ineq hsupp hs1 hdec hr hu hpos zero_lt_one hn2 hnC
    have hGX_ge1 : 1 ≤ boundaryMeasureFunctional μ q (heavyLeftTailDist C N₁ hn2) := by
      have h_exp_nn : 0 ≤ q * ((1 / 2) * (N₁ : ℝ) - B_const) := by
        refine mul_nonneg hq.le ?_
        have : B_const ≤ |B_const| := le_abs_self B_const
        linarith
      exact le_trans (Real.one_le_exp h_exp_nn) hGX_low
    have h_rhs_le : Real.log (p ^ s + (1 - p) ^ s /
        boundaryMeasureFunctional μ q (heavyLeftTailDist C N₁ hn2)) ≤ M_rhs := by
      refine Real.log_le_log (add_pos (Real.rpow_pos_of_pos hp0 s)
        (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hp1) s)
          (lt_of_lt_of_le zero_lt_one hGX_ge1))) ?_
      have : (1 - p) ^ s / boundaryMeasureFunctional μ q (heavyLeftTailDist C N₁ hn2) ≤
          (1 - p) ^ s :=
        div_le_self (Real.rpow_pos_of_pos (sub_pos.mpr hp1) s).le hGX_ge1
      linarith
    have h_mid_nn : 0 ≤ q * (-Real.log (p + (1 - p) * Real.exp (-1 * ((N₁ : ℝ) - 1 - C)))) *
        (∫ t in Set.Icc (-1 : ℝ) (-1), |t|⁻¹ ∂μ) := by
      refine mul_nonneg (mul_nonneg hq.le ?_) ?_
      · rw [neg_nonneg]
        have h1 : Real.exp (-1 * ((N₁ : ℝ) - 1 - C)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by dsimp [C]; linarith)
        exact Real.log_nonpos
          (add_pos_of_pos_of_nonneg hp0
            (mul_nonneg (sub_nonneg.mpr hp1.le) (Real.exp_pos _).le)).le
          (by nlinarith [sub_pos.mpr hp1])
      · refine setIntegral_nonneg measurableSet_Icc fun t _ => by positivity
    have h_denom_pos : 0 < q * (1 - p) * (μ {0}).toReal :=
      mul_pos (mul_pos hq (sub_pos.mpr hp1)) h_m0_pos
    have h_gt : M_rhs + q * u / r + 1 <
        q * (1 - p) * ((N₁ : ℝ) - 1 - C) * (μ {0}).toReal := by
      have h1 : (M_rhs + q * u / r + 1) / (q * (1 - p) * (μ {0}).toReal) <
          (N₁ : ℝ) - 1 - C := by linarith
      exact ((div_lt_iff₀ h_denom_pos).mp h1).trans_eq (by ring)
    dsimp only [q, C, p] at h_ineq
    linarith
  -- Step 2: Truncated inverse-moment bound for every `ε ∈ (0, 1]`
  have h_trunc_bound : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      s + q * (∫ t in Set.Icc (-1 : ℝ) (-ε), |t|⁻¹ ∂μ) ≤ q * u / r := by
    intro ε hε0 _
    let I_ε := ∫ t in Set.Icc (-1 : ℝ) (-ε), |t|⁻¹ ∂μ
    have h_tendsto_lhs : Tendsto (fun n : ℕ =>
        q * (-Real.log (p + (1 - p) * Real.exp (-ε * ((n : ℝ) - 1 - C)))) * I_ε - q * u / r)
        atTop (𝓝 (q * 1 * I_ε - q * u / r)) := by
      have h_lin : Tendsto (fun n : ℕ => -ε * ((n : ℝ) - 1 - C)) atTop atBot := by
        have h1 : Tendsto (fun n : ℕ => (n : ℝ) - 1 - C) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
        exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hε0) h1
      have h_exp0 : Tendsto (fun n : ℕ => Real.exp (-ε * ((n : ℝ) - 1 - C))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp h_lin
      have h_arg : Tendsto (fun n : ℕ => p + (1 - p) * Real.exp (-ε * ((n : ℝ) - 1 - C)))
          atTop (𝓝 p) := by
        simpa using tendsto_const_nhds.add (h_exp0.const_mul (1 - p))
      have h_log_t : Tendsto (fun n : ℕ =>
          -Real.log (p + (1 - p) * Real.exp (-ε * ((n : ℝ) - 1 - C)))) atTop (𝓝 1) := by
        simpa [hlog_p] using ((Real.continuousAt_log hp0.ne').tendsto.comp h_arg).neg
      exact ((h_log_t.const_mul q).mul_const I_ε).sub tendsto_const_nhds
    let B_const := (u / r) * (-Real.log (r / (2 * u)))
    have h_tendsto_rhs : Tendsto (fun n : ℕ =>
        Real.log (p ^ s + (1 - p) ^ s /
          Real.exp (q * ((1 / 2) * (n : ℝ) - B_const)))) atTop (𝓝 (-s)) := by
      have h_lin : Tendsto (fun n : ℕ => q * ((1 / 2) * (n : ℝ) - B_const)) atTop atTop := by
        have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) - B_const) atTop atTop :=
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
        exact h1.const_mul_atTop hq
      have h_exp_top : Tendsto (fun n : ℕ =>
          Real.exp (q * ((1 / 2) * (n : ℝ) - B_const))) atTop atTop :=
        Real.tendsto_exp_atTop.comp h_lin
      have h_div0 : Tendsto (fun n : ℕ =>
          (1 - p) ^ s / Real.exp (q * ((1 / 2) * (n : ℝ) - B_const))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop h_exp_top
      have h_arg : Tendsto (fun n : ℕ =>
          p ^ s + (1 - p) ^ s / Real.exp (q * ((1 / 2) * (n : ℝ) - B_const)))
          atTop (𝓝 (p ^ s)) := by
        simpa using tendsto_const_nhds.add h_div0
      have h_ps_ne : p ^ s ≠ 0 := (Real.rpow_pos_of_pos hp0 s).ne'
      have h_log := (Real.continuousAt_log h_ps_ne).tendsto.comp h_arg
      have h_log_ps : Real.log (p ^ s) = -s := by rw [hps, Real.log_exp]
      simpa only [Function.comp_def, h_log_ps] using h_log
    have h_lim_le : q * 1 * I_ε - q * u / r ≤ -s := by
      refine le_of_tendsto_of_tendsto h_tendsto_lhs h_tendsto_rhs ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 2 (C + 3))
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have hn2 : 2 ≤ n := by
        have : (2 : ℝ) < (n : ℝ) :=
          lt_of_le_of_lt (le_max_left 2 (C + 3)) (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn))
        exact_mod_cast this.le
      have hnC : 2 / u + 3 ≤ (n : ℝ) :=
        (le_max_right 2 (C + 3)).trans (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn)).le
      have hGX_low := heavyLeftTail_GX_lower_bound hsupp hq hr hu hpos hn2 hnC
      have h_ineq := heavyLeftTail_mix_ineq hsupp hs1 hdec hr hu hpos hε0 hn2 hnC
      dsimp only at h_ineq
      rw [h_zero_atom, ENNReal.toReal_zero, mul_zero, zero_add] at h_ineq
      have h_div_mono : (1 - p) ^ s /
          boundaryMeasureFunctional μ q (heavyLeftTailDist C n hn2) ≤
          (1 - p) ^ s / Real.exp (q * ((1 / 2) * (n : ℝ) - B_const)) :=
        div_le_div_of_nonneg_left (Real.rpow_pos_of_pos (sub_pos.mpr hp1) s).le
          (Real.exp_pos _) hGX_low
      have h_rhs_mono : Real.log (p ^ s + (1 - p) ^ s /
          boundaryMeasureFunctional μ q (heavyLeftTailDist C n hn2)) ≤
          Real.log (p ^ s + (1 - p) ^ s / Real.exp (q * ((1 / 2) * (n : ℝ) - B_const))) :=
        Real.log_le_log
          (add_pos (Real.rpow_pos_of_pos hp0 s)
            (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hp1) s) (Real.exp_pos _)))
          (by linarith)
      exact le_trans h_ineq h_rhs_mono
    linarith
  -- Step 3: Monotone convergence on `[-1, 0) = ⋃ k : ℕ, [-1, -1/(k+1)]`
  let E : ℕ → Set ℝ := fun k => Set.Icc (-1 : ℝ) (-(1 / ((k : ℝ) + 1)))
  have hE_mono : Monotone E := by
    intro j k hjk t ht
    refine ⟨ht.1, le_trans ht.2 ?_⟩
    rw [neg_le_neg_iff]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)
  have hE_union : (⋃ k : ℕ, E k) = Set.Ico (-1 : ℝ) 0 := by
    ext t
    simp only [Set.mem_iUnion, E, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨k, ht1, ht2⟩
      have : -(1 / ((k : ℝ) + 1)) < 0 := neg_lt_zero.mpr (by positivity)
      exact ⟨ht1, lt_of_le_of_lt ht2 this⟩
    · rintro ⟨ht1, ht2⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (-t))
      refine ⟨k, ht1, ?_⟩
      have hnt : 0 < -t := neg_pos.mpr ht2
      have h1 : 1 / ((k : ℝ) + 1) < -t := by
        rw [div_lt_iff₀ (by positivity)]
        have : 1 < (-t) * (k : ℝ) := (div_lt_iff₀ hnt).mp hk |>.trans_eq (mul_comm _ _)
        linarith
      linarith
  have h_lintegral_bound :
      ∫⁻ t in Set.Ico (-1 : ℝ) 0, ENNReal.ofReal (|t|⁻¹) ∂μ ≤
        ENNReal.ofReal ((q * u / r - s) / q) := by
    let g_k : ℕ → ℝ → ℝ≥0∞ := fun k t =>
      Set.indicator (E k) (fun x => ENNReal.ofReal (|x|⁻¹)) t
    have hg_meas : ∀ k, Measurable (g_k k) := fun k => by
      have hm : Measurable (fun x : ℝ => ENNReal.ofReal (|x|⁻¹)) := by fun_prop
      exact hm.indicator measurableSet_Icc
    have hg_mono : Monotone g_k := by
      intro j k hjk t
      dsimp [g_k]
      by_cases htj : t ∈ E j
      · rw [Set.indicator_of_mem htj, Set.indicator_of_mem (hE_mono hjk htj)]
      · rw [Set.indicator_of_notMem htj]; exact bot_le
    have hg_sup : (fun t => ⨆ k : ℕ, g_k k t) =
        Set.indicator (Set.Ico (-1 : ℝ) 0) (fun x => ENNReal.ofReal (|x|⁻¹)) := by
      ext t
      by_cases ht : t ∈ Set.Ico (-1 : ℝ) 0
      · rw [Set.indicator_of_mem ht]
        have ht' : t ∈ ⋃ k : ℕ, E k := hE_union.symm ▸ ht
        obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp ht'
        refine le_antisymm (iSup_le fun k => ?_) (le_iSup_of_le k₀ ?_)
        · by_cases htk : t ∈ E k <;> simp [g_k, htk]
        · simp [g_k, hk₀]
      · rw [Set.indicator_of_notMem ht]
        have hnot : ∀ k, t ∉ E k := fun k htk => ht (hE_union ▸ Set.mem_iUnion.mpr ⟨k, htk⟩)
        simp [g_k, hnot]
    rw [← lintegral_indicator measurableSet_Ico, ← hg_sup, lintegral_iSup hg_meas hg_mono]
    refine iSup_le fun k => ?_
    dsimp [g_k]
    rw [lintegral_indicator measurableSet_Icc]
    have hε0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hε1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have h_int_k : IntegrableOn (fun t : ℝ => |t|⁻¹) (E k) μ := by
      have h_cont : ContinuousOn (fun t : ℝ => |t|⁻¹) (E k) :=
        (continuous_abs.continuousOn).inv₀ fun t ht =>
          abs_ne_zero.mpr (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hε0)).ne
      exact h_cont.integrableOn_compact isCompact_Icc
    have h_nn : ∀ᵐ t ∂(μ.restrict (E k)), 0 ≤ |t|⁻¹ :=
      Eventually.of_forall fun t => by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_k h_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have htb := h_trunc_bound (1 / ((k : ℝ) + 1)) hε0 hε1
    rw [le_div_iff₀ hq]
    linarith
  have h_integrable : IntegrableOn (fun t : ℝ => |t|⁻¹) (Set.Ico (-1 : ℝ) 0) μ := by
    have hm : Measurable (fun t : ℝ => |t|⁻¹) := by fun_prop
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h_eq : ∀ t : ℝ, ‖|t|⁻¹‖ₑ = ENNReal.ofReal (|t|⁻¹) := fun t =>
      Real.eNorm_eq_ofReal (by positivity)
    simp_rw [h_eq]
    exact lt_of_le_of_lt h_lintegral_bound ENNReal.ofReal_lt_top
  have h_final_bound : s + q * (∫ t in Set.Ico (-1 : ℝ) 0, |t|⁻¹ ∂μ) ≤ q * u / r := by
    have h_ofReal := ofReal_integral_eq_lintegral_ofReal h_integrable
      (Eventually.of_forall fun t => by positivity)
    rw [← h_ofReal] at h_lintegral_bound
    have h_qur : 0 ≤ (q * u / r - s) / q := by
      have h1 := h_trunc_bound 1 zero_lt_one le_rfl
      have hI1 : 0 ≤ ∫ t in Set.Icc (-1 : ℝ) (-1), |t|⁻¹ ∂μ :=
        setIntegral_nonneg measurableSet_Icc fun t _ => by positivity
      have : s ≤ q * u / r := by nlinarith
      exact div_nonneg (by linarith) hq.le
    have h_le := (ENNReal.ofReal_le_ofReal_iff h_qur).mp h_lintegral_bound
    have h_mul := (le_div_iff₀ hq).mp h_le
    linarith
  exact ⟨h_zero_atom, h_integrable, h_final_bound⟩

/-- **Complete Two-Class Classification of Pure-State Boundary Probability Measures**:
Every Borel probability measure `μ` supported on `[-1, 1]` satisfying the quantum decoherence
mixture inequality (`0 < s < 1`) belongs to one of two mutually exclusive classes:
- **Class I**: `μ((0, 1]) = 0` (`μ` is supported entirely on `[-1, 0]`);
- **Class II**: `μ` has a unique positive atom `u δ_r` on `(0, 1]` (`0 < r ≤ 1, 0 < u ≤ 1`),
  no atom at `0` (`μ({0}) = 0`), finite negative-side inverse moment, and satisfies
  `s + (1 - s) ∫_{[-1, 0)} |t|⁻¹ dμ(t) ≤ (1 - s) u / r`. -/
theorem pure_boundary_measure_two_class_classification
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hdec : SatisfiesDecoherenceBound μ s) :
    μ (Set.Ioc (0 : ℝ) 1) = 0 ∨
      ∃ r ∈ Set.Ioc (0 : ℝ) 1, ∃ u ∈ Set.Ioc (0 : ℝ) 1,
        μ.restrict (Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal u • Measure.dirac r ∧
        μ {0} = 0 ∧
        IntegrableOn (fun t : ℝ => |t|⁻¹) (Set.Ico (-1 : ℝ) 0) μ ∧
        s + (1 - s) * (∫ t in Set.Ico (-1 : ℝ) 0, |t|⁻¹ ∂μ) ≤ (1 - s) * u / r := by
  rcases positive_side_single_atom_rigidity hsupp hs0 hs1 hdec with
    h_c1 | ⟨r, ⟨hr, hr_pos, _, h_res⟩, _⟩
  · exact Or.inl h_c1
  · have hu_mem : (μ {r}).toReal ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨ENNReal.toReal_pos hr_pos.ne' (measure_ne_top μ {r}),
        ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using prob_le_one (μ := μ) (s := {r}))⟩
    have h_res' : μ.restrict (Set.Ioc (0 : ℝ) 1) =
        ENNReal.ofReal (μ {r}).toReal • Measure.dirac r := by
      rwa [ENNReal.ofReal_toReal (measure_ne_top μ {r})]
    obtain ⟨h0, hint, hbd⟩ :=
      positive_atom_zero_atomless_and_inverse_moment_bound hsupp hs0 hs1 hdec hr hu_mem h_res'
    exact Or.inr ⟨r, hr, (μ {r}).toReal, hu_mem, h_res', h0, hint, hbd⟩

/-! ## Part 3: True Operator Geometric Mean Rank-One Limit and Exact Two-Class Realization -/

private lemma hermitian_dotProduct_mulVec_eq_quadForm {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (v : Fin d → ℂ) :
    star v ⬝ᵥ (H *ᵥ v) = (quadForm v H : ℂ) := by
  have h_conj : star (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (H *ᵥ v) := by
    calc
      star (star v ⬝ᵥ (H *ᵥ v)) = star (H *ᵥ v) ⬝ᵥ v := by
        rw [star_dotProduct, star_star]
      _ = (star v ᵥ* Hᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (H *ᵥ v) := by
        rw [hH.eq, ← Matrix.dotProduct_mulVec]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp h_conj)

private lemma tendsto_matRpow_of_pos_of_posSemidef {α : Type*} {l : Filter α} {d : ℕ}
    {F : α → Matrix (Fin d) (Fin d) ℂ} {L : Matrix (Fin d) (Fin d) ℂ}
    (hF : ∀ᶠ x in l, (F x).PosSemidef) (hL : L.PosSemidef)
    (hlim : Tendsto F l (𝓝 L)) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x => matRpow (F x) p) l (𝓝 (matRpow L p)) := by
  have h_cont : ContinuousWithinAt (fun X : Matrix (Fin d) (Fin d) ℂ => matRpow X p)
      {X | 0 ≤ X} L :=
    (continuousOn_matRpow_of_pos hp).continuousWithinAt hL.nonneg
  have h_mem : ∀ᶠ x in l, F x ∈ {X : Matrix (Fin d) (Fin d) ℂ | 0 ≤ X} := by
    filter_upwards [hF] with x hx using hx.nonneg
  exact h_cont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim h_mem)

private lemma posSemidef_smul_pureProj {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (w : Fin d → ℂ) :
    ((c : ℂ) • pureProj w).PosSemidef := by
  have hc_c : (0 : ℂ) ≤ (c : ℂ) := RCLike.nonneg_iff.mpr ⟨by simpa using hc, by simp⟩
  exact (pureProj_posSemidef w).smul hc_c

lemma pureProj_smul_vec {d : ℕ} (a : ℝ) (v : Fin d → ℂ) :
    pureProj ((a : ℂ) • v) = ((a ^ 2 : ℝ) : ℂ) • pureProj v := by
  ext i j
  simp only [pureProj_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    RCLike.star_def, Complex.conj_ofReal]
  push_cast
  ring

lemma matRpow_smul_general_pureProj {d : ℕ} {w : Fin d → ℂ}
    {α : ℝ} (hα : 0 < α) (hw : star w ⬝ᵥ w = (α : ℂ))
    {c : ℝ} (hc : 0 ≤ c) {p : ℝ} (hp : 0 < p) :
    matRpow ((c : ℂ) • pureProj w) p = ((c ^ p * α ^ (p - 1) : ℝ) : ℂ) • pureProj w := by
  let u : Fin d → ℂ := ((1 / Real.sqrt α : ℝ) : ℂ) • w
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hu : IsUnitVec u := by
    unfold IsUnitVec
    simp only [u, star_smul, dotProduct_smul, smul_dotProduct, RCLike.star_def,
      Complex.conj_ofReal, hw, smul_eq_mul]
    have h1 : (1 / Real.sqrt α) * ((1 / Real.sqrt α) * α) = 1 := by
      have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
      field_simp [hsqrt_pos.ne']
      linarith
    exact_mod_cast h1
  have hw_eq : w = ((Real.sqrt α : ℝ) : ℂ) • u := by
    ext i
    simp only [u, Pi.smul_apply, smul_eq_mul]
    have : (Real.sqrt α : ℂ) * ((1 / Real.sqrt α : ℝ) : ℂ) = 1 := by
      push_cast
      field_simp [hsqrt_pos.ne']
    rw [← mul_assoc, this, one_mul]
  have hP_eq : pureProj w = (α : ℂ) • pureProj u := by
    conv_lhs => rw [hw_eq]
    rw [pureProj_smul_vec, Real.sq_sqrt hα.le]
  have hcP : (c : ℂ) • pureProj w = ((c * α : ℝ) : ℂ) • pureProj u := by
    rw [hP_eq, smul_smul]
    push_cast
    rfl
  rw [hcP, matRpow_smul_pureProj hu (mul_nonneg hc hα.le) hp, hP_eq, smul_smul]
  congr 1
  have h_pow : (c * α) ^ p = c ^ p * α ^ (p - 1) * α := by
    rw [Real.mul_rpow hc hα.le, mul_assoc]
    congr 1
    rw [← Real.rpow_add_one hα.ne' (p - 1)]
    ring_nf
  exact_mod_cast h_pow

/-- **General Rank-One Limit Theorem for the Weighted Operator Geometric Mean**:
If `A_ε ≻ 0` converges as `ε ↓ 0` to `c • v vᴴ` (`c > 0`, unit `v`), then for any `T ≻ 0` and
`θ ∈ [0, 1)`, `A_ε #_θ T → c^(1 - θ) (vᴴ T⁻¹ v)^(-θ) • v vᴴ`. -/
theorem tendsto_opGeomMean_rankOne {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : T.PosDef)
    {θ : ℝ} (_hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {c : ℝ} (hc : 0 < c)
    {A : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hA_pos : ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ), (A ε).PosDef)
    (hA_lim : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 ((c : ℂ) • pureProj v))) :
    Tendsto (fun ε => opGeomMean (A ε) T θ) (𝓝[>] (0 : ℝ))
      (𝓝 (((c ^ (1 - θ) * (quadForm v T⁻¹) ^ (-θ) : ℝ) : ℂ) • pureProj v)) := by
  let Th := matRpow T (1 / 2)
  let Tnh := matRpow T (-(1 / 2))
  have hTh : Th.PosDef := matRpow_posDef hT (1 / 2)
  have hTnh : Tnh.PosDef := matRpow_posDef hT (-(1 / 2))
  let w : Fin d → ℂ := Tnh *ᵥ v
  let α : ℝ := quadForm v T⁻¹
  have hα_pos : 0 < α := quadForm_pos_of_posDef hv hT.inv
  have hw_dot : star w ⬝ᵥ w = (α : ℂ) := by
    calc
      star (Tnh *ᵥ v) ⬝ᵥ (Tnh *ᵥ v)
          = (star v ᵥ* Tnhᴴ) ⬝ᵥ (Tnh *ᵥ v) := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Tnhᴴ *ᵥ (Tnh *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star v ⬝ᵥ ((Tnh * Tnh) *ᵥ v) := by
            rw [hTnh.isHermitian.eq, Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ (T⁻¹ *ᵥ v) := by
            simp only [Tnh, ← matRpow_add hT, (by ring : -(1 / 2 : ℝ) + -(1 / 2) = -1),
              matRpow_neg_one hT]
      _ = (α : ℂ) := hermitian_dotProduct_mulVec_eq_quadForm hT.inv.isHermitian v
  have h_inner_lim :
      Tendsto (fun ε => Tnh * A ε * Tnh) (𝓝[>] (0 : ℝ)) (𝓝 ((c : ℂ) • pureProj w)) := by
    have h_target : Tnh * ((c : ℂ) • pureProj v) * Tnh = (c : ℂ) • pureProj w := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      simpa [w, hTnh.isHermitian.eq] using matrix_mul_pureProj_mul Tnh v
    rw [← h_target]
    exact (hA_lim.const_mul Tnh).mul_const Tnh
  have hp_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  have h_psd : ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ), (Tnh * A ε * Tnh).PosSemidef := by
    filter_upwards [hA_pos] with ε hε
    exact (posDef_sandwich hTnh.isHermitian hTnh.isUnit hε).posSemidef
  have h_rpow_lim := tendsto_matRpow_of_pos_of_posSemidef h_psd
    (posSemidef_smul_pureProj hc.le w) h_inner_lim hp_pos
  have h_outer_lim :
      Tendsto (fun ε => Th * matRpow (Tnh * A ε * Tnh) (1 - θ) * Th) (𝓝[>] (0 : ℝ))
        (𝓝 (Th * matRpow ((c : ℂ) • pureProj w) (1 - θ) * Th)) :=
    (h_rpow_lim.const_mul Th).mul_const Th
  have h_eval_target :
      Th * matRpow ((c : ℂ) • pureProj w) (1 - θ) * Th =
        ((c ^ (1 - θ) * α ^ (-θ) : ℝ) : ℂ) • pureProj v := by
    rw [matRpow_smul_general_pureProj hα_pos hw_dot hc.le hp_pos]
    have hexp : (1 - θ) - 1 = -θ := by ring
    rw [hexp, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have h1 : Th * pureProj w * Th = pureProj (Th *ᵥ w) := by
      simpa [hTh.isHermitian.eq] using matrix_mul_pureProj_mul Th w
    rw [h1]
    have hThw : Th *ᵥ w = v := by
      simp only [w, Matrix.mulVec_mulVec, Th, Tnh, matRpow_mul_neg_self hT (1 / 2),
        Matrix.one_mulVec]
    rw [hThw]
  rw [← h_eval_target]
  refine h_outer_lim.congr' ?_
  filter_upwards [hA_pos] with ε hε
  rw [opGeomMean_symm hε hT θ]
  rfl

private lemma tendsto_pureProj_reg_nhdsGT {d : ℕ} (v : Fin d → ℂ) :
    (∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ),
      (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef) ∧
    Tendsto (fun ε : ℝ => pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (pureProj v)) := by
  constructor
  · rw [eventually_nhdsWithin_iff]
    exact Eventually.of_forall fun (ε : ℝ) (hε : 0 < ε) => pureProj_add_smul_one_posDef v hε
  · have hc : Continuous (fun ε : ℝ =>
        pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    have h0 : Tendsto (fun ε : ℝ => pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
        (𝓝 (0 : ℝ)) (𝓝 (pureProj v + ((0 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) :=
      hc.tendsto (0 : ℝ)
    have heq : pureProj v + ((0 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = pureProj v := by
      simp
    rw [heq] at h0
    exact h0.mono_left nhdsWithin_le_nhds

/-- **Rank-One Pure-State Regularized Limit of the Weighted Operator Geometric Mean**:
For any unit vector `v`, `T ≻ 0`, and `θ ∈ (0, 1)`, as `ε ↓ 0`,
`((v vᴴ + ε I) #_θ T) → (vᴴ T⁻¹ v)^(-θ) v vᴴ`. -/
theorem tendsto_opGeomMean_pureProj_reg {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : T.PosDef)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun ε : ℝ => opGeomMean (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) T θ)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((((quadForm v T⁻¹) ^ (-θ) : ℝ) : ℂ) • pureProj v)) := by
  obtain ⟨h_pos, h_lim0⟩ := tendsto_pureProj_reg_nhdsGT v
  have h_lim : Tendsto (fun ε : ℝ => pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (((1 : ℝ) : ℂ) • pureProj v)) := by
    rwa [Complex.ofReal_one, one_smul]
  have h := tendsto_opGeomMean_rankOne hv hT hθ.1.le hθ.2 zero_lt_one h_pos h_lim
  rwa [Real.one_rpow, one_mul] at h

/-! ### Sequential Iterated Operator Geometric Mean Tree and Exact Two-Class Realizations -/

/-- Partial inverse-moment weight `W_r = s + (1 - s) ∑_{j < r} m_j / a_j` up to step `r ≤ k`. -/
def negTreeWeight {k : ℕ} (s : ℝ) (a m : Fin k → ℝ) (r : ℕ) : ℝ :=
  s + (1 - s) * ∑ j : Fin k, if (j : ℕ) < r then m j / a j else 0

lemma negTreeWeight_zero {k : ℕ} (s : ℝ) (a m : Fin k → ℝ) :
    negTreeWeight s a m 0 = s := by
  simp [negTreeWeight]

lemma negTreeWeight_succ {k : ℕ} (s : ℝ) (a m : Fin k → ℝ) {r : ℕ} (hr : r < k) :
    negTreeWeight s a m (r + 1) =
      negTreeWeight s a m r + (1 - s) * (m ⟨r, hr⟩ / a ⟨r, hr⟩) := by
  unfold negTreeWeight
  rw [add_assoc]
  congr 1
  rw [← mul_add]
  congr 1
  have h_split : (∑ j : Fin k, if (j : ℕ) < r + 1 then m j / a j else 0) =
      (∑ j : Fin k, if (j : ℕ) < r then m j / a j else 0) +
      (∑ j : Fin k, if (j : ℕ) = r then m j / a j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : (j : ℕ) < r
    · have h1 : (j : ℕ) < r + 1 := Nat.lt_succ_of_lt hlt
      have h2 : (j : ℕ) ≠ r := ne_of_lt hlt
      simp [hlt, h1, h2]
    · by_cases heq : (j : ℕ) = r
      · simp [heq]
      · have h1 : ¬ (j : ℕ) < r + 1 := by omega
        simp [hlt, heq, h1]
  rw [h_split]
  congr 1
  have h_single : (∑ j : Fin k, if (j : ℕ) = r then m j / a j else 0) =
      ∑ j : Fin k, if j = ⟨r, hr⟩ then m j / a j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.ext_iff]
  rw [h_single, Finset.sum_ite_eq' Finset.univ (⟨r, hr⟩ : Fin k) (fun j : Fin k => m j / a j)]
  simp

lemma negTreeWeight_full {k : ℕ} (s : ℝ) (a m : Fin k → ℝ) :
    negTreeWeight s a m k = s + (1 - s) * ∑ j : Fin k, m j / a j := by
  unfold negTreeWeight
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [j.isLt]

lemma negTreeWeight_pos {k : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {a m : Fin k → ℝ} (ha : ∀ j, 0 < a j) (hm : ∀ j, 0 ≤ m j) (r : ℕ) :
    0 < negTreeWeight s a m r := by
  unfold negTreeWeight
  refine add_pos_of_pos_of_nonneg hs0 (mul_nonneg (sub_pos.mpr hs1).le ?_)
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact div_nonneg (hm j) (ha j).le
  · exact le_rfl

/-- Iterated operator geometric mean prefix `M_r(P, Q)` (`0 ≤ r ≤ k`), sequentially mixing
`Q^(a_j)` into `P` with leaf weights proportional to `s` and `(1 - s) m_j / a_j`. -/
def iterOpGeomMeanAux {d k : ℕ} (s : ℝ) (a m : Fin k → ℝ)
    (P Q : Matrix (Fin d) (Fin d) ℂ) : (r : ℕ) → r ≤ k → Matrix (Fin d) (Fin d) ℂ
  | 0, _ => P
  | r + 1, hr =>
      let prev := iterOpGeomMeanAux s a m P Q r (Nat.le_of_succ_le hr)
      let idx : Fin k := ⟨r, hr⟩
      let θ_r := ((1 - s) * (m idx / a idx)) / negTreeWeight s a m (r + 1)
      opGeomMean prev (matRpow Q (a idx)) θ_r

/-- Full iterated operator geometric mean `M(P, Q)` for `k` negative atoms `(-a_j, m_j)`. -/
def iterOpGeomMean {d k : ℕ} (s : ℝ) (a m : Fin k → ℝ)
    (P Q : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  iterOpGeomMeanAux s a m P Q k le_rfl

lemma iterOpGeomMeanAux_posDef {d k : ℕ} (s : ℝ) (a m : Fin k → ℝ)
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    ∀ (r : ℕ) (hr : r ≤ k), (iterOpGeomMeanAux s a m P Q r hr).PosDef
  | 0, _ => hP
  | r + 1, hr =>
      opGeomMean_posDef (iterOpGeomMeanAux_posDef s a m hP hQ r (Nat.le_of_succ_le hr))
        (matRpow_posDef hQ _) _

lemma iterOpGeomMean_posDef {d k : ℕ} (s : ℝ) (a m : Fin k → ℝ)
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    (iterOpGeomMean s a m P Q).PosDef :=
  iterOpGeomMeanAux_posDef s a m hP hQ k le_rfl

/-- Scalar prefactor `c_r` of `v vᴴ` in the pure-state limit of `iterOpGeomMeanAux`. -/
def iterLimitCoeff {d k : ℕ} (s : ℝ) (a m : Fin k → ℝ)
    (v : Fin d → ℂ) (Q : Matrix (Fin d) (Fin d) ℂ) (r : ℕ) : ℝ :=
  ∏ j : Fin k,
    if (j : ℕ) < r then
      (quadForm v (matRpow Q (-(a j)))) ^
        (-(((1 - s) * (m j / a j)) / negTreeWeight s a m r))
    else 1

lemma iterLimitCoeff_pos {d k : ℕ} (s : ℝ) (a m : Fin k → ℝ)
    {v : Fin d → ℂ} (hv : IsUnitVec v)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q.PosDef) (r : ℕ) :
    0 < iterLimitCoeff s a m v Q r := by
  unfold iterLimitCoeff
  refine Finset.prod_pos fun j _ => ?_
  split_ifs
  · exact Real.rpow_pos_of_pos (quadForm_pos_of_posDef hv (matRpow_posDef hQ _)) _
  · exact zero_lt_one

lemma iterLimitCoeff_full {d k : ℕ} (s : ℝ) (a m : Fin k → ℝ)
    (v : Fin d → ℂ) (Q : Matrix (Fin d) (Fin d) ℂ) :
    iterLimitCoeff s a m v Q k =
      ∏ j : Fin k,
        (quadForm v (matRpow Q (-(a j)))) ^
          (-(((1 - s) * (m j / a j)) / (s + (1 - s) * ∑ i : Fin k, m i / a i))) := by
  unfold iterLimitCoeff
  rw [negTreeWeight_full]
  refine Finset.prod_congr rfl fun j _ => by simp [j.isLt]

private lemma finset_prod_rpow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (p : ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma tendsto_iterOpGeomMeanAux_pureProj {d k : ℕ}
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {a m : Fin k → ℝ} (ha : ∀ j, 0 < a j) (hm : ∀ j, 0 ≤ m j)
    {v : Fin d → ℂ} (hv : IsUnitVec v)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q.PosDef) :
    ∀ (r : ℕ) (hr : r ≤ k),
      Tendsto (fun ε : ℝ =>
        iterOpGeomMeanAux s a m (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Q r hr)
        (𝓝[>] (0 : ℝ))
        (𝓝 (((iterLimitCoeff s a m v Q r : ℝ) : ℂ) • pureProj v))
  | 0, _ => by
      have h_prod : iterLimitCoeff s a m v Q 0 = 1 := by
        simp [iterLimitCoeff]
      rw [h_prod, Complex.ofReal_one, one_smul]
      exact (tendsto_pureProj_reg_nhdsGT v).2
  | r + 1, hr => by
      have hr_le : r ≤ k := Nat.le_of_succ_le hr
      have h_ih := tendsto_iterOpGeomMeanAux_pureProj hs0 hs1 ha hm hv hQ r hr_le
      let idx : Fin k := ⟨r, hr⟩
      let W_r := negTreeWeight s a m r
      let W_next := negTreeWeight s a m (r + 1)
      have hWr_pos : 0 < W_r := negTreeWeight_pos hs0 hs1 ha hm r
      have hWnext_pos : 0 < W_next := negTreeWeight_pos hs0 hs1 ha hm (r + 1)
      have hW_step : W_next = W_r + (1 - s) * (m idx / a idx) :=
        negTreeWeight_succ s a m hr
      let θ_r := ((1 - s) * (m idx / a idx)) / W_next
      have hθ0 : 0 ≤ θ_r :=
        div_nonneg (mul_nonneg (sub_pos.mpr hs1).le (div_nonneg (hm idx) (ha idx).le))
          hWnext_pos.le
      have hθ1 : θ_r < 1 := by
        dsimp [θ_r]
        rw [div_lt_one hWnext_pos, hW_step]
        linarith
      have h1mθ : 1 - θ_r = W_r / W_next := by
        dsimp [θ_r]
        field_simp [hWnext_pos.ne']
        rw [hW_step]
        ring
      have hc_r_pos : 0 < iterLimitCoeff s a m v Q r :=
        iterLimitCoeff_pos s a m hv hQ r
      have h_prev_pos : ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ),
          (iterOpGeomMeanAux s a m
            (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Q r hr_le).PosDef := by
        rw [eventually_nhdsWithin_iff]
        exact Eventually.of_forall fun (ε : ℝ) (hε : 0 < ε) =>
          iterOpGeomMeanAux_posDef s a m (pureProj_add_smul_one_posDef v hε) hQ r hr_le
      have h_step := tendsto_opGeomMean_rankOne hv (matRpow_posDef hQ (a idx))
        hθ0 hθ1 hc_r_pos h_prev_pos h_ih
      have h_inv_Qa : (matRpow Q (a idx))⁻¹ = matRpow Q (-(a idx)) :=
        (matRpow_neg_eq_inv hQ (a idx)).symm
      have h_coeff : (iterLimitCoeff s a m v Q r) ^ (1 - θ_r) *
          (quadForm v (matRpow Q (a idx))⁻¹) ^ (-θ_r) =
          iterLimitCoeff s a m v Q (r + 1) := by
        rw [h_inv_Qa, h1mθ]
        have h_pow_prod : (iterLimitCoeff s a m v Q r) ^ (W_r / W_next) =
            ∏ j : Fin k,
              if (j : ℕ) < r then
                (quadForm v (matRpow Q (-(a j)))) ^ (-(((1 - s) * (m j / a j)) / W_next))
              else 1 := by
          unfold iterLimitCoeff
          rw [finset_prod_rpow _ _ _ fun j _ => by
            split_ifs
            · exact (Real.rpow_pos_of_pos (quadForm_pos_of_posDef hv (matRpow_posDef hQ _)) _).le
            · exact zero_le_one]
          refine Finset.prod_congr rfl fun j _ => ?_
          split_ifs with hlt
          · rw [← Real.rpow_mul (quadForm_pos_of_posDef hv (matRpow_posDef hQ _)).le]
            congr 1
            change -((1 - s) * (m j / a j) / W_r) * (W_r / W_next) =
              -((1 - s) * (m j / a j) / W_next)
            field_simp [hWr_pos.ne', hWnext_pos.ne']
          · exact Real.one_rpow _
        rw [h_pow_prod]
        unfold iterLimitCoeff
        change (∏ j : Fin k,
            if (j : ℕ) < r then
              (quadForm v (matRpow Q (-(a j)))) ^ (-(((1 - s) * (m j / a j)) / W_next))
            else 1) *
            (quadForm v (matRpow Q (-(a idx)))) ^ (-θ_r) =
          ∏ j : Fin k,
            if (j : ℕ) < r + 1 then
              (quadForm v (matRpow Q (-(a j)))) ^ (-(((1 - s) * (m j / a j)) / W_next))
            else 1
        have h_prod_split : (∏ j : Fin k,
            if (j : ℕ) < r + 1 then
              (quadForm v (matRpow Q (-(a j)))) ^ (-(((1 - s) * (m j / a j)) / W_next))
            else 1) =
            (∏ j : Fin k,
              if (j : ℕ) < r then
                (quadForm v (matRpow Q (-(a j)))) ^ (-(((1 - s) * (m j / a j)) / W_next))
              else 1) *
            (∏ j : Fin k,
              if j = idx then
                (quadForm v (matRpow Q (-(a j)))) ^ (-(((1 - s) * (m j / a j)) / W_next))
              else 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hlt : (j : ℕ) < r
          · have h1 : (j : ℕ) < r + 1 := Nat.lt_succ_of_lt hlt
            have h2 : j ≠ idx := fun h => by rw [h] at hlt; exact Nat.lt_irrefl r hlt
            simp [hlt, h1, h2]
          · by_cases heq : j = idx
            · subst heq; simp [idx]
            · have hne_val : (j : ℕ) ≠ r := fun h => heq (Fin.ext h)
              have h1 : ¬ (j : ℕ) < r + 1 := by omega
              simp [hlt, heq, h1]
        rw [h_prod_split, Finset.prod_ite_eq' Finset.univ idx
          (fun j : Fin k =>
            (quadForm v (matRpow Q (-(a j)))) ^ (-(((1 - s) * (m j / a j)) / W_next)))]
        simp [θ_r]
      rw [← h_coeff]
      exact h_step

/-- **Class I Sandwiched-Trace / Geometric-Mean Realization Functional**:
For `k` negative atoms `(-a_j, m_j)` (`0 < a_j ≤ 1`), with `b = s + (1 - s) ∑ m_j / a_j`,
`ϕ₁(P, Q) = Tr(M(P, Q)^b)`. -/
def classOneFunctional {d k : ℕ} (s : ℝ) (a m : Fin k → ℝ)
    (P Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  realTrace (matRpow (iterOpGeomMean s a m P Q) (s + (1 - s) * ∑ j : Fin k, m j / a j))

/-- **Exact Realization Theorem for Class I Finite Negative Atomic Measures**:
On arbitrary dimension `d`, `classOneFunctional s a m P Q` converges along the pure-state
regularization `P_ε = v vᴴ + ε I` (`ε ↓ 0`) for every unit vector `v` and `Q ≻ 0` to a positive
limit `ϕ_lim` satisfying
`log ϕ_lim = (1 - s) ∑_j m_j K_{-a_j}(v, Q)`. -/
theorem classOne_finite_atomic_realization {d k : ℕ}
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {a m : Fin k → ℝ} (ha : ∀ j, 0 < a j) (hm : ∀ j, 0 ≤ m j)
    {v : Fin d → ℂ} (hv : IsUnitVec v)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q.PosDef) :
    ∃ ϕ_lim : ℝ, 0 < ϕ_lim ∧
      Tendsto (fun ε : ℝ =>
        classOneFunctional s a m (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Q)
        (𝓝[>] (0 : ℝ)) (𝓝 ϕ_lim) ∧
      Real.log ϕ_lim = (1 - s) * ∑ j : Fin k, m j * boundaryKernel (-(a j)) v Q := by
  let b := s + (1 - s) * ∑ j : Fin k, m j / a j
  have hb_eq : negTreeWeight s a m k = b := negTreeWeight_full s a m
  have hb_pos : 0 < b := hb_eq ▸ negTreeWeight_pos hs0 hs1 ha hm k
  let c_k := iterLimitCoeff s a m v Q k
  have hc_k_pos : 0 < c_k := iterLimitCoeff_pos s a m hv hQ k
  have hM_lim : Tendsto (fun ε : ℝ =>
      iterOpGeomMean s a m (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Q)
      (𝓝[>] (0 : ℝ)) (𝓝 ((c_k : ℂ) • pureProj v)) :=
    tendsto_iterOpGeomMeanAux_pureProj hs0 hs1 ha hm hv hQ k le_rfl
  have hM_psd : ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ),
      (iterOpGeomMean s a m
        (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Q).PosSemidef := by
    rw [eventually_nhdsWithin_iff]
    exact Eventually.of_forall fun (ε : ℝ) (hε : 0 < ε) =>
      (iterOpGeomMean_posDef s a m (pureProj_add_smul_one_posDef v hε) hQ).posSemidef
  have h_rpow_lim := tendsto_matRpow_of_pos_of_posSemidef hM_psd
    (posSemidef_smul_pureProj hc_k_pos.le v) hM_lim hb_pos
  have h_trace_cont : Continuous (realTrace (d := d)) := by
    unfold realTrace Matrix.trace Matrix.diag
    fun_prop
  have h_val_lim : Tendsto (fun ε : ℝ =>
      classOneFunctional s a m (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Q)
      (𝓝[>] (0 : ℝ)) (𝓝 (realTrace (matRpow ((c_k : ℂ) • pureProj v) b))) :=
    h_trace_cont.continuousAt.tendsto.comp h_rpow_lim
  have h_target : realTrace (matRpow ((c_k : ℂ) • pureProj v) b) = c_k ^ b := by
    rw [matRpow_smul_pureProj hv hc_k_pos.le hb_pos]
    unfold realTrace
    rw [Matrix.trace_smul, pureProj_trace, hv, smul_eq_mul, mul_one, Complex.ofReal_re]
  rw [h_target] at h_val_lim
  refine ⟨c_k ^ b, Real.rpow_pos_of_pos hc_k_pos b, h_val_lim, ?_⟩
  rw [Real.log_rpow hc_k_pos]
  dsimp [c_k]
  rw [iterLimitCoeff_full]
  change b * Real.log (∏ j : Fin k,
      (quadForm v (matRpow Q (-(a j)))) ^ (-(((1 - s) * (m j / a j)) / b))) = _
  rw [Real.log_prod (fun j _ =>
      (Real.rpow_pos_of_pos (quadForm_pos_of_posDef hv (matRpow_posDef hQ _)) _).ne'),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h_qpos := quadForm_pos_of_posDef hv (matRpow_posDef hQ (-(a j)))
  rw [Real.log_rpow h_qpos, boundaryKernel_of_ne_zero (neg_ne_zero.mpr (ha j).ne')]
  field_simp [hb_pos.ne', (ha j).ne']

/-- **Class II Iterated Geometric-Mean Plus Sandwiched-Trace Realization Functional**:
For `k` negative atoms `(-a_j, m_j)` (`0 < a_j ≤ 1`) and one positive atom `(r, u)` (`0 < r ≤ 1`,
`u > 0`, `(1 - s) u / r ≥ b := s + (1 - s) ∑ m_j / a_j`), set
`h = 1 / (b + (1 - s) u)`, `λ = h b`, `z = h (1 - s) u / r`, and define
`ϕ₂(P, Q) = Tr((Q^((1 - λ)/(2z)) M(P, Q)^(λ/z) Q^((1 - λ)/(2z)))^(z/h))`. -/
def classTwoFunctional {d k : ℕ} (s : ℝ) (a m : Fin k → ℝ) (u r : ℝ)
    (P Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  let q := 1 - s
  let b := s + q * ∑ j : Fin k, m j / a j
  let h := 1 / (b + q * u)
  let lam := h * b
  let z := h * q * u / r
  realTrace (matRpow
    (matRpow Q ((1 - lam) / (2 * z)) *
      matRpow (iterOpGeomMean s a m P Q) (lam / z) *
      matRpow Q ((1 - lam) / (2 * z)))
    (z / h))

/-- **Exact Realization Theorem for Class II Finite Negative-Plus-Single-Positive Atomic Measures**:
Whenever `(1 - s) u / r ≥ b = s + (1 - s) ∑ m_j / a_j` (`0 < r ≤ 1`, `u > 0`), the parameters
satisfy `max(λ, 1 - λ) ≤ z`, and along `P_ε = v vᴴ + ε I` (`ε ↓ 0`) the functional
`classTwoFunctional s a m u r P_ε Q` converges for every dimension `d`, unit vector `v`, and `Q ≻ 0`
to a strictly positive limit `ϕ_lim` satisfying
`log ϕ_lim = (1 - s) (∑_j m_j K_{-a_j}(v, Q) + u K_r(v, Q))`. -/
theorem classTwo_finite_atomic_realization {d k : ℕ}
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {a m : Fin k → ℝ} (ha : ∀ j, 0 < a j) (hm : ∀ j, 0 ≤ m j)
    {u r : ℝ} (hu : 0 < u) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (h_inv_mom : s + (1 - s) * (∑ j : Fin k, m j / a j) ≤ (1 - s) * u / r)
    {v : Fin d → ℂ} (hv : IsUnitVec v)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q.PosDef) :
    let q := 1 - s
    let b := s + q * ∑ j : Fin k, m j / a j
    let h := 1 / (b + q * u)
    let lam := h * b
    let z := h * q * u / r
    max lam (1 - lam) ≤ z ∧
      ∃ ϕ_lim : ℝ, 0 < ϕ_lim ∧
        Tendsto (fun ε : ℝ =>
          classTwoFunctional s a m u r
            (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Q)
          (𝓝[>] (0 : ℝ)) (𝓝 ϕ_lim) ∧
        Real.log ϕ_lim =
          q * ((∑ j : Fin k, m j * boundaryKernel (-(a j)) v Q) + u * boundaryKernel r v Q) := by
  intro q b h lam z
  have hq : 0 < q := sub_pos.mpr hs1
  have hb_eq : negTreeWeight s a m k = b := negTreeWeight_full s a m
  have hb_pos : 0 < b := hb_eq ▸ negTreeWeight_pos hs0 hs1 ha hm k
  have hbqu_pos : 0 < b + q * u := add_pos hb_pos (mul_pos hq hu)
  have hh_pos : 0 < h := one_div_pos.mpr hbqu_pos
  have hz_pos : 0 < z := div_pos (mul_pos (mul_pos hh_pos hq) hu) hr0
  have h_one_sub_lam : 1 - lam = h * q * u := by
    dsimp [lam, h]
    field_simp [hbqu_pos.ne']
    ring
  have h_z_ge : max lam (1 - lam) ≤ z := by
    rw [max_le_iff]
    constructor
    · dsimp [lam, z]
      have : b ≤ q * u / r := h_inv_mom
      calc
        h * b ≤ h * (q * u / r) := mul_le_mul_of_nonneg_left this hh_pos.le
        _ = h * q * u / r := by ring
    · rw [h_one_sub_lam]
      dsimp [z]
      exact le_div_self (mul_pos (mul_pos hh_pos hq) hu).le hr0 hr1
  refine ⟨h_z_ge, ?_⟩
  have h_lam_z_pos : 0 < lam / z := div_pos (mul_pos hh_pos hb_pos) hz_pos
  have h_zh_pos : 0 < z / h := div_pos hz_pos hh_pos
  have h_exp_Q : (1 - lam) / (2 * z) = r / 2 := by
    rw [h_one_sub_lam]
    dsimp [z]
    field_simp [hh_pos.ne', hq.ne', hu.ne', hr0.ne']
  have h_zh_eq : z / h = q * u / r := by
    dsimp [z]
    field_simp [hh_pos.ne', hr0.ne']
  have h_lamh_eq : (lam / z) * (z / h) = b := by
    dsimp [lam]
    field_simp [hz_pos.ne', hh_pos.ne']
  let c_k := iterLimitCoeff s a m v Q k
  have hc_k_pos : 0 < c_k := iterLimitCoeff_pos s a m hv hQ k
  have hM_lim : Tendsto (fun ε : ℝ =>
      iterOpGeomMean s a m (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Q)
      (𝓝[>] (0 : ℝ)) (𝓝 ((c_k : ℂ) • pureProj v)) :=
    tendsto_iterOpGeomMeanAux_pureProj hs0 hs1 ha hm hv hQ k le_rfl
  have hM_psd : ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ),
      (iterOpGeomMean s a m
        (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Q).PosSemidef := by
    rw [eventually_nhdsWithin_iff]
    exact Eventually.of_forall fun (ε : ℝ) (hε : 0 < ε) =>
      (iterOpGeomMean_posDef s a m (pureProj_add_smul_one_posDef v hε) hQ).posSemidef
  have h_rpow1_lim : Tendsto (fun ε : ℝ =>
      matRpow (iterOpGeomMean s a m
        (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Q) (lam / z))
      (𝓝[>] (0 : ℝ)) (𝓝 (((c_k ^ (lam / z) : ℝ) : ℂ) • pureProj v)) := by
    have h1 := tendsto_matRpow_of_pos_of_posSemidef hM_psd
      (posSemidef_smul_pureProj hc_k_pos.le v) hM_lim h_lam_z_pos
    rwa [matRpow_smul_pureProj hv hc_k_pos.le h_lam_z_pos] at h1
  let Q_half := matRpow Q ((1 - lam) / (2 * z))
  have hQ_half : Q_half.PosDef := matRpow_posDef hQ _
  let w : Fin d → ℂ := Q_half *ᵥ v
  let α : ℝ := quadForm v (matRpow Q r)
  have hα_pos : 0 < α := quadForm_pos_of_posDef hv (matRpow_posDef hQ r)
  have hw_dot : star w ⬝ᵥ w = (α : ℂ) := by
    calc
      star (Q_half *ᵥ v) ⬝ᵥ (Q_half *ᵥ v)
          = (star v ᵥ* Q_halfᴴ) ⬝ᵥ (Q_half *ᵥ v) := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Q_halfᴴ *ᵥ (Q_half *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star v ⬝ᵥ ((Q_half * Q_half) *ᵥ v) := by
            rw [hQ_half.isHermitian.eq, Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ (matRpow Q r *ᵥ v) := by
            simp only [Q_half, h_exp_Q, ← matRpow_add hQ, (by ring : r / 2 + r / 2 = r)]
      _ = (α : ℂ) := hermitian_dotProduct_mulVec_eq_quadForm
            (matRpow_isHermitian hQ.posSemidef r) v
  have h_sand_lim : Tendsto (fun ε : ℝ =>
      Q_half * matRpow (iterOpGeomMean s a m
        (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Q) (lam / z) * Q_half)
      (𝓝[>] (0 : ℝ)) (𝓝 (((c_k ^ (lam / z) : ℝ) : ℂ) • pureProj w)) := by
    have h_target : Q_half * (((c_k ^ (lam / z) : ℝ) : ℂ) • pureProj v) * Q_half =
        ((c_k ^ (lam / z) : ℝ) : ℂ) • pureProj w := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      simpa [w, hQ_half.isHermitian.eq] using matrix_mul_pureProj_mul Q_half v
    rw [← h_target]
    exact (h_rpow1_lim.const_mul Q_half).mul_const Q_half
  have h_sand_psd : ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ),
      (Q_half * matRpow (iterOpGeomMean s a m
        (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Q) (lam / z) * Q_half).PosSemidef := by
    rw [eventually_nhdsWithin_iff]
    exact Eventually.of_forall fun (ε : ℝ) (hε : 0 < ε) => by
      have hM := iterOpGeomMean_posDef s a m (pureProj_add_smul_one_posDef v hε) hQ
      exact (posDef_sandwich hQ_half.isHermitian hQ_half.isUnit
        (matRpow_posDef hM (lam / z))).posSemidef
  have hc_pow_pos : 0 < c_k ^ (lam / z) := Real.rpow_pos_of_pos hc_k_pos _
  have h_rpow2_lim := tendsto_matRpow_of_pos_of_posSemidef h_sand_psd
    (posSemidef_smul_pureProj hc_pow_pos.le w) h_sand_lim h_zh_pos
  have h_trace_cont : Continuous (realTrace (d := d)) := by
    unfold realTrace Matrix.trace Matrix.diag
    fun_prop
  have h_val_lim : Tendsto (fun ε : ℝ =>
      classTwoFunctional s a m u r
        (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Q)
      (𝓝[>] (0 : ℝ))
      (𝓝 (realTrace (matRpow (((c_k ^ (lam / z) : ℝ) : ℂ) • pureProj w) (z / h)))) :=
    h_trace_cont.continuousAt.tendsto.comp h_rpow2_lim
  have h_eval : realTrace (matRpow (((c_k ^ (lam / z) : ℝ) : ℂ) • pureProj w) (z / h)) =
      c_k ^ b * α ^ (q * u / r) := by
    rw [matRpow_smul_general_pureProj hα_pos hw_dot hc_pow_pos.le h_zh_pos]
    unfold realTrace
    rw [Matrix.trace_smul, pureProj_trace, hw_dot, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re, ← Real.rpow_mul hc_k_pos.le, h_lamh_eq, h_zh_eq, mul_assoc]
    congr 1
    rw [← Real.rpow_add_one hα_pos.ne' (q * u / r - 1)]
    ring_nf
  rw [h_eval] at h_val_lim
  let ϕ_lim := c_k ^ b * α ^ (q * u / r)
  have hϕ_pos : 0 < ϕ_lim :=
    mul_pos (Real.rpow_pos_of_pos hc_k_pos b) (Real.rpow_pos_of_pos hα_pos _)
  refine ⟨ϕ_lim, hϕ_pos, h_val_lim, ?_⟩
  dsimp [ϕ_lim]
  rw [Real.log_mul (Real.rpow_pos_of_pos hc_k_pos b).ne' (Real.rpow_pos_of_pos hα_pos _).ne',
    Real.log_rpow hc_k_pos, Real.log_rpow hα_pos, mul_add]
  congr 1
  · dsimp [c_k]
    rw [iterLimitCoeff_full]
    change b * Real.log (∏ j : Fin k,
        (quadForm v (matRpow Q (-(a j)))) ^ (-(((1 - s) * (m j / a j)) / b))) = _
    rw [Real.log_prod (fun j _ =>
        (Real.rpow_pos_of_pos (quadForm_pos_of_posDef hv (matRpow_posDef hQ _)) _).ne'),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_qpos := quadForm_pos_of_posDef hv (matRpow_posDef hQ (-(a j)))
    rw [Real.log_rpow h_qpos, boundaryKernel_of_ne_zero (neg_ne_zero.mpr (ha j).ne')]
    dsimp [q]
    field_simp [hb_pos.ne', (ha j).ne']
  · rw [boundaryKernel_of_ne_zero hr0.ne']
    dsimp [α]
    field_simp [hr0.ne']

end PureBoundaryPower

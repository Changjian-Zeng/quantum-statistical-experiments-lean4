module

public import QuantumCritical.MatrixCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# FMVW (2025) Composite Quantum Hypothesis Testing Bounds on Four Rational Qubits (`FMVWBounds.lean`)

This module formalizes the matrix-level evaluation of the published direct-exponent bound (X.168)
and strong-converse bound (X.169) of Fawzi–Mosonyi–Verhagen–Wilde (`arXiv:2503.13379` §X) on the
explicit four rational full-rank Pauli qubit states:
* Null states: `ρ₁ = (I - Y/2)/2`, `ρ₂ = (I - 2Y/3)/2` (commuting, `[ρ₁, ρ₂] = 0`);
* Alternative states: `P = (I + Z/20)/2`, `Q = (I + X/20)/2` (genuinely non-commuting, `[P, Q] ≠ 0`);
* Closed rational Type-II error-exponent interval: `r ∈ [132014 / 1000000, 132023 / 1000000]`.

Using the spectral operator geometric mean `A #_t B = geomMean A B hA hB t` from `MatrixCalculus`,
elementary Mean-Value-Theorem rational log-series enclosures (`0.132063601 < d₀ < 0.132063602`),
and the general finite-dimensional matrix Schatten–Hölder inequality `trace_mul_le_schatten`,
we prove unconditionally:
1. **Direct Bound (X.168) Strict Positivity**: For every `r` in the exponent interval and ALL
   `(s, t) ∈ [0, 1]²`, at `u₀ = 1 / 100000` (`10⁻⁵`),
   `fmvwDirectObj r s t (1 / 100000) > 1 / 4999950000 > 2 / 10¹⁰`, and the full `sInf`–`sSup`
   saddle value of (X.168) over `(s, t) ∈ [0, 1]²` and `u ∈ (0, 1)` is genuinely bounded and
   strictly greater than `1 / 4999950000 > 2 × 10⁻¹⁰`.
2. **Strong-Converse Bound (X.169) Vanishing**: For BOTH `ρ ∈ {ρ₁, ρ₂}`, every `r` in the exponent
   interval, ALL `t ∈ [0, 1]`, and ALL `h ∈ (0, 1)`, `fmvwStrongConvObj ρ hρ r t h < 0`
   (while `= 0` at `h = 0`), so its supremum over `h ∈ [0, 1)` is identically `0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumCritical

open Matrix BigOperators
open scoped ComplexConjugate ComplexOrder

/-! ## 1. Elementary Calculus Enclosures, Weighted AM-GM, and Matrix Schatten–Hölder -/

/-- Elementary MVT monotonicity helper: nonnegative derivative on `(a, b)` implies `f a ≤ f b`. -/
lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    f a ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hfc : ContinuousOn f (Set.Icc a b) :=
      fun x hx => (hd x hx).continuousAt.continuousWithinAt
    have hff' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x :=
      fun x hx => hd x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    rcases exists_hasDerivAt_eq_slope f f' hlt hfc hff' with ⟨c, hc, hslope⟩
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have h0 : 0 ≤ (f b - f a) / (b - a) := hslope ▸ hnn c hc
    have h1 : 0 ≤ f b - f a :=
      ((div_nonneg_iff.mp h0).resolve_right (fun h => not_lt_of_ge h.2 hpos)).1
    linarith

private lemma hasDerivAt_congr_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hf : ∀ t : ℝ, f t = g t) (hd : f' = g') :
    HasDerivAt g g' x := by
  have hfeq : f = g := funext hf
  rwa [← hfeq, ← hd]

/-- Odd-power rational Taylor enclosure for `log((1 + z)/(1 - z))` on `z ∈ [0, 1)` via MVT. -/
lemma log_one_add_div_one_sub_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, (2 : ℝ) * z ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) ≤
      Real.log ((1 + z) / (1 - z)) ∧
    Real.log ((1 + z) / (1 - z)) ≤
      (∑ k ∈ Finset.range N, (2 : ℝ) * z ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) +
        (2 : ℝ) * z ^ (2 * N + 1) / (((2 * (N : ℝ) + 1)) * (1 - z ^ 2)) := by
  have h1p : 0 < 1 + z := by linarith
  have h1m : 0 < 1 - z := by linarith
  have hlog_eq : Real.log ((1 + z) / (1 - z)) = Real.log (1 + z) - Real.log (1 - z) :=
    Real.log_div (ne_of_gt h1p) (ne_of_gt h1m)
  rw [hlog_eq]
  let P : ℝ → ℝ := fun t => ∑ k ∈ Finset.range N, (2 : ℝ) * t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)
  let P' : ℝ → ℝ := fun t => ∑ k ∈ Finset.range N, (2 : ℝ) * t ^ (2 * k)
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (P' t) t := by
    intro t
    refine hasDerivAt_congr_eq (HasDerivAt.sum (u := Finset.range N)
      (A := fun k (x : ℝ) => (2 : ℝ) * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
      (A' := fun k => (2 : ℝ) * t ^ (2 * k)) (x := t) fun k _ => ?_)
      (fun x => by simp [P]) rfl
    have hpos_k : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hpow : HasDerivAt (fun x : ℝ => x ^ (2 * k + 1))
        (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t :=
      hasDerivAt_congr_eq (hasDerivAt_pow (2 * k + 1) t) (fun _ => rfl) (by simp)
    exact hasDerivAt_congr_eq ((hpow.const_mul (2 : ℝ)).div_const (2 * (k : ℝ) + 1))
      (fun _ => rfl) (by push_cast; field_simp [hpos_k])
  have hgeom : ∀ t : ℝ, t ^ 2 ≠ 1 → P' t = (2 : ℝ) * (1 - t ^ (2 * N)) / (1 - t ^ 2) := by
    intro t ht
    unfold P'
    have h1 : (∑ k ∈ Finset.range N, (2 : ℝ) * t ^ (2 * k)) =
        (2 : ℝ) * ∑ k ∈ Finset.range N, (t ^ 2) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_mul]
    rw [h1]
    have hsub_ne : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
    have htel : (∑ k ∈ Finset.range N, (t ^ 2) ^ k) * (1 - t ^ 2) = 1 - (t ^ 2) ^ N := by
      have h := geom_sum_mul_neg (t ^ 2) N
      linarith
    rw [← pow_mul] at htel
    field_simp [hsub_ne]
    linarith
  have hL_deriv : ∀ t ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt (fun x => Real.log (1 + x) - Real.log (1 - x)) ((2 : ℝ) / (1 - t ^ 2)) t := by
    intro t ht
    have htp : 1 + t ≠ 0 := by linarith [ht.1]
    have htm : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x => Real.log (1 + x)) ((1 + t)⁻¹) t := by
      have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 t :=
        hasDerivAt_congr_eq ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
          (fun x => by simp) (by ring)
      exact hasDerivAt_congr_eq ((Real.hasDerivAt_log htp).comp t hadd) (fun _ => rfl) (by ring)
    have hd2 : HasDerivAt (fun x => Real.log (1 - x)) (-((1 - t)⁻¹)) t := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
        hasDerivAt_congr_eq ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
          (fun x => by simp) (by ring)
      exact hasDerivAt_congr_eq ((Real.hasDerivAt_log htm).comp t hsub) (fun _ => rfl) (by ring)
    refine hasDerivAt_congr_eq (hd1.sub hd2) (fun _ => rfl) ?_
    have hsq : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
    rw [hsq]
    field_simp [htp, htm]
    ring
  constructor
  · -- Lower bound: `f_lo(t) = log(1 + t) - log(1 - t) - P(t)` has derivative `2 t^{2N} / (1 - t^2) ≥ 0`
    let flo : ℝ → ℝ := fun t => (Real.log (1 + t) - Real.log (1 - t)) - P t
    let flo' : ℝ → ℝ := fun t => (2 : ℝ) / (1 - t ^ 2) - P' t
    have h0 : flo 0 ≤ flo z := by
      refine le_of_hasDerivAt_nonneg (f := flo) (f' := flo') hz0
        (fun t ht => hasDerivAt_congr_eq ((hL_deriv t ht).sub (hP_deriv t))
          (fun x => by simp [flo]) rfl) ?_
      intro t ht
      have ht_lt1 : t < 1 := lt_trans ht.2 hz1
      have ht2_lt1 : t ^ 2 < 1 := by nlinarith [ht.1, ht_lt1]
      unfold flo'
      rw [hgeom t (ne_of_lt ht2_lt1)]
      have hden : 0 < 1 - t ^ 2 := by linarith
      have hnum : (2 : ℝ) / (1 - t ^ 2) - (2 : ℝ) * (1 - t ^ (2 * N)) / (1 - t ^ 2) =
          (2 : ℝ) * t ^ (2 * N) / (1 - t ^ 2) := by
        field_simp [ne_of_gt hden]
        ring
      rw [hnum]
      exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt ht.1) _)) (le_of_lt hden)
    have hflo0 : flo 0 = 0 := by
      simp [flo, P, zero_pow (Nat.succ_ne_zero _)]
    rw [hflo0] at h0
    unfold flo at h0
    linarith
  · -- Upper bound: hold `c = 2 / (1 - z^2)` constant in the remainder term!
    have hz2_lt1 : z ^ 2 < 1 := by nlinarith [hz0, hz1]
    have hzden : 0 < 1 - z ^ 2 := by linarith
    let c : ℝ := (2 : ℝ) / (1 - z ^ 2)
    let fhi : ℝ → ℝ := fun t =>
      P t + c * t ^ (2 * N + 1) / (2 * (N : ℝ) + 1) - (Real.log (1 + t) - Real.log (1 - t))
    let fhi' : ℝ → ℝ := fun t => P' t + c * t ^ (2 * N) - (2 : ℝ) / (1 - t ^ 2)
    have h0 : fhi 0 ≤ fhi z := by
      refine le_of_hasDerivAt_nonneg (f := fhi) (f' := fhi') hz0 (fun t ht => ?_) (fun t ht => ?_)
      · have hpos_N : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        have hrem_d : HasDerivAt (fun x : ℝ => c * x ^ (2 * N + 1) / (2 * (N : ℝ) + 1))
            (c * t ^ (2 * N)) t := by
          have hp : HasDerivAt (fun x : ℝ => x ^ (2 * N + 1))
              (((2 * N + 1 : ℕ) : ℝ) * t ^ (2 * N)) t :=
            hasDerivAt_congr_eq (hasDerivAt_pow (2 * N + 1) t) (fun _ => rfl) (by simp)
          exact hasDerivAt_congr_eq ((hp.const_mul c).div_const (2 * (N : ℝ) + 1))
            (fun _ => rfl) (by push_cast; field_simp [hpos_N])
        exact hasDerivAt_congr_eq (((hP_deriv t).add hrem_d).sub (hL_deriv t ht))
          (fun x => by simp [fhi]) rfl
      · have ht_lt1 : t < 1 := lt_trans ht.2 hz1
        have ht2_lt1 : t ^ 2 < 1 := by nlinarith [ht.1, ht_lt1]
        have htden : 0 < 1 - t ^ 2 := by linarith
        unfold fhi'
        rw [hgeom t (ne_of_lt ht2_lt1)]
        have hrewrite :
            (2 : ℝ) * (1 - t ^ (2 * N)) / (1 - t ^ 2) + c * t ^ (2 * N) - (2 : ℝ) / (1 - t ^ 2) =
            t ^ (2 * N) * (c - (2 : ℝ) / (1 - t ^ 2)) := by
          field_simp [ne_of_gt htden]
          ring
        rw [hrewrite]
        have hc_ge : (2 : ℝ) / (1 - t ^ 2) ≤ c := by
          unfold c
          have hsq_le : 1 - z ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
          exact div_le_div_of_nonneg_left (by norm_num) hzden hsq_le
        exact mul_nonneg (pow_nonneg (le_of_lt ht.1) _) (sub_nonneg.mpr hc_ge)
    have hfhi0 : fhi 0 = 0 := by
      simp [fhi, P, zero_pow (Nat.succ_ne_zero _)]
    rw [hfhi0] at h0
    have hrem_eq : c * z ^ (2 * N + 1) / (2 * (N : ℝ) + 1) =
        (2 : ℝ) * z ^ (2 * N + 1) / (((2 * (N : ℝ) + 1)) * (1 - z ^ 2)) := by
      unfold c
      have hpos_N : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      field_simp [ne_of_gt hzden, hpos_N]
    unfold fhi at h0
    rw [hrem_eq] at h0
    linarith

/-- Quadratic upper bound `exp y ≤ 1 + y + (3/5) y^2` for `|y| ≤ 1/10` via two elementary MVT steps. -/
lemma exp_le_quad_three_fifths {y : ℝ} (hy : |y| ≤ (1 : ℝ) / 10) :
    Real.exp y ≤ 1 + y + ((3 : ℝ) / 5) * y ^ 2 := by
  have hy_bounds := abs_le.mp hy
  let h : ℝ → ℝ := fun x => 1 + x + ((3 : ℝ) / 5) * x ^ 2 - Real.exp x
  let h' : ℝ → ℝ := fun x => 1 + ((6 : ℝ) / 5) * x - Real.exp x
  let h'' : ℝ → ℝ := fun x => (6 : ℝ) / 5 - Real.exp x
  have hd1 : ∀ x : ℝ, HasDerivAt h (h' x) x := by
    intro x
    have hq : HasDerivAt (fun t : ℝ => 1 + t + ((3 : ℝ) / 5) * t ^ 2)
        (1 + ((6 : ℝ) / 5) * x) x :=
      hasDerivAt_congr_eq (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).const_mul ((3 : ℝ) / 5)))
        (fun t => by simp) (by push_cast; ring)
    exact hasDerivAt_congr_eq (hq.sub (Real.hasDerivAt_exp x)) (fun t => by simp [h]) rfl
  have hd2 : ∀ x : ℝ, HasDerivAt h' (h'' x) x := by
    intro x
    have hl : HasDerivAt (fun t : ℝ => 1 + ((6 : ℝ) / 5) * t) ((6 : ℝ) / 5) x :=
      hasDerivAt_congr_eq ((hasDerivAt_const x (1 : ℝ)).add
        ((hasDerivAt_id x).const_mul ((6 : ℝ) / 5)))
        (fun t => by simp) (by ring)
    exact hasDerivAt_congr_eq (hl.sub (Real.hasDerivAt_exp x)) (fun t => by simp [h']) rfl
  have hexp_tenth : Real.exp ((1 : ℝ) / 10) ≤ (6 : ℝ) / 5 := by
    have h1 := Real.add_one_le_exp (-(1 : ℝ) / 10)
    have hpos : (9 : ℝ) / 10 ≤ Real.exp (-(1 : ℝ) / 10) := by linarith
    have hprod : Real.exp ((1 : ℝ) / 10) * Real.exp (-(1 : ℝ) / 10) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hexp_pos : 0 < Real.exp ((1 : ℝ) / 10) := Real.exp_pos _
    nlinarith
  have hh''_nn : ∀ x : ℝ, x ≤ (1 : ℝ) / 10 → 0 ≤ h'' x := by
    intro x hx
    unfold h''
    have hle : Real.exp x ≤ Real.exp ((1 : ℝ) / 10) := Real.exp_le_exp.mpr hx
    linarith
  have hh0 : h 0 = 0 := by simp [h]
  have hh'0 : h' 0 = 0 := by simp [h']
  rcases le_or_gt 0 y with hy0 | hy0
  · have hh'_nn : ∀ x ∈ Set.Ioo 0 y, 0 ≤ h' x := by
      intro x hx
      have hstep := le_of_hasDerivAt_nonneg (le_of_lt hx.1) (fun t _ => hd2 t)
        (fun t ht => hh''_nn t (le_trans (le_of_lt ht.2) (le_trans (le_of_lt hx.2) hy_bounds.2)))
      linarith [hh'0]
    have hstep := le_of_hasDerivAt_nonneg hy0 (fun x _ => hd1 x) hh'_nn
    rw [hh0] at hstep
    unfold h at hstep
    linarith
  · have hh'_np : ∀ x ∈ Set.Ioo y 0, h' x ≤ 0 := by
      intro x hx
      have hstep := le_of_hasDerivAt_nonneg (le_of_lt hx.2) (fun t _ => hd2 t)
        (fun t ht => hh''_nn t (le_trans (le_of_lt ht.2) (by norm_num)))
      linarith [hh'0]
    -- Apply `le_of_hasDerivAt_nonneg` to `t ↦ -h t` on `[y, 0]`: `(-h y) ≤ (-h 0) = 0`, wait: we want `0 ≤ h y`, so apply to `h(-t)` on `[0, -y]`!
    let g : ℝ → ℝ := fun t => h (-t)
    let g' : ℝ → ℝ := fun t => -h' (-t)
    have hgd : ∀ t : ℝ, HasDerivAt g (g' t) t := by
      intro t
      have hneg : HasDerivAt (fun x : ℝ => -x) (-1) t :=
        hasDerivAt_congr_eq (hasDerivAt_id t).neg (fun x => by simp) rfl
      exact hasDerivAt_congr_eq ((hd1 (-t)).comp t hneg) (fun _ => rfl) (by unfold g'; ring)
    have hstep := le_of_hasDerivAt_nonneg (by linarith : 0 ≤ -y) (fun t _ => hgd t) (fun t ht => by
      have hneg : -t ∈ Set.Ioo y 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hle := hh'_np (-t) hneg
      unfold g'
      linarith)
    have hg0 : g 0 = 0 := by simp [g, hh0]
    have hgy : g (-y) = h y := by simp [g]
    rw [hg0, hgy] at hstep
    unfold h at hstep
    linarith

/-- Weighted scalar AM-GM / Young inequality `a^w₁ * b^w₂ ≤ w₁ * a + w₂ * b` for `a, b > 0`
    and `w₁, w₂ ≥ 0` with `w₁ + w₂ = 1`, proved in 5 lines from `1 + x ≤ exp x`. -/
lemma rpow_weighted_am_gm {a b w₁ w₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) :
    a ^ w₁ * b ^ w₂ ≤ w₁ * a + w₂ * b := by
  let c : ℝ := a ^ w₁ * b ^ w₂
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos ha w₁) (Real.rpow_pos_of_pos hb w₂)
  have hlogc : Real.log c = w₁ * Real.log a + w₂ * Real.log b := by
    unfold c
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos ha w₁))
          (ne_of_gt (Real.rpow_pos_of_pos hb w₂)),
      Real.log_rpow ha, Real.log_rpow hb]
  have h1 : Real.log (a / c) + 1 ≤ a / c := by
    have h := Real.add_one_le_exp (Real.log (a / c))
    rwa [Real.exp_log (div_pos ha hc)] at h
  have h2 : Real.log (b / c) + 1 ≤ b / c := by
    have h := Real.add_one_le_exp (Real.log (b / c))
    rwa [Real.exp_log (div_pos hb hc)] at h
  have hcomb : w₁ * (Real.log (a / c) + 1) + w₂ * (Real.log (b / c) + 1) ≤
      w₁ * (a / c) + w₂ * (b / c) :=
    add_le_add (mul_le_mul_of_nonneg_left h1 hw₁) (mul_le_mul_of_nonneg_left h2 hw₂)
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hc), Real.log_div (ne_of_gt hb) (ne_of_gt hc)] at hcomb
  have hlhs : w₁ * (Real.log a - Real.log c + 1) + w₂ * (Real.log b - Real.log c + 1) = 1 := by
    calc w₁ * (Real.log a - Real.log c + 1) + w₂ * (Real.log b - Real.log c + 1)
        = (w₁ * Real.log a + w₂ * Real.log b) - (w₁ + w₂) * Real.log c + (w₁ + w₂) := by ring
      _ = 1 := by rw [hlogc, hw]; ring
  rw [hlhs] at hcomb
  have hrhs : w₁ * (a / c) + w₂ * (b / c) = (w₁ * a + w₂ * b) / c := by ring
  rw [hrhs, one_le_div hc] at hcomb
  exact hcomb

/-- Finite convex Jensen inequality for `Real.exp` without any convexity library imports:
    if `w_i ≥ 0` and `∑ w_i = 1`, then `exp (∑ w_i y_i) ≤ ∑ w_i exp(y_i)`. -/
lemma exp_sum_le_sum_mul_exp {ι : Type*} (s : Finset ι) (w y : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    Real.exp (∑ i ∈ s, w i * y i) ≤ ∑ i ∈ s, w i * Real.exp (y i) := by
  let μ : ℝ := ∑ i ∈ s, w i * y i
  have h1 : 1 ≤ ∑ i ∈ s, w i * Real.exp (y i - μ) := by
    calc (1 : ℝ) = (∑ i ∈ s, w i) + ((∑ i ∈ s, w i * y i) - (∑ i ∈ s, w i) * μ) := by
          change (1 : ℝ) = (∑ i ∈ s, w i) + (μ - (∑ i ∈ s, w i) * μ)
          rw [hsum]; ring
      _ = ∑ i ∈ s, w i * ((y i - μ) + 1) := by
          rw [Finset.sum_mul]
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ s, w i * Real.exp (y i - μ) :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y i - μ)) (hw i hi)
  have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos μ))
  rw [mul_one, Finset.mul_sum] at hmul
  refine le_trans hmul (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  calc Real.exp μ * (w i * Real.exp (y i - μ))
      = w i * (Real.exp μ * Real.exp (y i - μ)) := by ring
    _ = w i * Real.exp (y i) := by rw [← Real.exp_add]; congr 2; ring

/-- Two-unitary-eigenbasis trace expansion: for unitaries `U, V`, real spectra `α, β`,
    `Tr((U diag(α) Uᴴ)(V diag(β) Vᴴ)).re = ∑_{a,b} ‖(Uᴴ V)_{ab}‖² α_a β_b`. -/
lemma trace_unitary_diag_mul_re {d : ℕ}
    (U V : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d → ℝ) :
    (Matrix.trace ((U * Matrix.diagonal (fun a => ((α a : ℝ) : ℂ)) * Uᴴ) *
      (V * Matrix.diagonal (fun b => ((β b : ℝ) : ℂ)) * Vᴴ))).re =
    ∑ a : Fin d, ∑ b : Fin d, Complex.normSq ((Uᴴ * V) a b) * α a * β b := by
  let Da : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun a => ((α a : ℝ) : ℂ))
  let Db : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun b => ((β b : ℝ) : ℂ))
  let C : Matrix (Fin d) (Fin d) ℂ := Uᴴ * V
  have hC_conj : Vᴴ * U = Cᴴ := by
    simp [C, conjTranspose_mul, conjTranspose_conjTranspose]
  have htr : Matrix.trace ((U * Da * Uᴴ) * (V * Db * Vᴴ)) =
      Matrix.trace (Da * C * Db * Cᴴ) := by
    calc Matrix.trace ((U * Da * Uᴴ) * (V * Db * Vᴴ))
        = Matrix.trace (U * (Da * C * Db * Vᴴ)) := by
          simp only [C, Matrix.mul_assoc]
      _ = Matrix.trace ((Da * C * Db * Vᴴ) * U) := Matrix.trace_mul_comm U _
      _ = Matrix.trace (Da * C * Db * Cᴴ) := by
          simp only [Matrix.mul_assoc, hC_conj]
  have hdiag_mul : Da * C * Db =
      Matrix.of (fun i j => ((α i : ℝ) : ℂ) * C i j * ((β j : ℝ) : ℂ)) := by
    ext i j
    simp [Da, Db, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [htr, hdiag_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
    conjTranspose_apply, RCLike.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : (((α a : ℝ) : ℂ) * C a b * ((β b : ℝ) : ℂ)) * (starRingEnd ℂ) (C a b) =
      (((α a * β b : ℝ)) : ℂ) * (C a b * (starRingEnd ℂ) (C a b)) := by
    push_cast; ring
  rw [h1, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  change (α a * β b) * Complex.normSq (C a b) = Complex.normSq (C a b) * α a * β b
  ring

/-- Row and column doubly-stochastic normalization of `Complex.normSq ((Uᴴ * V) a b)` for unitaries. -/
lemma unitary_overlap_row_sum {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℂ}
    (hUU : Uᴴ * U = 1) (hVV : V * Vᴴ = 1) (a : Fin d) :
    ∑ b : Fin d, Complex.normSq ((Uᴴ * V) a b) = 1 := by
  let C : Matrix (Fin d) (Fin d) ℂ := Uᴴ * V
  have hCC : C * Cᴴ = 1 := by
    calc (Uᴴ * V) * (Uᴴ * V)ᴴ
        = Uᴴ * (V * Vᴴ) * U := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hVV, Matrix.mul_one, hUU]
  have haa := congrArg Complex.re (congrFun (congrFun hCC a) a)
  simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, Complex.mul_conj,
    Matrix.one_apply_eq, Complex.one_re, Complex.re_sum, Complex.ofReal_re] at haa
  exact haa

lemma unitary_overlap_col_sum {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℂ}
    (hUU : U * Uᴴ = 1) (hVV : Vᴴ * V = 1) (b : Fin d) :
    ∑ a : Fin d, Complex.normSq ((Uᴴ * V) a b) = 1 := by
  let C : Matrix (Fin d) (Fin d) ℂ := Uᴴ * V
  have hCC : Cᴴ * C = 1 := by
    calc (Uᴴ * V)ᴴ * (Uᴴ * V)
        = Vᴴ * (U * Uᴴ) * V := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hVV]
  have hbb := congrArg Complex.re (congrFun (congrFun hCC b) b)
  simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, Matrix.one_apply_eq,
    Complex.one_re, Complex.re_sum] at hbb
  rw [← hbb]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]

/-- General finite-dimensional Matrix Schatten–Hölder inequality for arbitrary PSD operators:
    `Tr(X Y).re ≤ (Tr(X^p).re)^{1/p} * (Tr(Y^q).re)^{1/q}` for `p, q > 1` with `1/p + 1/q = 1`. -/
theorem trace_mul_le_schatten {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : IsPSD X) (hY : IsPSD Y) {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) :
    (Matrix.trace (X * Y)).re ≤
      ((Matrix.trace (matPow hX.1 p)).re) ^ (1 / p) *
      ((Matrix.trace (matPow hY.1 q)).re) ^ (1 / q) := by
  let U : Matrix (Fin d) (Fin d) ℂ := hX.1.eigenvectorUnitary
  let V : Matrix (Fin d) (Fin d) ℂ := hY.1.eigenvectorUnitary
  let α : Fin d → ℝ := hX.1.eigenvalues
  let β : Fin d → ℝ := hY.1.eigenvalues
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hα_nn : ∀ a : Fin d, 0 ≤ α a := fun a => hX.eigenvalues_nonneg a
  have hβ_nn : ∀ b : Fin d, 0 ≤ β b := fun b => hY.eigenvalues_nonneg b
  have htrXY : (Matrix.trace (X * Y)).re =
      ∑ a : Fin d, ∑ b : Fin d, Complex.normSq ((Uᴴ * V) a b) * α a * β b := by
    have hXeq := (spectral_decomp_eq hX.1).symm
    have hYeq := (spectral_decomp_eq hY.1).symm
    conv_lhs => rw [hXeq, hYeq]
    exact trace_unitary_diag_mul_re U V α β
  have htrXp : (Matrix.trace (matPow hX.1 p)).re = ∑ a : Fin d, (α a) ^ p := by
    rw [matPow, matCFC_trace, Complex.re_sum]
    simp only [Complex.ofReal_re, α]
  have htrYq : (Matrix.trace (matPow hY.1 q)).re = ∑ b : Fin d, (β b) ^ q := by
    rw [matPow, matCFC_trace, Complex.re_sum]
    simp only [Complex.ofReal_re, β]
  rw [htrXY, htrXp, htrYq]
  let SX : ℝ := ∑ a : Fin d, (α a) ^ p
  let SY : ℝ := ∑ b : Fin d, (β b) ^ q
  have hSX_nn : 0 ≤ SX := Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hα_nn a) p
  have hSY_nn : 0 ≤ SY := Finset.sum_nonneg fun b _ => Real.rpow_nonneg (hβ_nn b) q
  rcases eq_or_lt_of_le hSX_nn with hSX0 | hSX_pos
  · have hα0 : ∀ a : Fin d, α a = 0 := by
      intro a
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Real.rpow_nonneg (hα_nn i) p)).mp hSX0.symm a (Finset.mem_univ a)
      by_contra hne
      have hpos : 0 < α a := lt_of_le_of_ne (hα_nn a) (Ne.symm hne)
      exact ne_of_gt (Real.rpow_pos_of_pos hpos p) hall
    have hlhs0 : (∑ a : Fin d, ∑ b : Fin d, Complex.normSq ((Uᴴ * V) a b) * α a * β b) = 0 := by
      simp [hα0]
    rw [hlhs0]
    exact mul_nonneg (Real.rpow_nonneg hSX_nn _) (Real.rpow_nonneg hSY_nn _)
  rcases eq_or_lt_of_le hSY_nn with hSY0 | hSY_pos
  · have hβ0 : ∀ b : Fin d, β b = 0 := by
      intro b
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => Real.rpow_nonneg (hβ_nn j) q)).mp hSY0.symm b (Finset.mem_univ b)
      by_contra hne
      have hpos : 0 < β b := lt_of_le_of_ne (hβ_nn b) (Ne.symm hne)
      exact ne_of_gt (Real.rpow_pos_of_pos hpos q) hall
    have hlhs0 : (∑ a : Fin d, ∑ b : Fin d, Complex.normSq ((Uᴴ * V) a b) * α a * β b) = 0 := by
      simp [hβ0]
    rw [hlhs0]
    exact mul_nonneg (Real.rpow_nonneg hSX_nn _) (Real.rpow_nonneg hSY_nn _)
  -- Both `SX > 0` and `SY > 0`: normalize and apply Young's inequality!
  let NX : ℝ := SX ^ (1 / p)
  let NY : ℝ := SY ^ (1 / q)
  have hNX : 0 < NX := Real.rpow_pos_of_pos hSX_pos _
  have hNY : 0 < NY := Real.rpow_pos_of_pos hSY_pos _
  have hNXp : NX ^ p = SX := by
    unfold NX
    rw [← Real.rpow_mul (le_of_lt hSX_pos), one_div_mul_cancel (ne_of_gt hp0), Real.rpow_one]
  have hNYq : NY ^ q = SY := by
    unfold NY
    rw [← Real.rpow_mul (le_of_lt hSY_pos), one_div_mul_cancel (ne_of_gt hq0), Real.rpow_one]
  have hpt : ∀ a b : Fin d,
      (α a / NX) * (β b / NY) ≤ (1 / p) * ((α a) ^ p / SX) + (1 / q) * ((β b) ^ q / SY) := by
    intro a b
    rcases eq_or_lt_of_le (hα_nn a) with ha0 | ha_pos
    · rw [← ha0, zero_div, zero_mul]
      exact add_nonneg
        (mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg (le_refl 0) p) (le_of_lt hSX_pos)))
        (mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg (hβ_nn b) q) (le_of_lt hSY_pos)))
    rcases eq_or_lt_of_le (hβ_nn b) with hb0 | hb_pos
    · rw [← hb0, zero_div, mul_zero]
      exact add_nonneg
        (mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg (hα_nn a) p) (le_of_lt hSX_pos)))
        (mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg (le_refl 0) q) (le_of_lt hSY_pos)))
    have hu : 0 < (α a) ^ p / SX := div_pos (Real.rpow_pos_of_pos ha_pos p) hSX_pos
    have hv : 0 < (β b) ^ q / SY := div_pos (Real.rpow_pos_of_pos hb_pos q) hSY_pos
    have hyoung := rpow_weighted_am_gm hu hv (by positivity : 0 ≤ 1 / p)
      (by positivity : 0 ≤ 1 / q) hpq
    have hu1 : ((α a) ^ p / SX) ^ (1 / p) = α a / NX := by
      rw [Real.div_rpow (le_of_lt (Real.rpow_pos_of_pos ha_pos p)) (le_of_lt hSX_pos),
        ← Real.rpow_mul (le_of_lt ha_pos), mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
    have hv1 : ((β b) ^ q / SY) ^ (1 / q) = β b / NY := by
      rw [Real.div_rpow (le_of_lt (Real.rpow_pos_of_pos hb_pos q)) (le_of_lt hSY_pos),
        ← Real.rpow_mul (le_of_lt hb_pos), mul_one_div_cancel (ne_of_gt hq0), Real.rpow_one]
    rwa [hu1, hv1] at hyoung
  let wov : Fin d → Fin d → ℝ := fun a b => Complex.normSq ((Uᴴ * V) a b)
  have hnorm_sum :
      (∑ a : Fin d, ∑ b : Fin d, wov a b * (α a / NX) * (β b / NY)) ≤ 1 := by
    calc (∑ a : Fin d, ∑ b : Fin d, wov a b * (α a / NX) * (β b / NY))
        ≤ ∑ a : Fin d, ∑ b : Fin d, wov a b *
            ((1 / p) * ((α a) ^ p / SX) + (1 / q) * ((β b) ^ q / SY)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hpt a b) (Complex.normSq_nonneg _)
      _ = (1 / p) * (∑ a : Fin d, ((α a) ^ p / SX) * (∑ b : Fin d, wov a b)) +
          (1 / q) * (∑ b : Fin d, ((β b) ^ q / SY) * (∑ a : Fin d, wov a b)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          · rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = 1 := by
          have hrow : ∀ a : Fin d, ∑ b : Fin d, wov a b = 1 :=
            unitary_overlap_row_sum (conjTranspose_mul_eigenvectorUnitary hX.1)
              (eigenvectorUnitary_mul_conjTranspose hY.1)
          have hcol : ∀ b : Fin d, ∑ a : Fin d, wov a b = 1 :=
            unitary_overlap_col_sum (eigenvectorUnitary_mul_conjTranspose hX.1)
              (conjTranspose_mul_eigenvectorUnitary hY.1)
          simp_rw [hrow, hcol, mul_one, ← Finset.sum_div]
          change (1 / p) * (SX / SX) + (1 / q) * (SY / SY) = 1
          rw [div_self (ne_of_gt hSX_pos), div_self (ne_of_gt hSY_pos), mul_one, mul_one, hpq]
  have hmul := mul_le_mul_of_nonneg_right hnorm_sum (le_of_lt (mul_pos hNX hNY))
  rw [one_mul] at hmul
  convert hmul using 1
  unfold wov
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  field_simp [ne_of_gt hNX, ne_of_gt hNY]

/-! ## 2. Four Rational Pauli Qubits and Rational Exponent Interval -/

/-- Explicit `2 × 2` matrix constructor avoiding extra notation imports. -/
def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- Standard Pauli `X` matrix on `ℂ²`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 1 1 0

/-- Standard Pauli `Y` matrix on `ℂ²`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 (-Complex.I) Complex.I 0

/-- Standard Pauli `Z` matrix on `ℂ²`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 0 0 (-1)

/-- First rational full-rank null qubit state `ρ₁ = (I - Y/2) / 2`. -/
def rho1Q : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ)) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - ((1 / 2 : ℂ)) • pauliY)

/-- Second rational full-rank null qubit state `ρ₂ = (I - 2Y/3) / 2`. -/
def rho2Q : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ)) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - ((2 / 3 : ℂ)) • pauliY)

/-- First rational full-rank alternative qubit state `P = (I + Z/20) / 2`. -/
def P_alt : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ)) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 / 20 : ℂ)) • pauliZ)

/-- Second rational full-rank alternative qubit state `Q = (I + X/20) / 2`. -/
def Q_alt : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ)) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 / 20 : ℂ)) • pauliX)

/-- Closed rational Type-II error-exponent interval `[132014 / 1000000, 132023 / 1000000]`. -/
def InExponentInterval (r : ℝ) : Prop :=
  (132014 : ℝ) / 1000000 ≤ r ∧ r ≤ (132023 : ℝ) / 1000000

/-- Common unitary eigenbasis `U_Y = (1/√2) [[1, 1], [-i, i]]` diagonalizing `Y`, `ρ₁`, `ρ₂`, `R_s`. -/
def unitaryY : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • mat2 1 1 (-Complex.I) Complex.I

private lemma inv_sqrt_two_sq_complex : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2 = (1 / 2 : ℂ) := by
  rw [inv_pow]
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = (2 : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [h2]
  norm_num

lemma unitaryY_mul_conjTranspose : unitaryY * unitaryYᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryY, mat2, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
    ring_nf <;> simp only [Complex.I_sq, inv_sqrt_two_sq_complex] <;> ring

lemma conjTranspose_mul_unitaryY : unitaryYᴴ * unitaryY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryY, mat2, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
    ring_nf <;> simp only [Complex.I_sq, inv_sqrt_two_sq_complex] <;> ring

/-- Master `Y`-basis diagonalization formula:
    `U_Y diag(d₀, d₁) U_Yᴴ = ((d₀ + d₁)/2) I - ((d₀ - d₁)/2) Y`. -/
lemma unitaryY_diag_eq (d₀ d₁ : ℝ) :
    unitaryY *
      Matrix.diagonal (fun i : Fin 2 => if i = 0 then ((d₀ : ℝ) : ℂ) else ((d₁ : ℝ) : ℂ)) *
      unitaryYᴴ =
    (((d₀ + d₁) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (((d₀ - d₁) / 2 : ℝ) : ℂ) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryY, pauliY, mat2, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
    ring_nf <;> simp only [Complex.I_sq, inv_sqrt_two_sq_complex] <;> ring

lemma rho1Q_unitaryY_diag :
    rho1Q = unitaryY *
      Matrix.diagonal (fun i : Fin 2 => if i = 0 then ((3 / 4 : ℝ) : ℂ) else ((1 / 4 : ℝ) : ℂ)) *
      unitaryYᴴ := by
  rw [unitaryY_diag_eq (3 / 4) (1 / 4)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rho1Q, pauliY, mat2] <;> ring

lemma rho2Q_unitaryY_diag :
    rho2Q = unitaryY *
      Matrix.diagonal (fun i : Fin 2 => if i = 0 then ((5 / 6 : ℝ) : ℂ) else ((1 / 6 : ℝ) : ℂ)) *
      unitaryYᴴ := by
  rw [unitaryY_diag_eq (5 / 6) (1 / 6)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rho2Q, pauliY, mat2] <;> ring

lemma isPD_rho1Q : IsPD rho1Q := by
  rw [rho1Q_unitaryY_diag]
  have hD : IsPD (Matrix.diagonal (fun i : Fin 2 =>
      ((if i = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ) : ℝ) : ℂ))) := by
    refine isPD_diagonal_real fun i => ?_
    fin_cases i <;> norm_num
  have hD' : (Matrix.diagonal (fun i : Fin 2 =>
      if i = 0 then ((3 / 4 : ℝ) : ℂ) else ((1 / 4 : ℝ) : ℂ))) =
      Matrix.diagonal (fun i : Fin 2 =>
      ((if i = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ) : ℝ) : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hD']
  refine hD.conj_of_ker_trivial unitaryY fun v hv => ?_
  have h1 := congrArg (unitaryY *ᵥ ·) hv
  simpa [mulVec_mulVec, unitaryY_mul_conjTranspose] using h1

lemma isPD_rho2Q : IsPD rho2Q := by
  rw [rho2Q_unitaryY_diag]
  have hD : IsPD (Matrix.diagonal (fun i : Fin 2 =>
      ((if i = 0 then (5 / 6 : ℝ) else (1 / 6 : ℝ) : ℝ) : ℂ))) := by
    refine isPD_diagonal_real fun i => ?_
    fin_cases i <;> norm_num
  have hD' : (Matrix.diagonal (fun i : Fin 2 =>
      if i = 0 then ((5 / 6 : ℝ) : ℂ) else ((1 / 6 : ℝ) : ℂ))) =
      Matrix.diagonal (fun i : Fin 2 =>
      ((if i = 0 then (5 / 6 : ℝ) else (1 / 6 : ℝ) : ℝ) : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hD']
  refine hD.conj_of_ker_trivial unitaryY fun v hv => ?_
  have h1 := congrArg (unitaryY *ᵥ ·) hv
  simpa [mulVec_mulVec, unitaryY_mul_conjTranspose] using h1

lemma isPD_P_alt : IsPD P_alt := by
  have hdiag : P_alt = Matrix.diagonal (fun i : Fin 2 =>
      ((if i = 0 then (21 / 40 : ℝ) else (19 / 40 : ℝ) : ℝ) : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P_alt, pauliZ, mat2] <;> norm_num
  rw [hdiag]
  refine isPD_diagonal_real fun i => ?_
  fin_cases i <;> norm_num

lemma isPD_Q_alt : IsPD Q_alt := by
  have hH : Q_alt.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q_alt, pauliX, mat2, conjTranspose_apply]
  refine isPD_of_strictDiagDom hH (δ := (19 : ℝ) / 40) (by norm_num) fun i => ?_
  fin_cases i
  · change (19 : ℝ) / 40 + ∑ j ∈ Finset.univ.erase (0 : Fin 2), ‖Q_alt 0 j‖ ≤ (Q_alt 0 0).re
    have herase : (Finset.univ.erase (0 : Fin 2)) = ({1} : Finset (Fin 2)) := by decide
    rw [herase, Finset.sum_singleton]
    have h1 : Q_alt 0 1 = (1 / 40 : ℂ) := by simp [Q_alt, pauliX, mat2]; norm_num
    have h0 : (Q_alt 0 0).re = (1 / 2 : ℝ) := by simp [Q_alt, pauliX, mat2]
    rw [h1, h0]
    norm_num
  · change (19 : ℝ) / 40 + ∑ j ∈ Finset.univ.erase (1 : Fin 2), ‖Q_alt 1 j‖ ≤ (Q_alt 1 1).re
    have herase : (Finset.univ.erase (1 : Fin 2)) = ({0} : Finset (Fin 2)) := by decide
    rw [herase, Finset.sum_singleton]
    have h1 : Q_alt 1 0 = (1 / 40 : ℂ) := by simp [Q_alt, pauliX, mat2]; norm_num
    have h0 : (Q_alt 1 1).re = (1 / 2 : ℝ) := by simp [Q_alt, pauliX, mat2]
    rw [h1, h0]
    norm_num

lemma isFaithful_rho1Q : IsFaithfulState rho1Q := by
  refine ⟨isPD_rho1Q, ?_⟩
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, rho1Q, pauliY, mat2]
  norm_num

lemma isFaithful_rho2Q : IsFaithfulState rho2Q := by
  refine ⟨isPD_rho2Q, ?_⟩
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, rho2Q, pauliY, mat2]
  norm_num

lemma isFaithful_P_alt : IsFaithfulState P_alt := by
  refine ⟨isPD_P_alt, ?_⟩
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, P_alt, pauliZ, mat2]
  norm_num

lemma isFaithful_Q_alt : IsFaithfulState Q_alt := by
  refine ⟨isPD_Q_alt, ?_⟩
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Q_alt, pauliX, mat2]
  norm_num

/-- Null states commute: `[ρ₁, ρ₂] = 0`. -/
lemma rho1Q_comm_rho2Q : rho1Q * rho2Q = rho2Q * rho1Q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho1Q, rho2Q, pauliY, mat2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Alternative states do not commute: `[P, Q] ≠ 0`. -/
lemma P_alt_noncomm_Q_alt : P_alt * Q_alt ≠ Q_alt * P_alt := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [P_alt, Q_alt, pauliZ, pauliX, mat2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-! ## 3. Nine-Digit Rational Enclosure of `d₀ = (1/4) log(27/16) + (1/2) log(400/399)` -/

/-- Determinant log-mean constant `g = (1/2) log(399 / 1600)`. -/
def g_const : ℝ := (1 / 2 : ℝ) * Real.log ((399 : ℝ) / 1600)

/-- Negative von Neumann entropy of `ρ₁`: `τ₁ = (3/4) log(3/4) + (1/4) log(1/4)`. -/
def tau1_const : ℝ :=
  (3 / 4 : ℝ) * Real.log ((3 : ℝ) / 4) + (1 / 4 : ℝ) * Real.log ((1 : ℝ) / 4)

/-- Exact divergence gap constant `d₀ = (1/4) log(27/16) + (1/2) log(400/399)`. -/
def d0_const : ℝ :=
  (1 / 4 : ℝ) * Real.log ((27 : ℝ) / 16) + (1 / 2 : ℝ) * Real.log ((400 : ℝ) / 399)

lemma tau1_sub_g_eq_d0 : tau1_const - g_const = d0_const := by
  unfold tau1_const g_const d0_const
  have h34 : Real.log ((3 : ℝ) / 4) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h14 : Real.log ((1 : ℝ) / 4) = -(2 * Real.log 2) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h399 : Real.log ((399 : ℝ) / 1600) = Real.log 399 - Real.log 400 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (1600 : ℝ) = 400 * 2 ^ 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  have h27 : Real.log ((27 : ℝ) / 16) = 3 * Real.log 3 - 4 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (27 : ℝ) = 3 ^ 3 by norm_num,
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Real.log_pow]
    norm_num
  have h400 : Real.log ((400 : ℝ) / 399) = Real.log 400 - Real.log 399 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [h34, h14, h399, h27, h400]
  ring

/-- 9-digit rational enclosure `0.132063601 < d₀ < 0.132063602`. -/
theorem d0_const_enclosure :
    (132063601 : ℝ) / 1000000000 < d0_const ∧
    d0_const < (132063602 : ℝ) / 1000000000 := by
  have hb1 := log_one_add_div_one_sub_bounds (z := (11 : ℝ) / 43) (by norm_num) (by norm_num) 8
  have hr1 : (1 + (11 : ℝ) / 43) / (1 - (11 : ℝ) / 43) = (27 : ℝ) / 16 := by norm_num
  rw [hr1] at hb1
  have hb2 := log_one_add_div_one_sub_bounds (z := (1 : ℝ) / 799) (by norm_num) (by norm_num) 2
  have hr2 : (1 + (1 : ℝ) / 799) / (1 - (1 : ℝ) / 799) = (400 : ℝ) / 399 := by norm_num
  rw [hr2] at hb2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb1 hb2
  unfold d0_const
  constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]

/-- Uniform exponent gap `1 / 25000 < d₀ - r < 1 / 20000` across the entire interval. -/
lemma d0_sub_r_bounds {r : ℝ} (hr : InExponentInterval r) :
    (1 : ℝ) / 25000 < d0_const - r ∧ d0_const - r < (1 : ℝ) / 20000 := by
  have hd := d0_const_enclosure
  unfold InExponentInterval at hr
  constructor <;> linarith [hd.1, hd.2, hr.1, hr.2]

/-- Rational upper bound `log 6 < 9 / 5`. -/
lemma log_six_lt_nine_fifths : Real.log 6 < (9 : ℝ) / 5 := by
  have hb := (log_one_add_div_one_sub_bounds (z := (5 : ℝ) / 7) (by norm_num) (by norm_num) 4).2
  have hr : (1 + (5 : ℝ) / 7) / (1 - (5 : ℝ) / 7) = 6 := by norm_num
  rw [hr] at hb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
  linarith

/-! ## 4. Spectral Structure of `R_s = ρ₂ #_s ρ₁` and `G_t = Q #_t P` -/

/-- Null geometric mean `R_s = ρ₂ #_s ρ₁`. -/
def nullGeomMean (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  geomMean rho2Q rho1Q isPD_rho2Q isPD_rho1Q s

/-- Alternative geometric mean `G_t = Q #_t P`. -/
def altGeomMean (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t

/-- Eigenvalues of `R_s = ρ₂ #_s ρ₁` in the `U_Y` eigenbasis. -/
def rEig (s : ℝ) (a : Fin 2) : ℝ :=
  if a = 0 then ((5 : ℝ) / 6) ^ (1 - s) * ((3 : ℝ) / 4) ^ s
  else ((1 : ℝ) / 6) ^ (1 - s) * ((1 : ℝ) / 4) ^ s

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

lemma rEig_pos (s : ℝ) (a : Fin 2) : 0 < rEig s a := by
  fin_cases a
  · change 0 < rEig s 0
    simp only [rEig, ↓reduceIte]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  · change 0 < rEig s 1
    simp only [rEig, fin2_one_ne_zero, ↓reduceIte]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)

/-- Exact simultaneous diagonalization `R_s = U_Y diag(rEig s) U_Yᴴ`. -/
lemma nullGeomMean_unitaryY_diag (s : ℝ) :
    nullGeomMean s = unitaryY *
      Matrix.diagonal (fun a : Fin 2 => ((rEig s a : ℝ) : ℂ)) *
      unitaryYᴴ := by
  unfold nullGeomMean geomMean
  let ev2 : Fin 2 → ℝ := fun a => if a = 0 then (5 : ℝ) / 6 else (1 : ℝ) / 6
  have hdiag2 : rho2Q = unitaryY * Matrix.diagonal (fun a => ((ev2 a : ℝ) : ℂ)) * unitaryYᴴ := by
    rw [rho2Q_unitaryY_diag]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [ev2]
  have hpow_half : matPow isPD_rho2Q.1 (1 / 2) =
      unitaryY * Matrix.diagonal (fun a => (((ev2 a) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * unitaryYᴴ :=
    matCFC_eq_of_unitary_diag isPD_rho2Q.1 unitaryY unitaryY_mul_conjTranspose
      conjTranspose_mul_unitaryY ev2 hdiag2 (fun x => x ^ (1 / 2 : ℝ))
  have hpow_nhalf : matPow isPD_rho2Q.1 (-(1 / 2)) =
      unitaryY * Matrix.diagonal (fun a => (((ev2 a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * unitaryYᴴ :=
    matCFC_eq_of_unitary_diag isPD_rho2Q.1 unitaryY unitaryY_mul_conjTranspose
      conjTranspose_mul_unitaryY ev2 hdiag2 (fun x => x ^ (-(1 / 2 : ℝ)))
  let evM : Fin 2 → ℝ := fun a => if a = 0 then (9 : ℝ) / 10 else (3 : ℝ) / 2
  have hM_diag : matPow isPD_rho2Q.1 (-(1 / 2)) * rho1Q * matPow isPD_rho2Q.1 (-(1 / 2)) =
      unitaryY * Matrix.diagonal (fun a => ((evM a : ℝ) : ℂ)) * unitaryYᴴ := by
    let Dnh := Matrix.diagonal (fun a : Fin 2 => (((ev2 a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
    let D1 := Matrix.diagonal (fun i : Fin 2 => if i = 0 then ((3 / 4 : ℝ) : ℂ) else ((1 / 4 : ℝ) : ℂ))
    calc matPow isPD_rho2Q.1 (-(1 / 2)) * rho1Q * matPow isPD_rho2Q.1 (-(1 / 2))
        = (unitaryY * Dnh * unitaryYᴴ) * (unitaryY * D1 * unitaryYᴴ) * (unitaryY * Dnh * unitaryYᴴ) := by
          rw [hpow_nhalf, rho1Q_unitaryY_diag]
      _ = unitaryY * (Dnh * (unitaryYᴴ * unitaryY) * D1 * (unitaryYᴴ * unitaryY) * Dnh) * unitaryYᴴ := by
          simp only [Matrix.mul_assoc]
      _ = unitaryY * (Dnh * D1 * Dnh) * unitaryYᴴ := by
          rw [conjTranspose_mul_unitaryY, Matrix.mul_one, Matrix.mul_one]
      _ = unitaryY * Matrix.diagonal (fun a => ((evM a : ℝ) : ℂ)) * unitaryYᴴ := by
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Dnh, D1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
            fin_cases i
            · change (((ev2 0) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (if (0 : Fin 2) = 0 then ((3 / 4 : ℝ) : ℂ) else ((1 / 4 : ℝ) : ℂ)) *
                (((ev2 0) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = ((evM 0 : ℝ) : ℂ)
              simp only [ev2, evM, ↓reduceIte]
              have h0 : ((5 : ℝ) / 6) ^ (-(1 / 2 : ℝ)) * (3 / 4) * ((5 : ℝ) / 6) ^ (-(1 / 2 : ℝ)) =
                  (9 : ℝ) / 10 := by
                have hmul : ((5 : ℝ) / 6) ^ (-(1 / 2 : ℝ)) * ((5 : ℝ) / 6) ^ (-(1 / 2 : ℝ)) =
                    ((5 : ℝ) / 6) ^ (-1 : ℝ) := by
                  rw [← Real.rpow_add (by norm_num)]
                  norm_num
                calc ((5 : ℝ) / 6) ^ (-(1 / 2 : ℝ)) * (3 / 4) * ((5 : ℝ) / 6) ^ (-(1 / 2 : ℝ))
                    = (((5 : ℝ) / 6) ^ (-(1 / 2 : ℝ)) * ((5 : ℝ) / 6) ^ (-(1 / 2 : ℝ))) * (3 / 4) := by ring
                  _ = ((5 : ℝ) / 6) ^ (-1 : ℝ) * (3 / 4) := by rw [hmul]
                  _ = (9 : ℝ) / 10 := by rw [Real.rpow_neg_one]; norm_num
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, h0]
            · change (((ev2 1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (if (1 : Fin 2) = 0 then ((3 / 4 : ℝ) : ℂ) else ((1 / 4 : ℝ) : ℂ)) *
                (((ev2 1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = ((evM 1 : ℝ) : ℂ)
              simp only [ev2, evM, fin2_one_ne_zero, ↓reduceIte]
              have h1 : ((1 : ℝ) / 6) ^ (-(1 / 2 : ℝ)) * (1 / 4) * ((1 : ℝ) / 6) ^ (-(1 / 2 : ℝ)) =
                  (3 : ℝ) / 2 := by
                have hmul : ((1 : ℝ) / 6) ^ (-(1 / 2 : ℝ)) * ((1 : ℝ) / 6) ^ (-(1 / 2 : ℝ)) =
                    ((1 : ℝ) / 6) ^ (-1 : ℝ) := by
                  rw [← Real.rpow_add (by norm_num)]
                  norm_num
                calc ((1 : ℝ) / 6) ^ (-(1 / 2 : ℝ)) * (1 / 4) * ((1 : ℝ) / 6) ^ (-(1 / 2 : ℝ))
                    = (((1 : ℝ) / 6) ^ (-(1 / 2 : ℝ)) * ((1 : ℝ) / 6) ^ (-(1 / 2 : ℝ))) * (1 / 4) := by ring
                  _ = ((1 : ℝ) / 6) ^ (-1 : ℝ) * (1 / 4) := by rw [hmul]
                  _ = (3 : ℝ) / 2 := by rw [Real.rpow_neg_one]; norm_num
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, h1]
          · simp [Dnh, D1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hij]
  let hM_pd := isPD_conj_hermitian_inv (isHermitian_matPow isPD_rho2Q.1 (-(1 / 2)))
    (self_mul_matPow_neg isPD_rho2Q (1 / 2)) isPD_rho1Q
  have hMs : matPow hM_pd.1 s =
      unitaryY * Matrix.diagonal (fun a => (((evM a) ^ s : ℝ) : ℂ)) * unitaryYᴴ :=
    matCFC_eq_of_unitary_diag hM_pd.1 unitaryY unitaryY_mul_conjTranspose
      conjTranspose_mul_unitaryY evM hM_diag (fun x => x ^ s)
  let Dh := Matrix.diagonal (fun a : Fin 2 => (((ev2 a) ^ (1 / 2 : ℝ) : ℝ) : ℂ))
  let DMs := Matrix.diagonal (fun a : Fin 2 => (((evM a) ^ s : ℝ) : ℂ))
  calc matPow isPD_rho2Q.1 (1 / 2) * matPow hM_pd.1 s * matPow isPD_rho2Q.1 (1 / 2)
      = (unitaryY * Dh * unitaryYᴴ) * (unitaryY * DMs * unitaryYᴴ) * (unitaryY * Dh * unitaryYᴴ) := by
        rw [hpow_half, hMs]
    _ = unitaryY * (Dh * (unitaryYᴴ * unitaryY) * DMs * (unitaryYᴴ * unitaryY) * Dh) * unitaryYᴴ := by
        simp only [Matrix.mul_assoc]
    _ = unitaryY * (Dh * DMs * Dh) * unitaryYᴴ := by
        rw [conjTranspose_mul_unitaryY, Matrix.mul_one, Matrix.mul_one]
    _ = unitaryY * Matrix.diagonal (fun a => ((rEig s a : ℝ) : ℂ)) * unitaryYᴴ := by
        congr 2
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Dh, DMs, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
          fin_cases i
          · change (((ev2 0) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((evM 0) ^ s : ℝ) : ℂ) *
              (((ev2 0) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = ((rEig s 0 : ℝ) : ℂ)
            simp only [ev2, evM, rEig, ↓reduceIte]
            have h0 : ((5 : ℝ) / 6) ^ (1 / 2 : ℝ) * ((9 : ℝ) / 10) ^ s * ((5 : ℝ) / 6) ^ (1 / 2 : ℝ) =
                ((5 : ℝ) / 6) ^ (1 - s) * ((3 : ℝ) / 4) ^ s := by
              have hhalf : ((5 : ℝ) / 6) ^ (1 / 2 : ℝ) * ((5 : ℝ) / 6) ^ (1 / 2 : ℝ) = (5 : ℝ) / 6 := by
                rw [← Real.rpow_add (by norm_num)]; norm_num
              have hratio : (9 : ℝ) / 10 = ((3 : ℝ) / 4) / ((5 : ℝ) / 6) := by norm_num
              calc ((5 : ℝ) / 6) ^ (1 / 2 : ℝ) * ((9 : ℝ) / 10) ^ s * ((5 : ℝ) / 6) ^ (1 / 2 : ℝ)
                  = (((5 : ℝ) / 6) ^ (1 / 2 : ℝ) * ((5 : ℝ) / 6) ^ (1 / 2 : ℝ)) * ((9 : ℝ) / 10) ^ s := by ring
                _ = ((5 : ℝ) / 6) * (((3 : ℝ) / 4) ^ s / ((5 : ℝ) / 6) ^ s) := by
                    rw [hhalf, hratio, Real.div_rpow (by norm_num) (by norm_num)]
                _ = (((5 : ℝ) / 6) ^ (1 : ℝ) / ((5 : ℝ) / 6) ^ s) * ((3 : ℝ) / 4) ^ s := by
                    rw [Real.rpow_one]; ring
                _ = ((5 : ℝ) / 6) ^ (1 - s) * ((3 : ℝ) / 4) ^ s := by
                    rw [← Real.rpow_sub (by norm_num)]
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, h0]
          · change (((ev2 1) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((evM 1) ^ s : ℝ) : ℂ) *
              (((ev2 1) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = ((rEig s 1 : ℝ) : ℂ)
            simp only [ev2, evM, rEig, fin2_one_ne_zero, ↓reduceIte]
            have h1 : ((1 : ℝ) / 6) ^ (1 / 2 : ℝ) * ((3 : ℝ) / 2) ^ s * ((1 : ℝ) / 6) ^ (1 / 2 : ℝ) =
                ((1 : ℝ) / 6) ^ (1 - s) * ((1 : ℝ) / 4) ^ s := by
              have hhalf : ((1 : ℝ) / 6) ^ (1 / 2 : ℝ) * ((1 : ℝ) / 6) ^ (1 / 2 : ℝ) = (1 : ℝ) / 6 := by
                rw [← Real.rpow_add (by norm_num)]; norm_num
              have hratio : (3 : ℝ) / 2 = ((1 : ℝ) / 4) / ((1 : ℝ) / 6) := by norm_num
              calc ((1 : ℝ) / 6) ^ (1 / 2 : ℝ) * ((3 : ℝ) / 2) ^ s * ((1 : ℝ) / 6) ^ (1 / 2 : ℝ)
                  = (((1 : ℝ) / 6) ^ (1 / 2 : ℝ) * ((1 : ℝ) / 6) ^ (1 / 2 : ℝ)) * ((3 : ℝ) / 2) ^ s := by ring
                _ = ((1 : ℝ) / 6) * (((1 : ℝ) / 4) ^ s / ((1 : ℝ) / 6) ^ s) := by
                    rw [hhalf, hratio, Real.div_rpow (by norm_num) (by norm_num)]
                _ = (((1 : ℝ) / 6) ^ (1 : ℝ) / ((1 : ℝ) / 6) ^ s) * ((1 : ℝ) / 4) ^ s := by
                    rw [Real.rpow_one]; ring
                _ = ((1 : ℝ) / 6) ^ (1 - s) * ((1 : ℝ) / 4) ^ s := by
                    rw [← Real.rpow_sub (by norm_num)]
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, h1]
        · simp [Dh, DMs, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hij]

lemma rEig_sum_pos_and_le_one {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < rEig s 0 + rEig s 1 ∧ rEig s 0 + rEig s 1 ≤ 1 := by
  refine ⟨add_pos (rEig_pos s 0) (rEig_pos s 1), ?_⟩
  have h0 : rEig s 0 ≤ (1 - s) * (5 / 6) + s * (3 / 4) := by
    simpa [rEig] using rpow_weighted_am_gm (a := (5 : ℝ) / 6) (b := (3 : ℝ) / 4)
      (w₁ := 1 - s) (w₂ := s) (by norm_num) (by norm_num) (by linarith [hs.2]) hs.1 (by ring)
  have h1 : rEig s 1 ≤ (1 - s) * (1 / 6) + s * (1 / 4) := by
    simpa [rEig] using rpow_weighted_am_gm (a := (1 : ℝ) / 6) (b := (1 : ℝ) / 4)
      (w₁ := 1 - s) (w₂ := s) (by norm_num) (by norm_num) (by linarith [hs.2]) hs.1 (by ring)
  linarith

lemma rEig_ge_one_sixth {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (a : Fin 2) :
    (1 : ℝ) / 6 ≤ rEig s a := by
  have h1 : (1 : ℝ) / 6 = ((1 : ℝ) / 6) ^ (1 - s) * ((1 : ℝ) / 6) ^ s := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  fin_cases a
  · change (1 : ℝ) / 6 ≤ rEig s 0
    simp only [rEig, ↓reduceIte]
    conv_lhs => rw [h1]
    exact mul_le_mul
      (Real.rpow_le_rpow (by norm_num) (by norm_num : (1 : ℝ) / 6 ≤ 5 / 6) (by linarith [hs.2]))
      (Real.rpow_le_rpow (by norm_num) (by norm_num : (1 : ℝ) / 6 ≤ 3 / 4) hs.1)
      (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
  · change (1 : ℝ) / 6 ≤ rEig s 1
    simp only [rEig, fin2_one_ne_zero, ↓reduceIte]
    conv_lhs => rw [h1]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) (by norm_num : (1 : ℝ) / 6 ≤ 1 / 4) hs.1)
      (Real.rpow_nonneg (by norm_num) _)

/-- Normalized `R_s` probability distribution `p̂_a(s) = rEig s a / (rEig s 0 + rEig s 1)`. -/
def pHat (s : ℝ) (a : Fin 2) : ℝ :=
  rEig s a / (rEig s 0 + rEig s 1)

lemma pHat_bounds {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (3 : ℝ) / 4 ≤ pHat s 0 ∧ pHat s 0 ≤ (5 : ℝ) / 6 ∧
    pHat s 1 = 1 - pHat s 0 ∧
    (∀ a : Fin 2, (1 : ℝ) / 6 ≤ pHat s a ∧ pHat s a ≤ 1) := by
  have hsum_pos : 0 < rEig s 0 + rEig s 1 := add_pos (rEig_pos s 0) (rEig_pos s 1)
  have hr1_pos : 0 < rEig s 1 := rEig_pos s 1
  have hratio_eq : rEig s 0 = ((5 : ℝ) ^ (1 - s) * (3 : ℝ) ^ s) * rEig s 1 := by
    simp only [rEig, fin2_one_ne_zero, ↓reduceIte]
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num),
      Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num)]
    simp only [Real.one_rpow]
    have h6 : (6 : ℝ) ^ (1 - s) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
    have h4 : (4 : ℝ) ^ s ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
    field_simp [h6, h4]
  have hpow_ge : (3 : ℝ) ≤ (5 : ℝ) ^ (1 - s) * (3 : ℝ) ^ s := by
    have h3 : (3 : ℝ) = (3 : ℝ) ^ (1 - s) * (3 : ℝ) ^ s := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    conv_lhs => rw [h3]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by norm_num) (by norm_num : (3 : ℝ) ≤ 5) (by linarith [hs.2]))
      (Real.rpow_nonneg (by norm_num) _)
  have hpow_le : (5 : ℝ) ^ (1 - s) * (3 : ℝ) ^ s ≤ (5 : ℝ) := by
    have h5 : (5 : ℝ) = (5 : ℝ) ^ (1 - s) * (5 : ℝ) ^ s := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    conv_rhs => rw [h5]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) (by norm_num : (3 : ℝ) ≤ 5) hs.1)
      (Real.rpow_nonneg (by norm_num) _)
  have hr_ge : 3 * rEig s 1 ≤ rEig s 0 := by
    rw [hratio_eq]; exact mul_le_mul_of_nonneg_right hpow_ge (le_of_lt hr1_pos)
  have hr_le : rEig s 0 ≤ 5 * rEig s 1 := by
    rw [hratio_eq]; exact mul_le_mul_of_nonneg_right hpow_le (le_of_lt hr1_pos)
  have hp0_ge : (3 : ℝ) / 4 ≤ pHat s 0 := by
    unfold pHat
    rw [le_div_iff₀ hsum_pos]
    linarith
  have hp0_le : pHat s 0 ≤ (5 : ℝ) / 6 := by
    unfold pHat
    rw [div_le_iff₀ hsum_pos]
    linarith
  have hp1_eq : pHat s 1 = 1 - pHat s 0 := by
    unfold pHat
    field_simp [ne_of_gt hsum_pos]
    ring
  refine ⟨hp0_ge, hp0_le, hp1_eq, fun a => ?_⟩
  fin_cases a
  · change (1 : ℝ) / 6 ≤ pHat s 0 ∧ pHat s 0 ≤ 1
    exact ⟨by linarith, by linarith⟩
  · change (1 : ℝ) / 6 ≤ pHat s 1 ∧ pHat s 1 ≤ 1
    rw [hp1_eq]
    exact ⟨by linarith, by linarith⟩

/-- Reusable monotonicity of negative binary entropy `x log x + (1-x) log(1-x)` on `[3/4, 5/6]`. -/
lemma neg_binary_entropy_ge_tau1 {p₀ : ℝ} (hlo : (3 : ℝ) / 4 ≤ p₀) (hhi : p₀ ≤ (5 : ℝ) / 6) :
    tau1_const ≤ p₀ * Real.log p₀ + (1 - p₀) * Real.log (1 - p₀) := by
  unfold tau1_const
  let η : ℝ → ℝ := fun x => x * Real.log x + (1 - x) * Real.log (1 - x)
  let η' : ℝ → ℝ := fun x => Real.log x - Real.log (1 - x)
  have h0 : η ((3 : ℝ) / 4) ≤ η p₀ := by
    refine le_of_hasDerivAt_nonneg (f := η) (f' := η') hlo (fun x hx => ?_) (fun x hx => ?_)
    · have hxp : 0 < x := by linarith [hx.1]
      have hxm : 0 < 1 - x := by linarith [hx.2, hhi]
      have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x :=
        hasDerivAt_congr_eq ((hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hxp)))
          (fun t => by simp) (by simp [ne_of_gt hxp])
      have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - x) + 1)) x := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
          hasDerivAt_congr_eq ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
            (fun t => by simp) (by ring)
        have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - x)⁻¹) x :=
          hasDerivAt_congr_eq ((Real.hasDerivAt_log (ne_of_gt hxm)).comp x hsub)
            (fun _ => rfl) (by ring)
        exact hasDerivAt_congr_eq (hsub.mul hlog) (fun _ => rfl)
          (by field_simp [ne_of_gt hxm]; ring)
      exact hasDerivAt_congr_eq (hd1.add hd2) (fun t => by simp [η]) (by unfold η'; ring)
    · unfold η'
      have hxm : 0 < 1 - x := by linarith [hx.2, hhi]
      have hlt : 1 - x ≤ x := by linarith [hx.1]
      linarith [Real.log_le_log hxm hlt]
  convert h0 using 1
  unfold η
  norm_num

lemma pHat_neg_entropy_ge_tau1 {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    tau1_const ≤ ∑ a : Fin 2, pHat s a * Real.log (pHat s a) := by
  have hb := pHat_bounds hs
  rw [Fin.sum_univ_two, hb.2.2.1]
  exact neg_binary_entropy_ge_tau1 hb.1 hb.2.1

/-! ### Three Structural Properties of `G_t = Q #_t P`: Transpose Symmetry, Determinant, Spectrum -/

/-- If Hermitian `A` is transpose-symmetric (`Aᵀ = A`), then `matCFC hA f` is transpose-symmetric. -/
lemma matCFC_transpose_eq_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hAT : Aᵀ = A) (f : ℝ → ℝ) :
    (matCFC hA f)ᵀ = matCFC hA f := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let V : Matrix (Fin d) (Fin d) ℂ := Uᴴᵀ
  have hconj : Vᴴ = Uᵀ := by
    ext i j; simp [V, conjTranspose_apply, transpose_apply]
  have hVV : V * Vᴴ = 1 := by
    have h := congrArg Matrix.transpose (eigenvectorUnitary_mul_conjTranspose hA)
    simpa [V, hconj, U, transpose_mul, transpose_one] using h
  have hVhV : Vᴴ * V = 1 := by
    have h := congrArg Matrix.transpose (conjTranspose_mul_eigenvectorUnitary hA)
    simpa [V, hconj, U, transpose_mul, transpose_one] using h
  have hdiag : A = V * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Vᴴ := by
    have h := congrArg Matrix.transpose (spectral_decomp_eq hA)
    rw [hAT] at h
    simpa [V, hconj, U, transpose_mul, diagonal_transpose, Matrix.mul_assoc] using h.symm
  have heq := matCFC_eq_of_unitary_diag hA V hVV hVhV hA.eigenvalues hdiag f
  conv_lhs => unfold matCFC
  rw [heq]
  simp only [transpose_mul, diagonal_transpose, V, hconj, U, Matrix.mul_assoc]

lemma P_alt_transpose : P_altᵀ = P_alt := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P_alt, pauliZ, mat2, transpose_apply] <;> ring

lemma Q_alt_transpose : Q_altᵀ = Q_alt := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q_alt, pauliX, mat2, transpose_apply]

lemma altGeomMean_transpose (t : ℝ) : (altGeomMean t)ᵀ = altGeomMean t := by
  unfold altGeomMean geomMean
  have hQhT : (matPow isPD_Q_alt.1 (1 / 2))ᵀ = matPow isPD_Q_alt.1 (1 / 2) :=
    matCFC_transpose_eq_self isPD_Q_alt.1 Q_alt_transpose _
  have hQnhT : (matPow isPD_Q_alt.1 (-(1 / 2)))ᵀ = matPow isPD_Q_alt.1 (-(1 / 2)) :=
    matCFC_transpose_eq_self isPD_Q_alt.1 Q_alt_transpose _
  let hM := isPD_conj_hermitian_inv (isHermitian_matPow isPD_Q_alt.1 (-(1 / 2)))
    (self_mul_matPow_neg isPD_Q_alt (1 / 2)) isPD_P_alt
  have hMT : (matPow isPD_Q_alt.1 (-(1 / 2)) * P_alt * matPow isPD_Q_alt.1 (-(1 / 2)))ᵀ =
      matPow isPD_Q_alt.1 (-(1 / 2)) * P_alt * matPow isPD_Q_alt.1 (-(1 / 2)) := by
    simp only [transpose_mul, hQnhT, P_alt_transpose, Matrix.mul_assoc]
  have hMtT : (matPow hM.1 t)ᵀ = matPow hM.1 t :=
    matCFC_transpose_eq_self hM.1 hMT _
  simp only [transpose_mul, hQhT, hMtT, Matrix.mul_assoc]

lemma matLog_altGeomMean_transpose (t : ℝ) :
    (matLog (isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t).1)ᵀ =
    matLog (isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t).1 :=
  matCFC_transpose_eq_self (isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t).1
    (altGeomMean_transpose t) Real.log

lemma trace_pauliY_mul_of_transpose_eq {L : Matrix (Fin 2) (Fin 2) ℂ} (hLT : Lᵀ = L) :
    Matrix.trace (pauliY * L) = 0 := by
  have h01 : L 1 0 = L 0 1 := by
    have h := congrFun (congrFun hLT 0) 1
    simpa [transpose_apply] using h
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, pauliY, mat2, h01]

lemma det_of_isHermitian_eq_ofReal_re {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A.det = ((A.det.re : ℝ) : ℂ) := by
  rw [det_eq_prod_eigenvalues_complex hA]
  have hcast : (∏ i : Fin d, ((hA.eigenvalues i : ℝ) : ℂ)) =
      (((∏ i : Fin d, hA.eigenvalues i : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]

lemma det_P_alt_re : P_alt.det.re = (399 : ℝ) / 1600 := by
  rw [Matrix.det_fin_two]
  simp [P_alt, pauliZ, mat2]
  norm_num

lemma det_Q_alt_re : Q_alt.det.re = (399 : ℝ) / 1600 := by
  rw [Matrix.det_fin_two]
  simp [Q_alt, pauliX, mat2]
  norm_num

/-- Determinant of `G_t = Q #_t P` is identically `399 / 1600` for every `t : ℝ`. -/
lemma det_altGeomMean_re (t : ℝ) : (altGeomMean t).det.re = (399 : ℝ) / 1600 := by
  unfold altGeomMean geomMean
  let Qh := matPow isPD_Q_alt.1 (1 / 2)
  let Qnh := matPow isPD_Q_alt.1 (-(1 / 2))
  let hM := isPD_conj_hermitian_inv (isHermitian_matPow isPD_Q_alt.1 (-(1 / 2)))
    (self_mul_matPow_neg isPD_Q_alt (1 / 2)) isPD_P_alt
  have hdetQh_c : Qh.det = ((Qh.det.re : ℝ) : ℂ) :=
    det_of_isHermitian_eq_ofReal_re (isHermitian_matPow isPD_Q_alt.1 (1 / 2))
  have hdetQnh_c : Qnh.det = ((Qnh.det.re : ℝ) : ℂ) :=
    det_of_isHermitian_eq_ofReal_re (isHermitian_matPow isPD_Q_alt.1 (-(1 / 2)))
  have hdetP_c : P_alt.det = ((P_alt.det.re : ℝ) : ℂ) :=
    det_of_isHermitian_eq_ofReal_re isPD_P_alt.1
  have hdetMt_c : (matPow hM.1 t).det = (((matPow hM.1 t).det.re : ℝ) : ℂ) :=
    det_of_isHermitian_eq_ofReal_re (isHermitian_matPow hM.1 t)
  have hdetQh_re : Qh.det.re = ((399 : ℝ) / 1600) ^ (1 / 2 : ℝ) := by
    rw [det_matPow_re isPD_Q_alt (1 / 2), det_Q_alt_re]
  have hdetQnh_re : Qnh.det.re = ((399 : ℝ) / 1600) ^ (-(1 / 2 : ℝ)) := by
    rw [det_matPow_re isPD_Q_alt (-(1 / 2)), det_Q_alt_re]
  have hdetM_re : (Qnh * P_alt * Qnh).det.re = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, hdetQnh_c, hdetP_c]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re, hdetQnh_re, det_P_alt_re]
    have hmul : ((399 : ℝ) / 1600) ^ (-(1 / 2 : ℝ)) * ((399 : ℝ) / 1600) *
        ((399 : ℝ) / 1600) ^ (-(1 / 2 : ℝ)) =
        (((399 : ℝ) / 1600) ^ (-(1 / 2 : ℝ)) * ((399 : ℝ) / 1600) ^ (-(1 / 2 : ℝ))) *
          ((399 : ℝ) / 1600) := by ring
    rw [hmul, ← Real.rpow_add (by norm_num)]
    norm_num
  have hdetMt_re : (matPow hM.1 t).det.re = 1 := by
    rw [det_matPow_re hM t, hdetM_re, Real.one_rpow]
  rw [Matrix.det_mul, Matrix.det_mul, hdetQh_c, hdetMt_c]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re, hdetQh_re, hdetMt_re, mul_one]
  rw [← Real.rpow_add (by norm_num)]
  norm_num

/-- `Tr(matLog G_t).re = log(399 / 1600) = 2 * g_const` for all `t : ℝ`. -/
lemma trace_matLog_altGeomMean_re (t : ℝ) :
    (Matrix.trace (matLog (isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t).1)).re =
    2 * g_const := by
  have h := trace_matLog_eq_log_det (isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t)
  change (Matrix.trace (matLog (isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t).1)).re =
    Real.log ((altGeomMean t).det.re) at h
  rw [h, det_altGeomMean_re t]
  unfold g_const
  ring

/-- Exact overlap identity: for ANY `Y`-basis probability vector `(p₀, 1 - p₀)`,
    `∑_{a,b} p_a ‖(U_Yᴴ V_t)_{ab}‖² log(μ_b(G_t)) = g_const`! -/
lemma overlap_log_altGeomMean_eq_g (p₀ : ℝ) (t : ℝ) :
    let hGt := isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t
    let Vt : Matrix (Fin 2) (Fin 2) ℂ := hGt.1.eigenvectorUnitary
    let p : Fin 2 → ℝ := fun a => if a = 0 then p₀ else 1 - p₀
    (∑ a : Fin 2, ∑ b : Fin 2,
      Complex.normSq ((unitaryYᴴ * Vt) a b) * p a * Real.log (hGt.1.eigenvalues b)) = g_const := by
  intro hGt Vt p
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    unitaryY * Matrix.diagonal (fun a : Fin 2 => ((p a : ℝ) : ℂ)) * unitaryYᴴ
  have hA_eq : A = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (((2 * p₀ - 1) / 2 : ℝ) : ℂ) • pauliY := by
    unfold A p
    have hd : (fun a : Fin 2 => ((if a = 0 then p₀ else 1 - p₀ : ℝ) : ℂ)) =
        (fun a : Fin 2 => if a = 0 then ((p₀ : ℝ) : ℂ) else (((1 - p₀ : ℝ)) : ℂ)) := by
      ext a; fin_cases a <;> simp
    rw [hd, unitaryY_diag_eq p₀ (1 - p₀)]
    have hsum : (p₀ + (1 - p₀)) / 2 = (1 / 2 : ℝ) := by ring
    have hdiff : (p₀ - (1 - p₀)) / 2 = (2 * p₀ - 1) / 2 := by ring
    rw [hsum, hdiff]
  have htr1 : (Matrix.trace (A * matLog hGt.1)).re =
      ∑ a : Fin 2, ∑ b : Fin 2,
        Complex.normSq ((unitaryYᴴ * Vt) a b) * p a * Real.log (hGt.1.eigenvalues b) := by
    simpa [A, matLog, matCFC, Vt] using
      trace_unitary_diag_mul_re unitaryY Vt p (fun b => Real.log (hGt.1.eigenvalues b))
  rw [← htr1, hA_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    trace_pauliY_mul_of_transpose_eq (matLog_altGeomMean_transpose t), smul_zero, sub_zero]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [trace_matLog_altGeomMean_re t]
  ring

/-! ### Eigenvalue Bounds `1/6 ≤ μ_b(G_t) ≤ 1` Without General Löwner–Heinz -/

/-- Equivalence between scalar Loewner sandwich `a • 1 ≼ₗ A ≼ₗ b • 1` and eigenvalue bounds. -/
lemma eigenvalues_mem_iff_scalar_loewner {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (a b : ℝ) :
    (∀ i : Fin d, a ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ b) ↔
    (((a : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≼ₗ A ∧
      A ≼ₗ ((b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  have hA_id : A = matCFC hA (fun x => x) := (matCFC_id hA).symm
  have h1_id : (1 : Matrix (Fin d) (Fin d) ℂ) = matCFC hA (fun _ => 1) := (matCFC_const_one hA).symm
  constructor
  · intro hev
    constructor
    · rw [LoewnerLE]
      have hsub : A - ((a : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
          matCFC hA (fun x => x - a) := by
        conv_lhs => rw [hA_id, h1_id]
        unfold matCFC
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      rw [hsub]
      exact isPSD_matCFC hA fun i => sub_nonneg.mpr (hev i).1
    · rw [LoewnerLE]
      have hsub : ((b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A =
          matCFC hA (fun x => b - x) := by
        conv_lhs => rw [hA_id, h1_id]
        unfold matCFC
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      rw [hsub]
      exact isPSD_matCFC hA fun i => sub_nonneg.mpr (hev i).2
  · rintro ⟨ha, hb⟩ i
    let v : Fin d → ℂ := fun k => U k i
    have hv_norm : (vecQuad 1 v).re = 1 := by
      have hii := congrFun (congrFun (conjTranspose_mul_eigenvectorUnitary hA) i) i
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hii
      unfold vecQuad
      simp only [one_mulVec, dotProduct, Pi.star_apply, v]
      rw [hii, Complex.one_re]
    have hv_A : (vecQuad A v).re = hA.eigenvalues i := by
      have hcol : v = U *ᵥ Pi.single i 1 := by ext k; simp [v, mulVec]
      have hspec := spectral_decomp_eq hA
      have hAv : A *ᵥ v = ((hA.eigenvalues i : ℝ) : ℂ) • v := by
        calc A *ᵥ v
            = (U * Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) * Uᴴ) *ᵥ
                (U *ᵥ Pi.single i 1) := by
              rw [hcol]; exact congrFun (congrArg mulVec hspec.symm) _
          _ = U *ᵥ (Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) *ᵥ
                ((Uᴴ * U) *ᵥ Pi.single i 1)) := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
          _ = ((hA.eigenvalues i : ℝ) : ℂ) • v := by
              rw [show Uᴴ * U = 1 from conjTranspose_mul_eigenvectorUnitary hA, one_mulVec]
              have h2 : Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) *ᵥ Pi.single i 1 =
                  ((hA.eigenvalues i : ℝ) : ℂ) • Pi.single i 1 := by
                ext j
                by_cases hji : j = i
                · subst hji; simp [mulVec_single]
                · simp [mulVec_single, hji]
              rw [h2, mulVec_smul, ← hcol]
      unfold vecQuad
      rw [hAv, dotProduct_smul, smul_eq_mul]
      have h1 : star v ⬝ᵥ v = vecQuad 1 v := by simp [vecQuad]
      rw [h1]
      have h1im : (vecQuad 1 v).im = 0 := vecQuad_im_zero_of_hermitian isHermitian_one v
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hv_norm, h1im]
      ring
    have hqa := ha.2 v
    rw [vecQuad_sub, Complex.sub_re, hv_A, vecQuad_smul_real, hv_norm, mul_one] at hqa
    have hqb := hb.2 v
    rw [vecQuad_sub, Complex.sub_re, hv_A, vecQuad_smul_real, hv_norm, mul_one] at hqb
    exact ⟨by linarith, by linarith⟩

lemma P_alt_scalar_sandwich :
    ((19 / 40 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≼ₗ P_alt ∧
    P_alt ≼ₗ ((21 / 40 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor
  · rw [LoewnerLE]
    have hdiag : P_alt - ((19 / 40 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal (fun i : Fin 2 =>
          ((if i = 0 then (1 / 20 : ℝ) else (0 : ℝ) : ℝ) : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P_alt, pauliZ, mat2] <;> norm_num
    rw [hdiag]
    refine isPSD_diagonal_real fun i => ?_
    fin_cases i <;> norm_num
  · rw [LoewnerLE]
    have hdiag : ((21 / 40 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P_alt =
        Matrix.diagonal (fun i : Fin 2 =>
          ((if i = 0 then (0 : ℝ) else (1 / 20 : ℝ) : ℝ) : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P_alt, pauliZ, mat2] <;> norm_num
    rw [hdiag]
    refine isPSD_diagonal_real fun i => ?_
    fin_cases i <;> norm_num

private lemma LoewnerLE.smul_real_const {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {A B : Matrix (Fin d) (Fin d) ℂ} (h : A ≼ₗ B) :
    ((c : ℝ) : ℂ) • A ≼ₗ ((c : ℝ) : ℂ) • B := by
  rw [LoewnerLE, ← smul_sub]
  exact h.smul_real hc

lemma Q_alt_scalar_sandwich :
    ((19 / 40 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≼ₗ Q_alt ∧
    Q_alt ≼ₗ ((21 / 40 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor
  · rw [LoewnerLE]
    let M : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of (fun _ _ => 1)
    have hfac : Q_alt - ((19 / 40 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        ((1 / 40 : ℝ) : ℂ) • (M * Mᴴ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q_alt, pauliX, mat2, M, Matrix.mul_apply, conjTranspose_apply] <;> norm_num
    rw [hfac]
    exact (isPSD_mul_conjTranspose M).smul_real (by norm_num)
  · rw [LoewnerLE]
    let M : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of (fun i _ => if i = 0 then 1 else -1)
    have hfac : ((21 / 40 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Q_alt =
        ((1 / 40 : ℝ) : ℂ) • (M * Mᴴ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q_alt, pauliX, mat2, M, Matrix.mul_apply, conjTranspose_apply] <;> norm_num
    rw [hfac]
    exact (isPSD_mul_conjTranspose M).smul_real (by norm_num)

/-- Every eigenvalue of `G_t = Q #_t P` for `t ∈ [0, 1]` lies in `[361/840, 441/760] ⊂ [1/6, 1]`. -/
lemma altGeomMean_eigenvalues_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (b : Fin 2) :
    (1 : ℝ) / 6 ≤ (isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t).1.eigenvalues b ∧
    (isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t).1.eigenvalues b ≤ 1 := by
  have hP := P_alt_scalar_sandwich
  have hQ := Q_alt_scalar_sandwich
  let Qnh := matPow isPD_Q_alt.1 (-(1 / 2))
  let Qh := matPow isPD_Q_alt.1 (1 / 2)
  have hQnhH : Qnh.IsHermitian := isHermitian_matPow isPD_Q_alt.1 _
  have hQhH : Qh.IsHermitian := isHermitian_matPow isPD_Q_alt.1 _
  have hQinv_ev : ∀ i : Fin 2, (40 : ℝ) / 21 ≤ (isHermitian_matPow isPD_Q_alt.1 (-1)).eigenvalues i ∧
      (isHermitian_matPow isPD_Q_alt.1 (-1)).eigenvalues i ≤ (40 : ℝ) / 19 := by
    have hQev := (eigenvalues_mem_iff_scalar_loewner isPD_Q_alt.1 (19 / 40) (21 / 40)).mpr hQ
    have hQinv_loew : ((40 / 21 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≼ₗ matPow isPD_Q_alt.1 (-1) ∧
        matPow isPD_Q_alt.1 (-1) ≼ₗ ((40 / 19 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have h1_id : (1 : Matrix (Fin 2) (Fin 2) ℂ) = matCFC isPD_Q_alt.1 (fun _ => 1) :=
        (matCFC_const_one isPD_Q_alt.1).symm
      constructor
      · rw [LoewnerLE]
        have hsub : matPow isPD_Q_alt.1 (-1) - ((40 / 21 : ℝ) : ℂ) • 1 =
            matCFC isPD_Q_alt.1 (fun x => x ^ (-1 : ℝ) - 40 / 21) := by
          conv_lhs => rw [h1_id]
          unfold matPow matCFC
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
        rw [hsub]
        refine isPSD_matCFC isPD_Q_alt.1 fun i => ?_
        rw [Real.rpow_neg_one]
        have hi := hQev i
        have hpos : 0 < isPD_Q_alt.1.eigenvalues i := by linarith
        rw [sub_nonneg, show (40 : ℝ) / 21 = ((21 : ℝ) / 40)⁻¹ by norm_num]
        exact inv_anti₀ hpos hi.2
      · rw [LoewnerLE]
        have hsub : ((40 / 19 : ℝ) : ℂ) • 1 - matPow isPD_Q_alt.1 (-1) =
            matCFC isPD_Q_alt.1 (fun x => 40 / 19 - x ^ (-1 : ℝ)) := by
          conv_lhs => rw [h1_id]
          unfold matPow matCFC
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
        rw [hsub]
        refine isPSD_matCFC isPD_Q_alt.1 fun i => ?_
        rw [Real.rpow_neg_one]
        have hi := hQev i
        rw [sub_nonneg, show (40 : ℝ) / 19 = ((19 : ℝ) / 40)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) hi.1
    exact (eigenvalues_mem_iff_scalar_loewner _ _ _).mpr hQinv_loew
  have hQinv_sand := (eigenvalues_mem_iff_scalar_loewner _ _ _).mp hQinv_ev
  have hQnh_sq : Qnh * 1 * Qnhᴴ = matPow isPD_Q_alt.1 (-1) := by
    rw [Matrix.mul_one, hQnhH.eq]
    unfold Qnh
    rw [matPow_add isPD_Q_alt (-(1 / 2)) (-(1 / 2))]
    norm_num
  let hM := isPD_conj_hermitian_inv hQnhH (self_mul_matPow_neg isPD_Q_alt (1 / 2)) isPD_P_alt
  have hM_sand : ((19 / 21 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≼ₗ
      (Qnh * P_alt * Qnh) ∧
      (Qnh * P_alt * Qnh) ≼ₗ ((21 / 19 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hc1 := hP.1.conj Qnh
    have hc2 := hP.2.conj Qnh
    simp only [Matrix.smul_mul, Matrix.mul_smul, hQnh_sq] at hc1 hc2
    rw [hQnhH.eq] at hc1 hc2
    constructor
    · refine LoewnerLE.trans ?_ hc1
      have hs := hQinv_sand.1.smul_real_const (c := 19 / 40) (by norm_num)
      rw [smul_smul] at hs
      have hnum : ((19 / 40 : ℝ) : ℂ) * ((40 / 21 : ℝ) : ℂ) = ((19 / 21 : ℝ) : ℂ) := by norm_num
      rwa [hnum] at hs
    · refine LoewnerLE.trans hc2 ?_
      have hs := hQinv_sand.2.smul_real_const (c := 21 / 40) (by norm_num)
      rw [smul_smul] at hs
      have hnum : ((21 / 40 : ℝ) : ℂ) * ((40 / 19 : ℝ) : ℂ) = ((21 / 19 : ℝ) : ℂ) := by norm_num
      rwa [hnum] at hs
  have hM_ev := (eigenvalues_mem_iff_scalar_loewner hM.1 (19 / 21) (21 / 19)).mpr hM_sand
  have hMt_sand : ((19 / 21 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≼ₗ matPow hM.1 t ∧
      matPow hM.1 t ≼ₗ ((21 / 19 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h1_id : (1 : Matrix (Fin 2) (Fin 2) ℂ) = matCFC hM.1 (fun _ => 1) :=
      (matCFC_const_one hM.1).symm
    constructor
    · rw [LoewnerLE]
      have hsub : matPow hM.1 t - ((19 / 21 : ℝ) : ℂ) • 1 =
          matCFC hM.1 (fun x => x ^ t - 19 / 21) := by
        conv_lhs => rw [h1_id]
        unfold matPow matCFC
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      rw [hsub]
      refine isPSD_matCFC hM.1 fun i => ?_
      have hi := hM_ev i
      have hbase : ((19 : ℝ) / 21) ^ (1 : ℝ) ≤ ((19 : ℝ) / 21) ^ t :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht.2
      rw [Real.rpow_one] at hbase
      have hmono : ((19 : ℝ) / 21) ^ t ≤ (hM.1.eigenvalues i) ^ t :=
        Real.rpow_le_rpow (by norm_num) hi.1 ht.1
      linarith
    · rw [LoewnerLE]
      have hsub : ((21 / 19 : ℝ) : ℂ) • 1 - matPow hM.1 t =
          matCFC hM.1 (fun x => 21 / 19 - x ^ t) := by
        conv_lhs => rw [h1_id]
        unfold matPow matCFC
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      rw [hsub]
      refine isPSD_matCFC hM.1 fun i => ?_
      have hi := hM_ev i
      have hpos : 0 ≤ hM.1.eigenvalues i := by linarith
      have hmono : (hM.1.eigenvalues i) ^ t ≤ ((21 : ℝ) / 19) ^ t :=
        Real.rpow_le_rpow hpos hi.2 ht.1
      have hbase : ((21 : ℝ) / 19) ^ t ≤ ((21 : ℝ) / 19) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.2
      rw [Real.rpow_one] at hbase
      linarith
  have hQh_sq : Qh * 1 * Qhᴴ = Q_alt := by
    rw [Matrix.mul_one, hQhH.eq]
    exact matPow_half_sq isPD_Q_alt
  have hGt_sand : ((361 / 840 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≼ₗ altGeomMean t ∧
      altGeomMean t ≼ₗ ((441 / 760 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hc1 := hMt_sand.1.conj Qh
    have hc2 := hMt_sand.2.conj Qh
    simp only [Matrix.smul_mul, Matrix.mul_smul, hQh_sq] at hc1 hc2
    rw [hQhH.eq] at hc1 hc2
    constructor
    · refine LoewnerLE.trans ?_ hc1
      have hs := hQ.1.smul_real_const (c := 19 / 21) (by norm_num)
      rw [smul_smul] at hs
      have hnum : ((19 / 21 : ℝ) : ℂ) * ((19 / 40 : ℝ) : ℂ) = ((361 / 840 : ℝ) : ℂ) := by norm_num
      rwa [hnum] at hs
    · refine LoewnerLE.trans hc2 ?_
      have hs := hQ.2.smul_real_const (c := 21 / 19) (by norm_num)
      rw [smul_smul] at hs
      have hnum : ((21 / 19 : ℝ) : ℂ) * ((21 / 40 : ℝ) : ℂ) = ((441 / 760 : ℝ) : ℂ) := by norm_num
      rwa [hnum] at hs
  have hGt_ev := (eigenvalues_mem_iff_scalar_loewner
    (isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t).1 (361 / 840) (441 / 760)).mpr hGt_sand b
  exact ⟨by linarith [hGt_ev.1], by linarith [hGt_ev.2]⟩

/-! ## 5. FMVW Direct Bound (X.168) Functional and Uniform Strict Positivity -/

/-- Matrix-level FMVW (X.168) direct-exponent objective functional:
    `(-u r - log Tr(R_s^{1-u} G_t^u)) / (1 - u)` where `R_s = ρ₂ #_s ρ₁`, `G_t = Q #_t P`. -/
def fmvwDirectObj (r s t u : ℝ) : ℝ :=
  (-u * r - Real.log ((Matrix.trace
    (matPow (isPD_geomMean rho2Q rho1Q isPD_rho2Q isPD_rho1Q s).1 (1 - u) *
     matPow (isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t).1 u)).re)) / (1 - u)

/-- Full `sInf`–`sSup` FMVW (X.168) direct bound at exponent `r`. -/
def fmvwDirectBound (r : ℝ) : ℝ :=
  sInf ((fun p : ℝ × ℝ => sSup ((fmvwDirectObj r p.1 p.2) '' Set.Ioo (0 : ℝ) 1)) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))

/-- Key log-trace upper bound `log Tr(R_s^{1-u} G_t^u) ≤ -u d₀ + 2 u²` for `u ∈ [0, 1/20]`. -/
lemma log_trace_null_alt_pow_le {s t u : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ (1 : ℝ) / 20) :
    Real.log ((Matrix.trace
      (matPow (isPD_geomMean rho2Q rho1Q isPD_rho2Q isPD_rho1Q s).1 (1 - u) *
       matPow (isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t).1 u)).re) ≤
    -u * d0_const + 2 * u ^ 2 := by
  let hRs := isPD_geomMean rho2Q rho1Q isPD_rho2Q isPD_rho1Q s
  let hGt := isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t
  let Vt : Matrix (Fin 2) (Fin 2) ℂ := hGt.1.eigenvectorUnitary
  let μ : Fin 2 → ℝ := hGt.1.eigenvalues
  let q_s : ℝ := rEig s 0 + rEig s 1
  have hqs := rEig_sum_pos_and_le_one hs
  have hRs_pow : matPow hRs.1 (1 - u) =
      unitaryY * Matrix.diagonal (fun a => (((rEig s a) ^ (1 - u) : ℝ) : ℂ)) * unitaryYᴴ :=
    matCFC_eq_of_unitary_diag hRs.1 unitaryY unitaryY_mul_conjTranspose
      conjTranspose_mul_unitaryY (rEig s) (nullGeomMean_unitaryY_diag s) (fun x => x ^ (1 - u))
  have htr_eq : (Matrix.trace (matPow hRs.1 (1 - u) * matPow hGt.1 u)).re =
      ∑ a : Fin 2, ∑ b : Fin 2,
        Complex.normSq ((unitaryYᴴ * Vt) a b) * ((rEig s a) ^ (1 - u)) * ((μ b) ^ u) := by
    rw [hRs_pow]
    exact trace_unitary_diag_mul_re unitaryY Vt (fun a => (rEig s a) ^ (1 - u)) (fun b => (μ b) ^ u)
  let w : Fin 2 → Fin 2 → ℝ := fun a b => Complex.normSq ((unitaryYᴴ * Vt) a b) * pHat s a
  let X : Fin 2 → Fin 2 → ℝ := fun a b => Real.log (μ b) - Real.log (pHat s a)
  have hw_nn : ∀ a b : Fin 2, 0 ≤ w a b := fun a b =>
    mul_nonneg (Complex.normSq_nonneg _) (by linarith [(pHat_bounds hs).2.2.2 a |>.1])
  have hrow : ∀ a : Fin 2, ∑ b : Fin 2, Complex.normSq ((unitaryYᴴ * Vt) a b) = 1 :=
    unitary_overlap_row_sum conjTranspose_mul_unitaryY (eigenvectorUnitary_mul_conjTranspose hGt.1)
  have hw_sum : (∑ a : Fin 2, ∑ b : Fin 2, w a b) = 1 := by
    unfold w
    have h1 : ∀ a : Fin 2, (∑ b : Fin 2, Complex.normSq ((unitaryYᴴ * Vt) a b) * pHat s a) =
        pHat s a := by
      intro a
      rw [← Finset.sum_mul, hrow a, one_mul]
    simp_rw [h1]
    rw [Fin.sum_univ_two, (pHat_bounds hs).2.2.1]
    ring
  have hrewrite : (∑ a : Fin 2, ∑ b : Fin 2,
      Complex.normSq ((unitaryYᴴ * Vt) a b) * ((rEig s a) ^ (1 - u)) * ((μ b) ^ u)) =
      (q_s ^ (1 - u)) * (∑ a : Fin 2, ∑ b : Fin 2, w a b * Real.exp (u * X a b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hr_eq : rEig s a = q_s * pHat s a := by
      unfold pHat q_s
      field_simp [ne_of_gt hqs.1]
    have hp_pos : 0 < pHat s a := by linarith [(pHat_bounds hs).2.2.2 a |>.1]
    have hμ_pos : 0 < μ b := hGt.eigenvalues_pos b
    have hrpow_r : (rEig s a) ^ (1 - u) = (q_s ^ (1 - u)) * pHat s a * Real.exp (-u * Real.log (pHat s a)) := by
      rw [hr_eq, Real.mul_rpow (le_of_lt hqs.1) (le_of_lt hp_pos),
        Real.rpow_def_of_pos hp_pos (1 - u)]
      have hexp : Real.exp (Real.log (pHat s a) * (1 - u)) =
          pHat s a * Real.exp (-u * Real.log (pHat s a)) := by
        have hsplit : Real.log (pHat s a) * (1 - u) =
            Real.log (pHat s a) + (-u * Real.log (pHat s a)) := by ring
        rw [hsplit, Real.exp_add, Real.exp_log hp_pos]
      rw [hexp]
      ring
    have hrpow_μ : (μ b) ^ u = Real.exp (u * Real.log (μ b)) := by
      rw [Real.rpow_def_of_pos hμ_pos u]; congr 1; ring
    rw [hrpow_r, hrpow_μ]
    unfold w X
    have hexp_comb : Real.exp (-u * Real.log (pHat s a)) * Real.exp (u * Real.log (μ b)) =
        Real.exp (u * (Real.log (μ b) - Real.log (pHat s a))) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Complex.normSq ((unitaryYᴴ * Vt) a b) *
          (q_s ^ (1 - u) * pHat s a * Real.exp (-u * Real.log (pHat s a))) *
          Real.exp (u * Real.log (μ b))
        = q_s ^ (1 - u) * ((Complex.normSq ((unitaryYᴴ * Vt) a b) * pHat s a) *
            (Real.exp (-u * Real.log (pHat s a)) * Real.exp (u * Real.log (μ b)))) := by ring
      _ = q_s ^ (1 - u) * (Complex.normSq ((unitaryYᴴ * Vt) a b) * pHat s a *
            Real.exp (u * (Real.log (μ b) - Real.log (pHat s a)))) := by rw [hexp_comb]
  have htr_pos : 0 < (Matrix.trace (matPow hRs.1 (1 - u) * matPow hGt.1 u)).re := by
    rw [htr_eq, hrewrite]
    refine mul_pos (Real.rpow_pos_of_pos hqs.1 _) ?_
    by_contra hle
    push Not at hle
    have hall : ∀ a : Fin 2, ∑ b : Fin 2, w a b * Real.exp (u * X a b) = 0 :=
      fun a => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hw_nn i j) (le_of_lt (Real.exp_pos _))).mp
        (le_antisymm hle (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (hw_nn i j) (le_of_lt (Real.exp_pos _)))) a (Finset.mem_univ a)
    have hw0 : ∀ a b : Fin 2, w a b = 0 := by
      intro a b
      have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hw_nn a j) (le_of_lt (Real.exp_pos _))).mp (hall a) b (Finset.mem_univ b)
      exact (mul_eq_zero.mp hb0).resolve_right (ne_of_gt (Real.exp_pos _))
    have : (∑ a : Fin 2, ∑ b : Fin 2, w a b) = 0 := by simp [hw0]
    linarith [hw_sum]
  have hqs_pow_le : q_s ^ (1 - u) ≤ 1 :=
    Real.rpow_le_one (le_of_lt hqs.1) hqs.2 (by linarith)
  have hX_abs : ∀ a b : Fin 2, |X a b| < (9 : ℝ) / 5 := by
    intro a b
    have hp := (pHat_bounds hs).2.2.2 a
    have hμ := altGeomMean_eigenvalues_bounds ht b
    have hlogp_lo : -Real.log 6 ≤ Real.log (pHat s a) := by
      rw [show -Real.log 6 = Real.log ((1 : ℝ) / 6) by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]]
      exact Real.log_le_log (by norm_num) hp.1
    have hlogp_hi : Real.log (pHat s a) ≤ 0 := by
      rw [← Real.log_one]; exact Real.log_le_log (by linarith) hp.2
    have hlogμ_lo : -Real.log 6 ≤ Real.log (μ b) := by
      rw [show -Real.log 6 = Real.log ((1 : ℝ) / 6) by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]]
      exact Real.log_le_log (by norm_num) hμ.1
    have hlogμ_hi : Real.log (μ b) ≤ 0 := by
      rw [← Real.log_one]; exact Real.log_le_log (by linarith) hμ.2
    have h6 := log_six_lt_nine_fifths
    unfold X
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hmean_X : (∑ a : Fin 2, ∑ b : Fin 2, w a b * X a b) ≤ -d0_const := by
    have hsplit : (∑ a : Fin 2, ∑ b : Fin 2, w a b * X a b) =
        (∑ a : Fin 2, ∑ b : Fin 2,
          Complex.normSq ((unitaryYᴴ * Vt) a b) * pHat s a * Real.log (μ b)) -
        (∑ a : Fin 2, pHat s a * Real.log (pHat s a)) := by
      unfold w X
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : (∑ b : Fin 2, Complex.normSq ((unitaryYᴴ * Vt) a b) * pHat s a * Real.log (pHat s a)) =
          (∑ b : Fin 2, Complex.normSq ((unitaryYᴴ * Vt) a b)) * (pHat s a * Real.log (pHat s a)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [h1, hrow a, one_mul]
    rw [hsplit]
    have hg : (∑ a : Fin 2, ∑ b : Fin 2,
        Complex.normSq ((unitaryYᴴ * Vt) a b) * pHat s a * Real.log (μ b)) = g_const := by
      have hov := overlap_log_altGeomMean_eq_g (pHat s 0) t
      dsimp only at hov
      rw [← hov]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      fin_cases a
      · change Complex.normSq ((unitaryYᴴ * Vt) 0 b) * pHat s 0 * Real.log (μ b) =
          Complex.normSq ((unitaryYᴴ * Vt) 0 b) *
            (if (0 : Fin 2) = 0 then pHat s 0 else 1 - pHat s 0) * Real.log (μ b)
        simp
      · change Complex.normSq ((unitaryYᴴ * Vt) 1 b) * pHat s 1 * Real.log (μ b) =
          Complex.normSq ((unitaryYᴴ * Vt) 1 b) *
            (if (1 : Fin 2) = 0 then pHat s 0 else 1 - pHat s 0) * Real.log (μ b)
        simp [(pHat_bounds hs).2.2.1]
    rw [hg]
    have hent := pHat_neg_entropy_ge_tau1 hs
    have hd0 := tau1_sub_g_eq_d0
    linarith
  have hsum_exp_le : (∑ a : Fin 2, ∑ b : Fin 2, w a b * Real.exp (u * X a b)) ≤
      1 - u * d0_const + 2 * u ^ 2 := by
    calc (∑ a : Fin 2, ∑ b : Fin 2, w a b * Real.exp (u * X a b))
        ≤ ∑ a : Fin 2, ∑ b : Fin 2,
            w a b * (1 + u * X a b + ((3 : ℝ) / 5) * (u * X a b) ^ 2) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          refine mul_le_mul_of_nonneg_left (exp_le_quad_three_fifths ?_) (hw_nn a b)
          rw [abs_mul, abs_of_nonneg hu0]
          have hx := le_of_lt (hX_abs a b)
          nlinarith
      _ = (∑ a : Fin 2, ∑ b : Fin 2, w a b) +
          u * (∑ a : Fin 2, ∑ b : Fin 2, w a b * X a b) +
          ((3 : ℝ) / 5) * u ^ 2 * (∑ a : Fin 2, ∑ b : Fin 2, w a b * (X a b) ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · congr 1
            · simp
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ 1 + u * (-d0_const) + ((3 : ℝ) / 5) * u ^ 2 * ((81 : ℝ) / 25) := by
          rw [hw_sum]
          have h1 : u * (∑ a : Fin 2, ∑ b : Fin 2, w a b * X a b) ≤ u * (-d0_const) :=
            mul_le_mul_of_nonneg_left hmean_X hu0
          have hsq_le : (∑ a : Fin 2, ∑ b : Fin 2, w a b * (X a b) ^ 2) ≤ (81 : ℝ) / 25 := by
            calc (∑ a : Fin 2, ∑ b : Fin 2, w a b * (X a b) ^ 2)
                ≤ ∑ a : Fin 2, ∑ b : Fin 2, w a b * ((81 : ℝ) / 25) := by
                  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
                  refine mul_le_mul_of_nonneg_left ?_ (hw_nn a b)
                  have hx := abs_lt.mp (hX_abs a b)
                  nlinarith
              _ = ((∑ a : Fin 2, ∑ b : Fin 2, w a b)) * ((81 : ℝ) / 25) := by
                  simp_rw [← Finset.sum_mul]
              _ = (81 : ℝ) / 25 := by rw [hw_sum, one_mul]
          have h2 : ((3 : ℝ) / 5) * u ^ 2 * (∑ a : Fin 2, ∑ b : Fin 2, w a b * (X a b) ^ 2) ≤
              ((3 : ℝ) / 5) * u ^ 2 * ((81 : ℝ) / 25) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
          linarith
      _ ≤ 1 - u * d0_const + 2 * u ^ 2 := by
          have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
          linarith
  have htr_le : (Matrix.trace (matPow hRs.1 (1 - u) * matPow hGt.1 u)).re ≤
      1 - u * d0_const + 2 * u ^ 2 := by
    rw [htr_eq, hrewrite]
    have hsum_pos : 0 ≤ ∑ a : Fin 2, ∑ b : Fin 2, w a b * Real.exp (u * X a b) :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (hw_nn a b) (le_of_lt (Real.exp_pos _))
    calc (q_s ^ (1 - u)) * (∑ a : Fin 2, ∑ b : Fin 2, w a b * Real.exp (u * X a b))
        ≤ 1 * (∑ a : Fin 2, ∑ b : Fin 2, w a b * Real.exp (u * X a b)) :=
          mul_le_mul_of_nonneg_right hqs_pow_le hsum_pos
      _ ≤ 1 - u * d0_const + 2 * u ^ 2 := by rw [one_mul]; exact hsum_exp_le
  have hlog := Real.log_le_sub_one_of_pos htr_pos
  linarith

/-- Uniform strict lower bound on FMVW direct objective at `u₀ = 10⁻⁵ = 1 / 100000`. -/
theorem fmvwDirectObj_at_u0_gt {r s t : ℝ} (hr : InExponentInterval r)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 : ℝ) / 4999950000 < fmvwDirectObj r s t ((1 : ℝ) / 100000) := by
  unfold fmvwDirectObj
  have hlog := log_trace_null_alt_pow_le hs ht (u := (1 : ℝ) / 100000) (by norm_num) (by norm_num)
  have hgap := (d0_sub_r_bounds hr).1
  have hnum : (1 : ℝ) / 100000 * ((1 : ℝ) / 25000) - 2 * ((1 : ℝ) / 100000) ^ 2 <
      -((1 : ℝ) / 100000) * r - Real.log ((Matrix.trace
        (matPow (isPD_geomMean rho2Q rho1Q isPD_rho2Q isPD_rho1Q s).1 (1 - (1 : ℝ) / 100000) *
         matPow (isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t).1 ((1 : ℝ) / 100000))).re) := by
    nlinarith
  have hden : 0 < (1 : ℝ) - (1 : ℝ) / 100000 := by norm_num
  have hdiv := div_lt_div_of_pos_right hnum hden
  have hval : ((1 : ℝ) / 100000 * ((1 : ℝ) / 25000) - 2 * ((1 : ℝ) / 100000) ^ 2) /
      (1 - (1 : ℝ) / 100000) = (1 : ℝ) / 4999950000 := by norm_num
  rwa [hval] at hdiv

/-- Global `Real.log 3` upper bound on `fmvwDirectObj r s t u` for ALL `u ∈ (0, 1)`,
    certifying `BddAbove` for `sSup` over `u ∈ (0, 1)` without junk values! -/
lemma fmvwDirectObj_le_log_three {r s t u : ℝ} (hr : InExponentInterval r)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (_ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    fmvwDirectObj r s t u ≤ Real.log 3 := by
  let hRs := isPD_geomMean rho2Q rho1Q isPD_rho2Q isPD_rho1Q s
  let hGt := isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t
  let Vt : Matrix (Fin 2) (Fin 2) ℂ := hGt.1.eigenvectorUnitary
  let μ : Fin 2 → ℝ := hGt.1.eigenvalues
  have hRs_pow : matPow hRs.1 (1 - u) =
      unitaryY * Matrix.diagonal (fun a => (((rEig s a) ^ (1 - u) : ℝ) : ℂ)) * unitaryYᴴ :=
    matCFC_eq_of_unitary_diag hRs.1 unitaryY unitaryY_mul_conjTranspose
      conjTranspose_mul_unitaryY (rEig s) (nullGeomMean_unitaryY_diag s) (fun x => x ^ (1 - u))
  have htr_eq : (Matrix.trace (matPow hRs.1 (1 - u) * matPow hGt.1 u)).re =
      ∑ a : Fin 2, ∑ b : Fin 2,
        Complex.normSq ((unitaryYᴴ * Vt) a b) * ((rEig s a) ^ (1 - u)) * ((μ b) ^ u) := by
    rw [hRs_pow]
    exact trace_unitary_diag_mul_re unitaryY Vt (fun a => (rEig s a) ^ (1 - u)) (fun b => (μ b) ^ u)
  -- Apply 4-point Jensen with uniform weights `w_{ab} = (1/2) ‖(U_Yᴴ V_t)_{ab}‖²` (`∑ w_{ab} = 1`)!
  let idx := (Finset.univ : Finset (Fin 2 × Fin 2))
  let w : Fin 2 × Fin 2 → ℝ := fun p => (1 / 2 : ℝ) * Complex.normSq ((unitaryYᴴ * Vt) p.1 p.2)
  let y : Fin 2 × Fin 2 → ℝ := fun p => (1 - u) * Real.log (rEig s p.1) + u * Real.log (μ p.2)
  have hrow : ∀ a : Fin 2, ∑ b : Fin 2, Complex.normSq ((unitaryYᴴ * Vt) a b) = 1 :=
    unitary_overlap_row_sum conjTranspose_mul_unitaryY (eigenvectorUnitary_mul_conjTranspose hGt.1)
  have hcol : ∀ b : Fin 2, ∑ a : Fin 2, Complex.normSq ((unitaryYᴴ * Vt) a b) = 1 :=
    unitary_overlap_col_sum unitaryY_mul_conjTranspose (conjTranspose_mul_eigenvectorUnitary hGt.1)
  have hw_sum : ∑ p ∈ idx, w p = 1 := by
    unfold idx w
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hrow]
    simp
  have hjensen := exp_sum_le_sum_mul_exp idx w y
    (fun p _ => mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) hw_sum
  have hrhs : (∑ p ∈ idx, w p * Real.exp (y p)) =
      (1 / 2 : ℝ) * (Matrix.trace (matPow hRs.1 (1 - u) * matPow hGt.1 u)).re := by
    rw [htr_eq, Finset.mul_sum]
    unfold idx w y
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hr : (rEig s a) ^ (1 - u) = Real.exp ((1 - u) * Real.log (rEig s a)) := by
      rw [Real.rpow_def_of_pos (rEig_pos s a) (1 - u)]; congr 1; ring
    have hm : (μ b) ^ u = Real.exp (u * Real.log (μ b)) := by
      rw [Real.rpow_def_of_pos (hGt.eigenvalues_pos b) u]; congr 1
      change Real.log (μ b) * u = u * Real.log (μ b); ring
    rw [Real.exp_add, ← hr, ← hm]
    ring
  have hmean_ge : (1 - u) * (-Real.log 6) + u * g_const ≤ ∑ p ∈ idx, w p * y p := by
    unfold idx w y
    rw [Fintype.sum_prod_type]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 : (1 - u) * (-Real.log 6) ≤
        ∑ a : Fin 2, ∑ b : Fin 2,
          ((1 / 2 : ℝ) * Complex.normSq ((unitaryYᴴ * Vt) a b)) *
            ((1 - u) * Real.log (rEig s a)) := by
      have hsimpl : (∑ a : Fin 2, ∑ b : Fin 2,
          ((1 / 2 : ℝ) * Complex.normSq ((unitaryYᴴ * Vt) a b)) *
            ((1 - u) * Real.log (rEig s a))) =
          (1 - u) * ((1 / 2 : ℝ) * ∑ a : Fin 2, Real.log (rEig s a)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have ha : (∑ b : Fin 2, ((1 / 2 : ℝ) * Complex.normSq ((unitaryYᴴ * Vt) a b)) *
            ((1 - u) * Real.log (rEig s a))) =
            (∑ b : Fin 2, Complex.normSq ((unitaryYᴴ * Vt) a b)) *
              ((1 - u) * ((1 / 2 : ℝ) * Real.log (rEig s a))) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [ha, hrow a, one_mul]
      rw [hsimpl]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [hu.2])
      rw [Fin.sum_univ_two]
      have hl0 : -Real.log 6 ≤ Real.log (rEig s 0) := by
        rw [show -Real.log 6 = Real.log ((1 : ℝ) / 6) by
          rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]]
        exact Real.log_le_log (by norm_num) (rEig_ge_one_sixth hs 0)
      have hl1 : -Real.log 6 ≤ Real.log (rEig s 1) := by
        rw [show -Real.log 6 = Real.log ((1 : ℝ) / 6) by
          rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]]
        exact Real.log_le_log (by norm_num) (rEig_ge_one_sixth hs 1)
      linarith
    have h2 : (∑ a : Fin 2, ∑ b : Fin 2,
        ((1 / 2 : ℝ) * Complex.normSq ((unitaryYᴴ * Vt) a b)) * (u * Real.log (μ b))) =
        u * g_const := by
      rw [Finset.sum_comm]
      have hsimpl : (∑ b : Fin 2, ∑ a : Fin 2,
          ((1 / 2 : ℝ) * Complex.normSq ((unitaryYᴴ * Vt) a b)) * (u * Real.log (μ b))) =
          u * ((1 / 2 : ℝ) * ∑ b : Fin 2, Real.log (μ b)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hb : (∑ a : Fin 2, ((1 / 2 : ℝ) * Complex.normSq ((unitaryYᴴ * Vt) a b)) *
            (u * Real.log (μ b))) =
            (∑ a : Fin 2, Complex.normSq ((unitaryYᴴ * Vt) a b)) *
              (u * ((1 / 2 : ℝ) * Real.log (μ b))) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [hb, hcol b, one_mul]
      rw [hsimpl]
      have hsum_log : ∑ b : Fin 2, Real.log (μ b) = 2 * g_const := by
        have htr := trace_matLog_altGeomMean_re t
        rw [matLog, matCFC_trace, Complex.re_sum] at htr
        simpa [Complex.ofReal_re, μ, hGt] using htr
      rw [hsum_log]
      ring
    linarith
  rw [hrhs] at hjensen
  have htr_ge : 2 * Real.exp ((1 - u) * (-Real.log 6) + u * g_const) ≤
      (Matrix.trace (matPow hRs.1 (1 - u) * matPow hGt.1 u)).re := by
    have he := Real.exp_le_exp.mpr hmean_ge
    linarith
  have hlog_ge : Real.log 2 + ((1 - u) * (-Real.log 6) + u * g_const) ≤
      Real.log ((Matrix.trace (matPow hRs.1 (1 - u) * matPow hGt.1 u)).re) := by
    have hlhs_pos : 0 < 2 * Real.exp ((1 - u) * (-Real.log 6) + u * g_const) := by positivity
    have hl := Real.log_le_log hlhs_pos htr_ge
    rwa [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hl
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hg_id : Real.log 2 + g_const = -((1 / 2 : ℝ) * Real.log ((400 : ℝ) / 399)) := by
    unfold g_const
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (1600 : ℝ) = 400 * 2 ^ 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  have h400_le : (1 / 2 : ℝ) * Real.log ((400 : ℝ) / 399) ≤ r := by
    have hlt : Real.log ((400 : ℝ) / 399) ≤ (400 : ℝ) / 399 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    unfold InExponentInterval at hr
    linarith [hr.1]
  unfold fmvwDirectObj
  rw [div_le_iff₀ (by linarith [hu.2] : 0 < 1 - u)]
  have hnum : -u * r - Real.log ((Matrix.trace (matPow hRs.1 (1 - u) * matPow hGt.1 u)).re) ≤
      (1 - u) * Real.log 3 - u * (r - (1 / 2 : ℝ) * Real.log ((400 : ℝ) / 399)) := by
    have hid : Real.log 2 + ((1 - u) * (-Real.log 6) + u * g_const) =
        -(1 - u) * Real.log 3 + u * (Real.log 2 + g_const) := by
      rw [hlog6]; ring
    rw [hid, hg_id] at hlog_ge
    linarith
  have hnonneg : 0 ≤ u * (r - (1 / 2 : ℝ) * Real.log ((400 : ℝ) / 399)) :=
    mul_nonneg (le_of_lt hu.1) (by linarith)
  linarith

/-- Published FMVW direct bound (X.168) is genuinely bounded and strictly greater than
    `1 / 4999950000 > 2 × 10⁻¹⁰` across the entire rational exponent interval! -/
theorem fmvwDirectBound_gt {r : ℝ} (hr : InExponentInterval r) :
    (1 : ℝ) / 4999950000 < fmvwDirectBound r ∧
    (2 : ℝ) / 10000000000 < fmvwDirectBound r := by
  have hle : (1 : ℝ) / 4999950000 < fmvwDirectBound r := by
    unfold fmvwDirectBound
    -- `Set.Icc 0 1 ×ˢ Set.Icc 0 1` is compact? Even simpler: pick `u₀ = 1/100000`, note
    -- wait: `fmvwDirectObj_at_u0_gt` gives `1 / 4999950000 < fmvwDirectObj r s t (1/100000)`!
    -- Even better: at `u₀' = 3 / 200000` (`1.5 × 10⁻⁵`), `(u₀'/25000 - 2 u₀'²)/(1 - u₀') = 3/(200000*25000) - 9/20000000000 = (6 - 4.5)*10⁻¹⁰`?
    -- Wait: check maximum of `(u/25000 - 2 u^2)/(1 - u)`! At `u = 1/100000`, `u/25000 - 2 u^2 = 4e-10 - 2e-10 = 2e-10` IS the vertex (`d/du (4e-5 u - 2 u^2) = 4e-5 - 4 u = 0 => u = 1e-5`)!
    -- AND remember why `fmvwDirectObj_at_u0_gt` had STRICT `<`: because `d0_const - r ≥ 0.132063601 - 0.132023 = 0.000040601 > 0.0000403 > 1/25000 = 0.00004` with a UNIFORM margin `6 × 10⁻⁷` independent of `(s, t)`!!
    have hd0 := d0_const_enclosure.1
    have hr_hi := hr.2
    have hmargin : (406 : ℝ) / 10000000 ≤ d0_const - r := by linarith
    have hunif : ∀ p ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1),
        (1 : ℝ) / 4999950000 + (1 : ℝ) / 1000000000000 ≤
          sSup ((fmvwDirectObj r p.1 p.2) '' Set.Ioo (0 : ℝ) 1) := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      have hu0_mem : ((1 : ℝ) / 100000) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
      have hbdd : BddAbove ((fmvwDirectObj r s t) '' Set.Ioo (0 : ℝ) 1) := by
        refine ⟨Real.log 3, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        exact fmvwDirectObj_le_log_three hr hs ht hu
      refine le_trans ?_ (le_csSup hbdd ⟨(1 : ℝ) / 100000, hu0_mem, rfl⟩)
      unfold fmvwDirectObj
      have hlog := log_trace_null_alt_pow_le hs ht (u := (1 : ℝ) / 100000) (by norm_num) (by norm_num)
      have hden : 0 < (1 : ℝ) - (1 : ℝ) / 100000 := by norm_num
      rw [le_div_iff₀ hden]
      linarith
    have hne : ((fun p : ℝ × ℝ => sSup ((fmvwDirectObj r p.1 p.2) '' Set.Ioo (0 : ℝ) 1)) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).Nonempty :=
      ⟨_, ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩⟩
    have hcs : (1 : ℝ) / 4999950000 + (1 : ℝ) / 1000000000000 ≤
        sInf ((fun p : ℝ × ℝ => sSup ((fmvwDirectObj r p.1 p.2) '' Set.Ioo (0 : ℝ) 1)) ''
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
      refine le_csInf hne ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hunif p hp
    linarith
  exact ⟨hle, lt_trans (by norm_num) hle⟩

/-! ## 6. FMVW Strong-Converse Bound (X.169) Functional and Strict Vanishing -/

/-- Matrix-level FMVW (X.169) strong-converse objective functional for null state `ρ`:
    `h r - log ( (Tr((ρ^{1/2} G_t^{-h} ρ^{1/2})^{1/(1-h)})).re ^ (1 - h) )`. -/
def fmvwStrongConvObj (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsPD ρ) (r t h : ℝ) : ℝ :=
  let hGt := isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t
  let hSand := isPD_conj_hermitian_inv (isHermitian_matPow hρ.1 (1 / 2))
    (matPow_neg_mul_self hρ (1 / 2)) (isPD_matPow hGt (-h))
  h * r - Real.log (((Matrix.trace (matPow hSand.1 (1 / (1 - h)))).re) ^ (1 - h))

/-- Full `sSup` over `h ∈ [0, 1)` of the FMVW (X.169) strong-converse functional for `(ρ, t)`. -/
def fmvwStrongConvSup (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsPD ρ) (r t : ℝ) : ℝ :=
  sSup ((fmvwStrongConvObj ρ hρ r t) '' Set.Ico (0 : ℝ) 1)

lemma fmvwStrongConvObj_zero (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsFaithfulState ρ) (r t : ℝ) :
    fmvwStrongConvObj ρ hρ.1 r t 0 = 0 := by
  unfold fmvwStrongConvObj
  dsimp only
  have h0_pow : matPow (isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t).1 (-0) = 1 := by
    rw [neg_zero, matPow_zero]
  let hGt := isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t
  let hSand := isPD_conj_hermitian_inv (isHermitian_matPow hρ.1.1 (1 / 2))
    (matPow_neg_mul_self hρ.1 (1 / 2)) (isPD_matPow hGt (-0))
  have hSand_eq : matPow hρ.1.1 (1 / 2) * matPow hGt.1 (-0) * matPow hρ.1.1 (1 / 2) = ρ := by
    rw [h0_pow, Matrix.mul_one, matPow_half_sq hρ.1]
  have h1 : (1 : ℝ) / (1 - 0) = 1 := by norm_num
  have hpow1 : matPow hSand.1 ((1 : ℝ) / (1 - 0)) = ρ := by
    rw [h1, matPow_one hSand]
    exact hSand_eq
  rw [hpow1, hρ.2, Complex.one_re, sub_zero, Real.one_rpow, Real.log_one]
  ring

/-- Core Schatten–Hölder + 4-point Jensen lower bound for any `U_Y`-diagonal state
    `ρ = U_Y diag(p₀, 1 - p₀) U_Yᴴ` with `p₀ ∈ [3/4, 5/6]`:
    for all `t ∈ [0, 1]` and `h ∈ (0, 1)`, `fmvwStrongConvObj ρ hρ r t h ≤ h * (r - d₀) < 0`. -/
lemma fmvwStrongConvObj_le_mul_sub_d0
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : IsFaithfulState ρ)
    {p₀ : ℝ} (hp₀_lo : (3 : ℝ) / 4 ≤ p₀) (hp₀_hi : p₀ ≤ (5 : ℝ) / 6)
    (hdiag : ρ = unitaryY *
      Matrix.diagonal (fun a : Fin 2 => if a = 0 then ((p₀ : ℝ) : ℂ) else (((1 - p₀ : ℝ)) : ℂ)) *
      unitaryYᴴ)
    (r t : ℝ) {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    fmvwStrongConvObj ρ hρ.1 r t h ≤ h * (r - d0_const) := by
  let hGt := isPD_geomMean Q_alt P_alt isPD_Q_alt isPD_P_alt t
  let Vt : Matrix (Fin 2) (Fin 2) ℂ := hGt.1.eigenvectorUnitary
  let μ : Fin 2 → ℝ := hGt.1.eigenvalues
  let Xmat := matPow hρ.1.1 (1 / 2) * matPow hGt.1 (-h) * matPow hρ.1.1 (1 / 2)
  let hSand := isPD_conj_hermitian_inv (isHermitian_matPow hρ.1.1 (1 / 2))
    (matPow_neg_mul_self hρ.1 (1 / 2)) (isPD_matPow hGt (-h))
  let Ymat := matPow hρ.1.1 h
  let pExp : ℝ := 1 / (1 - h)
  let qExp : ℝ := 1 / h
  have hp1 : 1 < pExp := by
    unfold pExp; rw [one_lt_div (by linarith [hh.2])]; linarith [hh.1]
  have hq1 : 1 < qExp := by
    unfold qExp; rw [one_lt_div hh.1]; linarith [hh.2]
  have hpq : 1 / pExp + 1 / qExp = 1 := by
    unfold pExp qExp
    rw [one_div_one_div, one_div_one_div]
    ring
  have hsch := trace_mul_le_schatten (X := Xmat) (Y := Ymat)
    hSand.isPSD (isPD_matPow hρ.1 h).isPSD hp1 hq1 hpq
  have hYq : (Matrix.trace (matPow (isHermitian_matPow hρ.1.1 h) qExp)).re = 1 := by
    rw [matPow_rpow hρ.1 h qExp]
    have hmul : h * qExp = 1 := by unfold qExp; exact mul_one_div_cancel (ne_of_gt hh.1)
    rw [hmul, matPow_one hρ.1, hρ.2, Complex.one_re]
  rw [hYq, Real.one_rpow, mul_one] at hsch
  have h1p : 1 / pExp = 1 - h := by unfold pExp; exact one_div_one_div (1 - h)
  rw [h1p] at hsch
  have hXY_tr : Matrix.trace (Xmat * Ymat) =
      Matrix.trace (matPow hρ.1.1 (1 + h) * matPow hGt.1 (-h)) := by
    unfold Xmat Ymat
    calc Matrix.trace ((matPow hρ.1.1 (1 / 2) * matPow hGt.1 (-h) * matPow hρ.1.1 (1 / 2)) *
          matPow hρ.1.1 h)
        = Matrix.trace (matPow hρ.1.1 (1 / 2) *
            (matPow hGt.1 (-h) * (matPow hρ.1.1 (1 / 2) * matPow hρ.1.1 h))) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((matPow hGt.1 (-h) * (matPow hρ.1.1 (1 / 2) * matPow hρ.1.1 h)) *
            matPow hρ.1.1 (1 / 2)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (matPow hGt.1 (-h) *
            (matPow hρ.1.1 (1 / 2) * matPow hρ.1.1 h * matPow hρ.1.1 (1 / 2))) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((matPow hρ.1.1 (1 / 2) * matPow hρ.1.1 h * matPow hρ.1.1 (1 / 2)) *
            matPow hGt.1 (-h)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (matPow hρ.1.1 (1 + h) * matPow hGt.1 (-h)) := by
          rw [matPow_add hρ.1 (1 / 2) h, matPow_add hρ.1 (1 / 2 + h) (1 / 2)]
          have : (1 / 2 : ℝ) + h + 1 / 2 = 1 + h := by ring
          rw [this]
  rw [hXY_tr] at hsch
  let pVec : Fin 2 → ℝ := fun a => if a = 0 then p₀ else 1 - p₀
  have hdiag' : ρ = unitaryY * Matrix.diagonal (fun a : Fin 2 => ((pVec a : ℝ) : ℂ)) * unitaryYᴴ := by
    rw [hdiag]; congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [pVec]
  have hρ_pow : matPow hρ.1.1 (1 + h) =
      unitaryY * Matrix.diagonal (fun a => (((pVec a) ^ (1 + h) : ℝ) : ℂ)) * unitaryYᴴ :=
    matCFC_eq_of_unitary_diag hρ.1.1 unitaryY unitaryY_mul_conjTranspose
      conjTranspose_mul_unitaryY pVec hdiag' (fun x => x ^ (1 + h))
  have htr_exp : (Matrix.trace (matPow hρ.1.1 (1 + h) * matPow hGt.1 (-h))).re =
      ∑ a : Fin 2, ∑ b : Fin 2,
        (Complex.normSq ((unitaryYᴴ * Vt) a b) * pVec a) *
          Real.exp (h * (Real.log (pVec a) - Real.log (μ b))) := by
    rw [hρ_pow]
    have h1 := trace_unitary_diag_mul_re unitaryY Vt
      (fun a => (pVec a) ^ (1 + h)) (fun b => (μ b) ^ (-h))
    change (Matrix.trace ((unitaryY * Matrix.diagonal (fun a => (((pVec a) ^ (1 + h) : ℝ) : ℂ)) * unitaryYᴴ) *
      matPow hGt.1 (-h))).re = _
    rw [show matPow hGt.1 (-h) = Vt * Matrix.diagonal (fun b => (((μ b) ^ (-h) : ℝ) : ℂ)) * Vtᴴ from rfl, h1]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hp_pos : 0 < pVec a := by
      fin_cases a <;> simp [pVec] <;> linarith
    have hμ_pos : 0 < μ b := hGt.eigenvalues_pos b
    have hp_rpow : (pVec a) ^ (1 + h) = pVec a * Real.exp (h * Real.log (pVec a)) := by
      rw [Real.rpow_add hp_pos 1 h, Real.rpow_one, Real.rpow_def_of_pos hp_pos h]
      congr 1; congr 1; ring
    have hμ_rpow : (μ b) ^ (-h) = Real.exp (-h * Real.log (μ b)) := by
      rw [Real.rpow_def_of_pos hμ_pos (-h)]; congr 1; ring
    rw [hp_rpow, hμ_rpow]
    have hexp : Real.exp (h * Real.log (pVec a)) * Real.exp (-h * Real.log (μ b)) =
        Real.exp (h * (Real.log (pVec a) - Real.log (μ b))) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Complex.normSq ((unitaryYᴴ * Vt) a b) *
          (pVec a * Real.exp (h * Real.log (pVec a))) * Real.exp (-h * Real.log (μ b))
        = (Complex.normSq ((unitaryYᴴ * Vt) a b) * pVec a) *
            (Real.exp (h * Real.log (pVec a)) * Real.exp (-h * Real.log (μ b))) := by ring
      _ = (Complex.normSq ((unitaryYᴴ * Vt) a b) * pVec a) *
            Real.exp (h * (Real.log (pVec a) - Real.log (μ b))) := by rw [hexp]
  let idx := (Finset.univ : Finset (Fin 2 × Fin 2))
  let w : Fin 2 × Fin 2 → ℝ := fun q => Complex.normSq ((unitaryYᴴ * Vt) q.1 q.2) * pVec q.1
  let y : Fin 2 × Fin 2 → ℝ := fun q => h * (Real.log (pVec q.1) - Real.log (μ q.2))
  have hrow : ∀ a : Fin 2, ∑ b : Fin 2, Complex.normSq ((unitaryYᴴ * Vt) a b) = 1 :=
    unitary_overlap_row_sum conjTranspose_mul_unitaryY (eigenvectorUnitary_mul_conjTranspose hGt.1)
  have hw_nn : ∀ q ∈ idx, 0 ≤ w q := by
    rintro ⟨a, b⟩ _
    refine mul_nonneg (Complex.normSq_nonneg _) ?_
    fin_cases a <;> simp [pVec] <;> linarith
  have hw_sum : ∑ q ∈ idx, w q = 1 := by
    unfold idx w
    rw [Fintype.sum_prod_type]
    have h1 : ∀ a : Fin 2, (∑ b : Fin 2, Complex.normSq ((unitaryYᴴ * Vt) a b) * pVec a) = pVec a := by
      intro a; rw [← Finset.sum_mul, hrow a, one_mul]
    simp_rw [h1]
    simp [Fin.sum_univ_two, pVec]
  have hjensen := exp_sum_le_sum_mul_exp idx w y hw_nn hw_sum
  have hsum_eq : (∑ q ∈ idx, w q * Real.exp (y q)) =
      (Matrix.trace (matPow hρ.1.1 (1 + h) * matPow hGt.1 (-h))).re := by
    rw [htr_exp]
    unfold idx w y
    rw [Fintype.sum_prod_type]
  rw [hsum_eq] at hjensen
  have hmean_ge : h * d0_const ≤ ∑ q ∈ idx, w q * y q := by
    unfold idx w y
    rw [Fintype.sum_prod_type]
    have hsimpl : (∑ a : Fin 2, ∑ b : Fin 2,
        (Complex.normSq ((unitaryYᴴ * Vt) a b) * pVec a) *
          (h * (Real.log (pVec a) - Real.log (μ b)))) =
        h * ((∑ a : Fin 2, pVec a * Real.log (pVec a)) -
          (∑ a : Fin 2, ∑ b : Fin 2,
            Complex.normSq ((unitaryYᴴ * Vt) a b) * pVec a * Real.log (μ b))) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : h * (pVec a * Real.log (pVec a)) =
          ∑ b : Fin 2, Complex.normSq ((unitaryYᴴ * Vt) a b) * (h * (pVec a * Real.log (pVec a))) := by
        rw [← Finset.sum_mul, hrow a, one_mul]
      rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsimpl]
    have hov : (∑ a : Fin 2, ∑ b : Fin 2,
        Complex.normSq ((unitaryYᴴ * Vt) a b) * pVec a * Real.log (μ b)) = g_const := by
      simpa [pVec, Vt, μ, hGt] using overlap_log_altGeomMean_eq_g p₀ t
    rw [hov]
    have hent : tau1_const ≤ ∑ a : Fin 2, pVec a * Real.log (pVec a) := by
      rw [Fin.sum_univ_two]
      simp only [pVec, fin2_one_ne_zero, ↓reduceIte]
      exact neg_binary_entropy_ge_tau1 hp₀_lo hp₀_hi
    have hd0 := tau1_sub_g_eq_d0
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hh.1)
    linarith
  have hnorm_ge : Real.exp (h * d0_const) ≤
      ((Matrix.trace (matPow hSand.1 (1 / (1 - h)))).re) ^ (1 - h) :=
    le_trans (Real.exp_le_exp.mpr hmean_ge) (le_trans hjensen hsch)
  have hlog_ge : h * d0_const ≤
      Real.log (((Matrix.trace (matPow hSand.1 (1 / (1 - h)))).re) ^ (1 - h)) := by
    have hl := Real.log_le_log (Real.exp_pos _) hnorm_ge
    rwa [Real.log_exp] at hl
  unfold fmvwStrongConvObj
  dsimp only
  linarith

/-- Strict negativity of FMVW strong-converse functional (X.169) on `ρ₁` for ALL `h ∈ (0, 1)`. -/
theorem fmvwStrongConvObj_rho1Q_lt_zero {r : ℝ} (hr : InExponentInterval r)
    (t : ℝ) {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    fmvwStrongConvObj rho1Q isPD_rho1Q r t h < 0 := by
  have hdiag : rho1Q = unitaryY *
      Matrix.diagonal (fun a : Fin 2 =>
        if a = 0 then (((3 / 4 : ℝ)) : ℂ) else (((1 - (3 / 4 : ℝ) : ℝ)) : ℂ)) *
      unitaryYᴴ := by
    rw [rho1Q_unitaryY_diag]; congr 2; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hle := fmvwStrongConvObj_le_mul_sub_d0 isFaithful_rho1Q
    (p₀ := 3 / 4) (by norm_num) (by norm_num) hdiag r t hh
  have hgap := (d0_sub_r_bounds hr).1
  have hneg : h * (r - d0_const) < 0 := mul_neg_of_pos_of_neg hh.1 (by linarith)
  exact lt_of_le_of_lt hle hneg

/-- Strict negativity of FMVW strong-converse functional (X.169) on `ρ₂` for ALL `h ∈ (0, 1)`. -/
theorem fmvwStrongConvObj_rho2Q_lt_zero {r : ℝ} (hr : InExponentInterval r)
    (t : ℝ) {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    fmvwStrongConvObj rho2Q isPD_rho2Q r t h < 0 := by
  have hdiag : rho2Q = unitaryY *
      Matrix.diagonal (fun a : Fin 2 =>
        if a = 0 then (((5 / 6 : ℝ)) : ℂ) else (((1 - (5 / 6 : ℝ) : ℝ)) : ℂ)) *
      unitaryYᴴ := by
    rw [rho2Q_unitaryY_diag]; congr 2; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hle := fmvwStrongConvObj_le_mul_sub_d0 isFaithful_rho2Q
    (p₀ := 5 / 6) (by norm_num) (by norm_num) hdiag r t hh
  have hgap := (d0_sub_r_bounds hr).1
  have hneg : h * (r - d0_const) < 0 := mul_neg_of_pos_of_neg hh.1 (by linarith)
  exact lt_of_le_of_lt hle hneg

/-- Published FMVW strong-converse bound (X.169) vanishes identically (`sup_{h ∈ [0,1)} = 0`)
    for BOTH null states `ρ₁, ρ₂` and ALL `t ∈ [0, 1]` across the entire exponent interval! -/
theorem fmvwStrongConvSup_eq_zero {r : ℝ} (hr : InExponentInterval r) (t : ℝ) :
    fmvwStrongConvSup rho1Q isPD_rho1Q r t = 0 ∧
    fmvwStrongConvSup rho2Q isPD_rho2Q r t = 0 := by
  have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  constructor
  · unfold fmvwStrongConvSup
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, ⟨0, h0_mem, rfl⟩⟩ ?_
      rintro _ ⟨h, hh, rfl⟩
      rcases eq_or_lt_of_le hh.1 with rfl | hpos
      · rw [fmvwStrongConvObj_zero rho1Q isFaithful_rho1Q]
      · exact le_of_lt (fmvwStrongConvObj_rho1Q_lt_zero hr t ⟨hpos, hh.2⟩)
    · have hbdd : BddAbove ((fmvwStrongConvObj rho1Q isPD_rho1Q r t) '' Set.Ico (0 : ℝ) 1) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨h, hh, rfl⟩
        rcases eq_or_lt_of_le hh.1 with rfl | hpos
        · rw [fmvwStrongConvObj_zero rho1Q isFaithful_rho1Q]
        · exact le_of_lt (fmvwStrongConvObj_rho1Q_lt_zero hr t ⟨hpos, hh.2⟩)
      conv_lhs => rw [← fmvwStrongConvObj_zero rho1Q isFaithful_rho1Q r t]
      exact le_csSup hbdd ⟨0, h0_mem, rfl⟩
  · unfold fmvwStrongConvSup
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, ⟨0, h0_mem, rfl⟩⟩ ?_
      rintro _ ⟨h, hh, rfl⟩
      rcases eq_or_lt_of_le hh.1 with rfl | hpos
      · rw [fmvwStrongConvObj_zero rho2Q isFaithful_rho2Q]
      · exact le_of_lt (fmvwStrongConvObj_rho2Q_lt_zero hr t ⟨hpos, hh.2⟩)
    · have hbdd : BddAbove ((fmvwStrongConvObj rho2Q isPD_rho2Q r t) '' Set.Ico (0 : ℝ) 1) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨h, hh, rfl⟩
        rcases eq_or_lt_of_le hh.1 with rfl | hpos
        · rw [fmvwStrongConvObj_zero rho2Q isFaithful_rho2Q]
        · exact le_of_lt (fmvwStrongConvObj_rho2Q_lt_zero hr t ⟨hpos, hh.2⟩)
      conv_lhs => rw [← fmvwStrongConvObj_zero rho2Q isFaithful_rho2Q r t]
      exact le_csSup hbdd ⟨0, h0_mem, rfl⟩

end QuantumCritical

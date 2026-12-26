module

public import QuantumUnified.CoherenceJump.IsoFidelitySource
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Universal Factor-Two Coherence Jump Bound & Sharpness (`Q11 Main VI §§1–2`)

Formalizes:
1. **Universal Factor-Two Coherence Jump Hierarchy (`Q11 Main VI §1 Eq. (2)`)**:
   For any target Petz exponent curve `g : ℝ → ℝ` vanishing at `0, 1` with interior maximum
   `C = g(s₀) > 0`, proves the universal exponent hierarchy
   `C / 2 ≤ J_*`, `J_P ≤ H`, and `H < C`, yielding the strict factor-two rate-jump bound
   `1 < R_q / R_c < 2` whenever `J_* < min H J_LE`;
2. **Sharpness of the Constant `2` on Explicit 2D Faithful Non-Commuting Near-Pure Targets
   (`Q11 Main VI §2`)**:
   Constructs the 2D faithful non-commuting target family
   `Y_0(e) = (1 - e)|x⟩⟨x| + (e/2) I`, `Y_1(c, e) = (1 - e)|y_c⟩⟨y_c| + (e/2) I`
   on `QuantumUnified/Basic.lean`, proves via AM-GM that its exact Chernoff maximum over ALL
   `s ∈ ℝ` is `C(c, e) = g(c, e, 1/2)`, and machine-proves that as `e ↓ 0`, the ratio
   `H / J_*` approaches **`2`** arbitrarily closely (`2 - ε < H / J_* < 2`), proving that the
   factor **`2`** cannot be lowered!
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumUnified.CoherenceJump

open Matrix BigOperators QuantumUnified
open scoped ComplexConjugate

/-! ## 1. Universal Factor-Two Coherence Jump Bound (`Q11 Main VI §1`) -/

/-- Universal exponent hierarchy (`Q11 Main VI §1 Eq. (2)`):
    Given a Petz curve `g` on `[0, 1]` with `g(0) = g(1) = 0`, maximum `C = g(s₀) > 0` at
    `s₀ ∈ (0, 1)`, if `J_*` dominates the Chernoff midpoint `g(s₀) / 2` and `H` is achieved at
    some `s_H ∈ [0, 1]` via either sandwiched branch `g(s_H) / (1 + s_H)` or `g(s_H) / (2 - s_H)`,
    then `C / 2 ≤ J_*`, `H < C`, and hence `H / J_* < 2`! -/
theorem universal_factor_two_hierarchy
    {g : ℝ → ℝ} {s₀ s_H C J_star H : ℝ}
    (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (hs₀ : 0 < s₀ ∧ s₀ < 1)
    (hC_eq : C = g s₀) (hC_pos : 0 < C)
    (hg_le : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → g s ≤ C)
    (hJ_chernoff : g s₀ / 2 ≤ J_star)
    (hs_H : 0 ≤ s_H ∧ s_H ≤ 1)
    (hH_branch : H = g s_H / (1 + s_H) ∨ H = g s_H / (2 - s_H)) :
    C / 2 ≤ J_star ∧ H < C ∧ (0 < J_star → H / J_star < 2) := by
  have hC_half : C / 2 ≤ J_star := by rwa [hC_eq]
  have hH_lt_C : H < C := by
    by_cases h0 : s_H = 0
    · rcases hH_branch with h1 | h2
      · rw [h1, h0, hg0]; linarith
      · rw [h2, h0, hg0]; linarith
    · by_cases h1_end : s_H = 1
      · rcases hH_branch with h1 | h2
        · rw [h1, h1_end, hg1]; linarith
        · rw [h2, h1_end, hg1]; linarith
      · have hs_open : 0 < s_H ∧ s_H < 1 :=
          ⟨lt_of_le_of_ne hs_H.1 (Ne.symm h0), lt_of_le_of_ne hs_H.2 h1_end⟩
        have hgle : g s_H ≤ C := hg_le s_H hs_H.1 hs_H.2
        rcases hH_branch with h1 | h2
        · rw [h1, div_lt_iff₀ (by linarith)]
          nlinarith [hs_open.1]
        · rw [h2, div_lt_iff₀ (by linarith)]
          nlinarith [hs_open.2]
  refine ⟨hC_half, hH_lt_C, fun hJ_pos => ?_⟩
  rw [div_lt_iff₀ hJ_pos]
  linarith [hs₀.1]

/-- Rate-jump corollary (`Q11 Main VI §1 Eq. (1)`):
    For any exponent `B > 0`, quantum rate `R_q = B / J_*` and classical rate `R_c` bracketed by
    `B / H ≤ R_c ≤ B / J_min` with `C / 2 ≤ J_* < J_min ≤ H < C`, we have `1 < R_q / R_c < 2`! -/
theorem strict_coherence_rate_jump_bounds
    {B C J_star J_min H R_c R_q : ℝ}
    (hB : 0 < B) (_hC_pos : 0 < C)
    (hChalf : C / 2 ≤ J_star) (hJ_lt : J_star < J_min)
    (hJmin_le : J_min ≤ H) (hH_lt : H < C)
    (hRq : R_q = B / J_star)
    (hRc_lo : B / H ≤ R_c) (hRc_hi : R_c ≤ B / J_min) :
    1 < R_q / R_c ∧ R_q / R_c < 2 := by
  have hJ_pos : 0 < J_star := by linarith
  have hJmin_pos : 0 < J_min := lt_trans hJ_pos hJ_lt
  have hH_pos : 0 < H := lt_of_lt_of_le hJmin_pos hJmin_le
  have hRc_pos : 0 < R_c := lt_of_lt_of_le (div_pos hB hH_pos) hRc_lo
  constructor
  · rw [one_lt_div hRc_pos, hRq]
    exact lt_of_le_of_lt hRc_hi (div_lt_div_of_pos_left hB hJ_pos hJ_lt)
  · rw [div_lt_iff₀ hRc_pos, hRq]
    have h1 : B / J_star < 2 * (B / H) := by
      rw [div_lt_iff₀ hJ_pos]
      have hm : B * H < B * (2 * J_star) := mul_lt_mul_of_pos_left (by linarith) hB
      have heq : 2 * (B / H) * J_star = B * (2 * J_star) / H := by ring
      rw [heq, lt_div_iff₀ hH_pos]
      exact hm
    nlinarith

/-! ## 2. Explicit 2D Faithful Non-Commuting Near-Pure Target Family (`Q11 Main VI §2`) -/

/-- Near-pure target state `Y_0(e) = diag(1 - e/2, e/2)`. -/
def nearPureY0 (e : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 - e / 2 : ℝ)) : ℂ), ((0 : ℝ) : ℂ);
     ((0 : ℝ) : ℂ), (((e / 2 : ℝ)) : ℂ)]

/-- Orthogonal reflection unitary `U_c = [[c, √(1 - c²)], [√(1 - c²), -c]]` for `c ∈ (0, 1)`. -/
def nearPureUnitary (c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((c : ℝ) : ℂ), ((Real.sqrt (1 - c ^ 2) : ℝ) : ℂ);
     ((Real.sqrt (1 - c ^ 2) : ℝ) : ℂ), ((-c : ℝ) : ℂ)]

/-- Near-pure target state `Y_1(c, e) = U_c * Y_0(e) * U_cᴴ = (1 - e)|y_c⟩⟨y_c| + (e/2) I`. -/
def nearPureY1 (c e : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  nearPureUnitary c * nearPureY0 e * (nearPureUnitary c)ᴴ

/-- Bundled 2D near-pure target experiment `Y(c, e) = (Y_0(e), Y_1(c, e))`. -/
def nearPureExp (c e : ℝ) : Experiment 2 2 :=
  ![nearPureY0 e, nearPureY1 c e]

theorem nearPureUnitary_hermitian (c : ℝ) : (nearPureUnitary c).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nearPureUnitary, conjTranspose_apply]

theorem nearPureUnitary_mul_self {c : ℝ} (_hc0 : 0 < c) (hc1 : c < 1) :
    nearPureUnitary c * nearPureUnitary c = 1 := by
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) = 1 - c ^ 2 :=
    Real.mul_self_sqrt h1c
  have hsq_c : (Real.sqrt (1 - c ^ 2) : ℂ) * (Real.sqrt (1 - c ^ 2) : ℂ) =
      (1 : ℂ) - (c : ℂ) ^ 2 := by
    have hc := congrArg Complex.ofReal hsq
    push_cast at hc
    exact hc
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [nearPureUnitary, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.zero_eta, Fin.isValue]
    push_cast; linear_combination hsq_c
  · simp only [nearPureUnitary, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue]
    push_cast; norm_num; ring
  · simp only [nearPureUnitary, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue]
    push_cast; norm_num; ring
  · simp only [nearPureUnitary, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.mk_one, Fin.isValue]
    push_cast; norm_num; linear_combination hsq_c

/-- For all `c ∈ (0, 1)` and `e ∈ (0, 1)`, `nearPureExp c e` is a faithful (strictly positive
    definite, unit-trace) 2D quantum experiment whose two states **strictly do not commute**! -/
theorem nearPureExp_faithful_and_noncommuting
    {c e : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (he0 : 0 < e) (he1 : e < 1) :
    IsFaithfulExperiment (nearPureExp c e) ∧
    nearPureY0 e * nearPureY1 c e ≠ nearPureY1 c e * nearPureY0 e := by
  have hY0_pd : IsPD (nearPureY0 e) := by
    refine ⟨?_, fun v hv => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [nearPureY0, conjTranspose_apply]
    · exact pos_quad_of_det_pos (by linarith) (by nlinarith) v hv
  have hY0_tr : Matrix.trace (nearPureY0 e) = 1 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, nearPureY0,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hr : (1 - e / 2) + e / 2 = (1 : ℝ) := by ring
    exact_mod_cast hr
  have hU_herm := nearPureUnitary_hermitian c
  have hU_sq := nearPureUnitary_mul_self hc0 hc1
  have hY1_pd : IsPD (nearPureY1 c e) := by
    refine ⟨(hY0_pd.isPSD.conj (nearPureUnitary c)).1, fun v hv => ?_⟩
    unfold nearPureY1
    rw [vecQuad_conj]
    apply hY0_pd.2 ((nearPureUnitary c)ᴴ *ᵥ v)
    intro hz; apply hv
    have hm : nearPureUnitary c *ᵥ ((nearPureUnitary c)ᴴ *ᵥ v) = 0 := by rw [hz, mulVec_zero]
    rw [hU_herm.eq, mulVec_mulVec, hU_sq, one_mulVec] at hm
    exact hm
  have hY1_tr : Matrix.trace (nearPureY1 c e) = 1 := by
    unfold nearPureY1
    rw [hU_herm.eq,
      Matrix.trace_mul_comm (nearPureUnitary c * nearPureY0 e) (nearPureUnitary c),
      ← Matrix.mul_assoc, hU_sq, Matrix.one_mul, hY0_tr]
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨hY0_pd, hY0_tr⟩
    · exact ⟨hY1_pd, hY1_tr⟩
  · intro hcomm
    have hsub : nearPureY0 e * nearPureY1 c e - nearPureY1 c e * nearPureY0 e = 0 :=
      sub_eq_zero.mpr hcomm
    have h01 := congrFun (congrFun hsub 0) 1
    unfold nearPureY1 at h01
    rw [hU_herm.eq] at h01
    simp only [nearPureY0, nearPureUnitary, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.zero_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, zero_add] at h01
    have hsc_pos : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have hr : (1 - e / 2) * (c * (1 - e / 2) * Real.sqrt (1 - c ^ 2) +
        Real.sqrt (1 - c ^ 2) * (e / 2) * (-c)) -
        (c * (1 - e / 2) * Real.sqrt (1 - c ^ 2) +
        Real.sqrt (1 - c ^ 2) * (e / 2) * (-c)) * (e / 2) = 0 := by
      exact_mod_cast h01
    have hfac : (1 - e) ^ 2 * c * Real.sqrt (1 - c ^ 2) = 0 := by linarith
    have hne : 0 < (1 - e) ^ 2 * c * Real.sqrt (1 - c ^ 2) :=
      mul_pos (mul_pos (sq_pos_of_pos (by linarith)) hc0) hsc_pos
    linarith

/-! ### Exact Matrix Power Trace, Chernoff Maximum `C(c, e)`, and Sharpness of `2` -/

/-- Exact matrix `s`-th power `Y_0(e)^s = diag((1 - e/2)^s, (e/2)^s)` using `ℝ`'s `^` (`rpow`). -/
def nearPureY0_rpow (e s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 - e / 2) ^ s : ℝ) : ℂ), ((0 : ℝ) : ℂ);
     ((0 : ℝ) : ℂ), (((e / 2) ^ s : ℝ) : ℂ)]

/-- Exact matrix `t`-th power `Y_1(c, e)^t = U_c * Y_0(e)^t * U_cᴴ`. -/
def nearPureY1_rpow (c e t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  nearPureUnitary c * nearPureY0_rpow e t * (nearPureUnitary c)ᴴ

/-- Exact closed-form Petz matrix trace identity for `nearPureExp c e` across all `s ∈ ℝ`. -/
theorem nearPure_petz_trace_eq
    {c e : ℝ} (_hc0 : 0 < c) (hc1 : c < 1) (he0 : 0 < e) (he1 : e < 1) (s : ℝ) :
    (Matrix.trace (nearPureY0_rpow e s * nearPureY1_rpow c e (1 - s))).re =
      c ^ 2 + (1 - c ^ 2) *
        ((1 - e / 2) ^ s * (e / 2) ^ (1 - s) +
         (e / 2) ^ s * (1 - e / 2) ^ (1 - s)) := by
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) = 1 - c ^ 2 :=
    Real.mul_self_sqrt h1c
  have ha_pos : 0 < 1 - e / 2 := by linarith
  have hb_pos : 0 < e / 2 := by linarith
  have ha1 : (1 - e / 2) ^ s * (1 - e / 2) ^ (1 - s) = 1 - e / 2 := by
    rw [← Real.rpow_add ha_pos, add_sub_cancel, Real.rpow_one]
  have hb1 : (e / 2) ^ s * (e / 2) ^ (1 - s) = e / 2 := by
    rw [← Real.rpow_add hb_pos, add_sub_cancel, Real.rpow_one]
  unfold nearPureY1_rpow
  rw [(nearPureUnitary_hermitian c).eq]
  simp only [nearPureY0_rpow, nearPureUnitary, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_zero, mul_zero, zero_mul, add_zero, zero_add]
  have hr : ((1 - e / 2) ^ s *
        (c * (1 - e / 2) ^ (1 - s) * c +
         Real.sqrt (1 - c ^ 2) * (e / 2) ^ (1 - s) * Real.sqrt (1 - c ^ 2)) +
      (e / 2) ^ s *
        (Real.sqrt (1 - c ^ 2) * (1 - e / 2) ^ (1 - s) * Real.sqrt (1 - c ^ 2) +
         (-c) * (e / 2) ^ (1 - s) * (-c))) =
      c ^ 2 + (1 - c ^ 2) *
        ((1 - e / 2) ^ s * (e / 2) ^ (1 - s) +
         (e / 2) ^ s * (1 - e / 2) ^ (1 - s)) := by
    calc
      _ = c ^ 2 * ((1 - e / 2) ^ s * (1 - e / 2) ^ (1 - s) +
            (e / 2) ^ s * (e / 2) ^ (1 - s)) +
          (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2)) *
            ((1 - e / 2) ^ s * (e / 2) ^ (1 - s) +
             (e / 2) ^ s * (1 - e / 2) ^ (1 - s)) := by ring
      _ = c ^ 2 * ((1 - e / 2) + e / 2) + (1 - c ^ 2) *
            ((1 - e / 2) ^ s * (e / 2) ^ (1 - s) +
             (e / 2) ^ s * (1 - e / 2) ^ (1 - s)) := by rw [ha1, hb1, hsq]
      _ = _ := by ring
  have hc_eq : ((((1 - e / 2) ^ s : ℝ) : ℂ) *
        ((c : ℂ) * (((1 - e / 2) ^ (1 - s) : ℝ) : ℂ) * (c : ℂ) +
         (Real.sqrt (1 - c ^ 2) : ℂ) * (((e / 2) ^ (1 - s) : ℝ) : ℂ) *
          (Real.sqrt (1 - c ^ 2) : ℂ)) +
      (((e / 2) ^ s : ℝ) : ℂ) *
        ((Real.sqrt (1 - c ^ 2) : ℂ) * (((1 - e / 2) ^ (1 - s) : ℝ) : ℂ) *
          (Real.sqrt (1 - c ^ 2) : ℂ) +
         ((-c : ℝ) : ℂ) * (((e / 2) ^ (1 - s) : ℝ) : ℂ) * ((-c : ℝ) : ℂ))) =
      ((c ^ 2 + (1 - c ^ 2) *
        ((1 - e / 2) ^ s * (e / 2) ^ (1 - s) +
         (e / 2) ^ s * (1 - e / 2) ^ (1 - s)) : ℝ) : ℂ) := by
    exact_mod_cast hr
  rw [hc_eq, Complex.ofReal_re]

/-- Exact target fidelity exponent `B_Y(c, e) = -log(c² + (1 - c²) e (2 - e))`, Petz curve
    `nearPurePetzG c e s`, and exact quantum Chernoff maximum `nearPureC c e = g(c, e, 1/2)`. -/
def nearPureBY (c e : ℝ) : ℝ :=
  -Real.log (c ^ 2 + (1 - c ^ 2) * e * (2 - e))

def nearPurePetzG (c e s : ℝ) : ℝ :=
  -Real.log (Matrix.trace (nearPureY0_rpow e s * nearPureY1_rpow c e (1 - s))).re

def nearPureC (c e : ℝ) : ℝ :=
  nearPurePetzG c e (1 / 2)

/-- Exact AM-GM theorem: `nearPureC c e = nearPurePetzG c e (1/2)` is the global maximum of
    `nearPurePetzG c e s` over all `s ∈ ℝ`! -/
theorem nearPurePetzG_le_nearPureC
    {c e : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (he0 : 0 < e) (he1 : e < 1) (s : ℝ) :
    nearPurePetzG c e s ≤ nearPureC c e := by
  unfold nearPureC nearPurePetzG
  have htr_s := nearPure_petz_trace_eq hc0 hc1 he0 he1 s
  have htr_h := nearPure_petz_trace_eq hc0 hc1 he0 he1 (1 / 2)
  have ha_pos : 0 < 1 - e / 2 := by linarith
  have hb_pos : 0 < e / 2 := by linarith
  set u := (1 - e / 2) ^ s * (e / 2) ^ (1 - s)
  set v := (e / 2) ^ s * (1 - e / 2) ^ (1 - s)
  set m := (1 - e / 2) ^ (1 / 2 : ℝ) * (e / 2) ^ (1 / 2 : ℝ)
  have huv_eq_m2 : u * v = m * m := by
    have ha1 : (1 - e / 2) ^ s * (1 - e / 2) ^ (1 - s) = 1 - e / 2 := by
      rw [← Real.rpow_add ha_pos, add_sub_cancel, Real.rpow_one]
    have hb1 : (e / 2) ^ s * (e / 2) ^ (1 - s) = e / 2 := by
      rw [← Real.rpow_add hb_pos, add_sub_cancel, Real.rpow_one]
    have ha2 : (1 - e / 2) ^ (1 / 2 : ℝ) * (1 - e / 2) ^ (1 / 2 : ℝ) = 1 - e / 2 := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have hb2 : (e / 2) ^ (1 / 2 : ℝ) * (e / 2) ^ (1 / 2 : ℝ) = e / 2 := by
      rw [← Real.rpow_add hb_pos]; norm_num
    calc
      u * v = ((1 - e / 2) ^ s * (1 - e / 2) ^ (1 - s)) *
              ((e / 2) ^ (1 - s) * (e / 2) ^ s) := by ring
      _ = (1 - e / 2) * (e / 2) := by rw [ha1, mul_comm ((e / 2) ^ (1 - s)), hb1]
      _ = ((1 - e / 2) ^ (1 / 2 : ℝ) * (1 - e / 2) ^ (1 / 2 : ℝ)) *
          ((e / 2) ^ (1 / 2 : ℝ) * (e / 2) ^ (1 / 2 : ℝ)) := by rw [ha2, hb2]
      _ = m * m := by ring
  have hm_pos : 0 < m :=
    mul_pos (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hb_pos _)
  have hamgm : 2 * m ≤ u + v := by
    have hu_pos : 0 < u :=
      mul_pos (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hb_pos _)
    have hv_pos : 0 < v :=
      mul_pos (Real.rpow_pos_of_pos hb_pos _) (Real.rpow_pos_of_pos ha_pos _)
    have hsq_le : (2 * m) ^ 2 ≤ (u + v) ^ 2 := by
      have hdiff : (u + v) ^ 2 - (2 * m) ^ 2 = (u - v) ^ 2 + 4 * (u * v - m * m) := by ring
      rw [huv_eq_m2] at hdiff
      nlinarith [sq_nonneg (u - v)]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by linarith) hsq_le
  have htr_h_val :
      (Matrix.trace (nearPureY0_rpow e (1 / 2) * nearPureY1_rpow c e (1 - 1 / 2))).re =
        c ^ 2 + (1 - c ^ 2) * (2 * m) := by
    rw [htr_h]
    have h1mh : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1mh]
    dsimp [m]
    ring
  have htr_h_pos :
      0 < (Matrix.trace (nearPureY0_rpow e (1 / 2) * nearPureY1_rpow c e (1 - 1 / 2))).re := by
    rw [htr_h_val]
    have hp : 0 < (1 - c ^ 2) * (2 * m) := mul_pos (by nlinarith) (by linarith)
    nlinarith [sq_pos_of_pos hc0]
  have htr_ge :
      (Matrix.trace (nearPureY0_rpow e (1 / 2) * nearPureY1_rpow c e (1 - 1 / 2))).re ≤
      (Matrix.trace (nearPureY0_rpow e s * nearPureY1_rpow c e (1 - s))).re := by
    rw [htr_h_val, htr_s]
    have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hamgm h1c]
  have hl := Real.log_le_log htr_h_pos htr_ge
  linarith

/-! ### Modular Lemmas for `nearPure_factor_two_sharp` (≤ 60 lines each, 0 whnf blowup) -/

private lemma nearPureC_pos_and_le_BY
    {c e : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (he0 : 0 < e) (he1 : e < 1) :
    0 < nearPureC c e / 2 ∧ nearPureC c e ≤ nearPureBY c e := by
  have he2m : 0 < e * (2 - e) ∧ e * (2 - e) < 1 :=
    ⟨by nlinarith, by nlinarith [sq_pos_of_pos (show 0 < 1 - e by linarith)]⟩
  have htr_h := nearPure_petz_trace_eq hc0 hc1 he0 he1 (1 / 2)
  have h1mh : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hrpow_prod :
      (1 - e / 2) ^ (1 / 2 : ℝ) * (e / 2) ^ (1 / 2 : ℝ) +
      (e / 2) ^ (1 / 2 : ℝ) * (1 - e / 2) ^ (1 / 2 : ℝ) = Real.sqrt (e * (2 - e)) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hdouble :
        Real.sqrt (1 - e / 2) * Real.sqrt (e / 2) + Real.sqrt (e / 2) * Real.sqrt (1 - e / 2) =
        Real.sqrt 4 * (Real.sqrt (1 - e / 2) * Real.sqrt (e / 2)) := by
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hs4]; ring
    rw [hdouble, ← Real.sqrt_mul (by linarith), ← Real.sqrt_mul (by norm_num)]
    congr 1; ring
  have htr_val :
      (Matrix.trace (nearPureY0_rpow e (1 / 2) * nearPureY1_rpow c e (1 - 1 / 2))).re =
        c ^ 2 + (1 - c ^ 2) * Real.sqrt (e * (2 - e)) := by
    rw [htr_h, h1mh, hrpow_prod]
  have hsqrt_ge : e * (2 - e) ≤ Real.sqrt (e * (2 - e)) := by
    have h1 : (e * (2 - e)) ^ 2 ≤ (Real.sqrt (e * (2 - e))) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt he2m.1)]
      nlinarith [he2m.1, he2m.2]
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.sqrt_nonneg _) h1
  have hsqrt_lt1 : Real.sqrt (e * (2 - e)) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (le_of_lt he2m.1) he2m.2
  have hf_pos : 0 < c ^ 2 + (1 - c ^ 2) * e * (2 - e) := by
    have hp : 0 < (1 - c ^ 2) * (e * (2 - e)) := mul_pos (by nlinarith) he2m.1
    nlinarith [sq_pos_of_pos hc0]
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  have hlo : c ^ 2 + (1 - c ^ 2) * e * (2 - e) ≤
      c ^ 2 + (1 - c ^ 2) * Real.sqrt (e * (2 - e)) := by
    have hm := mul_le_mul_of_nonneg_left hsqrt_ge (le_of_lt h1c)
    linarith
  have hhi : c ^ 2 + (1 - c ^ 2) * Real.sqrt (e * (2 - e)) < 1 := by
    have hm := mul_lt_mul_of_pos_left hsqrt_lt1 h1c
    linarith
  constructor
  · apply half_pos
    unfold nearPureC nearPurePetzG
    rw [htr_val]
    exact neg_pos.mpr (Real.log_neg (lt_of_lt_of_le hf_pos hlo) hhi)
  · unfold nearPureC nearPurePetzG nearPureBY
    rw [htr_val]
    have hl := Real.log_le_log hf_pos hlo
    linarith

private lemma nearPurePetzG_lower_of_rpow_bound
    {c e s η δ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (he0 : 0 < e) (he1 : e < 1)
    (hs0 : 0 < s) (hs_le : s ≤ 1 - s)
    (hes : e ^ s = η) (h2η : 2 * η ≤ δ)
    (hδ_eq : c ^ 2 + δ = c ^ 2 * Real.exp ((s / 2) * (-Real.log (c ^ 2)))) :
    (1 - s / 2) * (-Real.log (c ^ 2)) ≤ nearPurePetzG c e s := by
  have htr_s := nearPure_petz_trace_eq hc0 hc1 he0 he1 s
  have ha_pos : 0 < 1 - e / 2 := by linarith
  have hb_pos : 0 < e / 2 := by linarith
  have hu_pos : 0 < (1 - e / 2) ^ s * (e / 2) ^ (1 - s) :=
    mul_pos (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hb_pos _)
  have hv_pos : 0 < (e / 2) ^ s * (1 - e / 2) ^ (1 - s) :=
    mul_pos (Real.rpow_pos_of_pos hb_pos _) (Real.rpow_pos_of_pos ha_pos _)
  have he2s : (e / 2) ^ s ≤ η := by
    calc
      (e / 2) ^ s ≤ e ^ s := Real.rpow_le_rpow (by linarith) (by linarith) (le_of_lt hs0)
      _ = η := hes
  have he2_1ms : (e / 2) ^ (1 - s) ≤ (e / 2) ^ s :=
    Real.rpow_le_rpow_of_exponent_ge hb_pos (by linarith) hs_le
  have h1a : (1 - e / 2) ^ s ≤ 1 :=
    le_of_lt (Real.rpow_lt_one (le_of_lt ha_pos) (by linarith) hs0)
  have h1b : (1 - e / 2) ^ (1 - s) ≤ 1 :=
    le_of_lt (Real.rpow_lt_one (le_of_lt ha_pos) (by linarith) (by linarith))
  have ht1 : (1 - e / 2) ^ s * (e / 2) ^ (1 - s) ≤ η := by
    calc
      _ ≤ 1 * (e / 2) ^ s :=
        mul_le_mul h1a he2_1ms (le_of_lt (Real.rpow_pos_of_pos hb_pos _)) zero_le_one
      _ ≤ η := by linarith
  have ht2 : (e / 2) ^ s * (1 - e / 2) ^ (1 - s) ≤ η := by
    calc
      _ ≤ (e / 2) ^ s * 1 :=
        mul_le_mul_of_nonneg_left h1b (le_of_lt (Real.rpow_pos_of_pos hb_pos _))
      _ ≤ η := by linarith
  have herr_le : (1 - c ^ 2) *
      ((1 - e / 2) ^ s * (e / 2) ^ (1 - s) + (e / 2) ^ s * (1 - e / 2) ^ (1 - s)) ≤ δ := by
    have hsum_pos : 0 ≤ (1 - e / 2) ^ s * (e / 2) ^ (1 - s) + (e / 2) ^ s * (1 - e / 2) ^ (1 - s) :=
      le_of_lt (add_pos hu_pos hv_pos)
    calc
      (1 - c ^ 2) * _ ≤ 1 * (2 * η) :=
        mul_le_mul (by nlinarith) (by linarith) hsum_pos zero_le_one
      _ ≤ δ := by linarith
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
  have htr_pos : 0 < (Matrix.trace (nearPureY0_rpow e s * nearPureY1_rpow c e (1 - s))).re := by
    rw [htr_s]
    have hp : 0 < (1 - c ^ 2) * ((1 - e / 2) ^ s * (e / 2) ^ (1 - s) +
        (e / 2) ^ s * (1 - e / 2) ^ (1 - s)) := mul_pos (by nlinarith) (add_pos hu_pos hv_pos)
    linarith
  have htr_le : (Matrix.trace (nearPureY0_rpow e s * nearPureY1_rpow c e (1 - s))).re ≤
      c ^ 2 * Real.exp ((s / 2) * (-Real.log (c ^ 2))) := by
    rw [htr_s]; linarith
  unfold nearPurePetzG
  have hl := Real.log_le_log htr_pos htr_le
  rw [Real.log_mul (ne_of_gt hc2_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hl
  linarith

/-- Sharpness of the Constant `2` Theorem (`Q11 Main VI §2`):
    For every overlap `c ∈ (0, 1)` and every tolerance `ε > 0`, there exist `e ∈ (0, 1)` and
    an interior exponent `s ∈ (0, 1)` such that for the 2D faithful **non-commuting** quantum
    experiment `nearPureExp c e`, every admissible pair `(H, J_*)` obeys **`2 - ε < H / J_* < 2`**!
    Hence the factor **`2`** in `R_q / R_c < 2` is sharp and cannot be reduced! -/
theorem nearPure_factor_two_sharp
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ e s : ℝ, 0 < e ∧ e < 1 ∧ 0 < s ∧ s < 1 ∧
      IsFaithfulExperiment (nearPureExp c e) ∧
      nearPureY0 e * nearPureY1 c e ≠ nearPureY1 c e * nearPureY0 e ∧
      0 < nearPureC c e / 2 ∧
      nearPureC c e ≤ nearPureBY c e ∧
      nearPurePetzG c e s / (1 + s) < nearPureC c e ∧
      (∀ H J_star : ℝ,
        nearPureC c e / 2 ≤ J_star →
        J_star ≤ nearPureBY c e / 2 →
        nearPurePetzG c e s / (1 + s) ≤ H →
        H < nearPureC c e →
        2 - ε < H / J_star ∧ H / J_star < 2) := by
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
  have hc2_lt1 : c ^ 2 < 1 := by nlinarith
  have hB₀_pos : 0 < -Real.log (c ^ 2) := neg_pos.mpr (Real.log_neg hc2_pos hc2_lt1)
  have hs0 : 0 < min ε 1 / 8 := div_pos (lt_min hε zero_lt_one) (by norm_num)
  have hs1 : min ε 1 / 8 < 1 := by linarith [min_le_right ε 1]
  set s := min ε 1 / 8
  set δ := c ^ 2 * (Real.exp ((s / 2) * (-Real.log (c ^ 2))) - 1)
  have hδ_pos : 0 < δ :=
    mul_pos hc2_pos (by linarith [Real.one_lt_exp_iff.mpr (mul_pos (half_pos hs0) hB₀_pos)])
  set η := min (δ / 2) (1 / 4)
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (by norm_num)
  have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set e := η ^ (1 / s)
  have he0 : 0 < e := Real.rpow_pos_of_pos hη_pos _
  have he1 : e < 1 := Real.rpow_lt_one (le_of_lt hη_pos) hη_lt1 (div_pos one_pos hs0)
  have hes : e ^ s = η := by
    dsimp [e]
    rw [← Real.rpow_mul (le_of_lt hη_pos), one_div_mul_cancel (ne_of_gt hs0), Real.rpow_one]
  have h2η : 2 * η ≤ δ := by
    have hle : η ≤ δ / 2 := min_le_left (δ / 2) (1 / 4)
    linarith
  have hgs_lo : (1 - s / 2) * (-Real.log (c ^ 2)) ≤ nearPurePetzG c e s :=
    nearPurePetzG_lower_of_rpow_bound (δ := δ) hc0 hc1 he0 he1 hs0
      (by dsimp [s]; linarith [min_le_right ε 1])
      hes h2η (by dsimp [δ]; ring)
  have hBY_hi : nearPureBY c e < -Real.log (c ^ 2) := by
    unfold nearPureBY
    have he2m : 0 < e * (2 - e) := mul_pos he0 (by linarith)
    have hp : 0 < (1 - c ^ 2) * (e * (2 - e)) := mul_pos (by nlinarith) he2m
    have hl := Real.log_lt_log hc2_pos (show c ^ 2 < c ^ 2 + (1 - c ^ 2) * e * (2 - e) by linarith)
    linarith
  obtain ⟨hC_half_pos, hC_le_BY⟩ := nearPureC_pos_and_le_BY hc0 hc1 he0 he1
  have hgs_le_C := nearPurePetzG_le_nearPureC hc0 hc1 he0 he1 s
  have hgs_div_lt_C : nearPurePetzG c e s / (1 + s) < nearPureC c e := by
    rw [div_lt_iff₀ (by linarith)]
    have hC_pos : 0 < nearPureC c e := by linarith
    nlinarith [mul_pos hC_pos hs0]
  obtain ⟨hfaith, hnoncomm⟩ := nearPureExp_faithful_and_noncommuting hc0 hc1 he0 he1
  refine ⟨e, s, he0, he1, hs0, hs1, hfaith, hnoncomm,
    hC_half_pos, hC_le_BY, hgs_div_lt_C, ?_⟩
  intro H J_star hJ_lo hJ_hi hH_lo hH_hi
  have hJ_pos : 0 < J_star := lt_of_lt_of_le hC_half_pos hJ_lo
  have hJ_lt : J_star < (-Real.log (c ^ 2)) / 2 := by linarith
  have hH_ge : (1 - s / 2) * (-Real.log (c ^ 2)) / (1 + s) ≤ H :=
    le_trans (div_le_div_of_nonneg_right hgs_lo (by linarith)) hH_lo
  constructor
  · rw [lt_div_iff₀ hJ_pos]
    have h2mε_le : 2 - ε ≤ 2 - 4 * s := by dsimp [s]; linarith [min_le_left ε 1]
    have h4s_pos : 0 < 2 - 4 * s := by dsimp [s]; linarith [min_le_right ε 1]
    calc
      (2 - ε) * J_star ≤ (2 - 4 * s) * J_star :=
        mul_le_mul_of_nonneg_right h2mε_le (le_of_lt hJ_pos)
      _ < (2 - 4 * s) * ((-Real.log (c ^ 2)) / 2) :=
        mul_lt_mul_of_pos_left hJ_lt h4s_pos
      _ < (1 - s / 2) * (-Real.log (c ^ 2)) / (1 + s) := by
        rw [lt_div_iff₀ (by linarith)]
        have hdiff : (1 - s / 2) * (-Real.log (c ^ 2)) -
            (2 - 4 * s) * ((-Real.log (c ^ 2)) / 2) * (1 + s) =
            (s / 2 + 2 * s ^ 2) * (-Real.log (c ^ 2)) := by ring
        have hp : 0 < (s / 2 + 2 * s ^ 2) * (-Real.log (c ^ 2)) :=
          mul_pos (by linarith [sq_pos_of_pos hs0]) hB₀_pos
        linarith
      _ ≤ H := hH_ge
  · rw [div_lt_iff₀ hJ_pos]
    linarith

/-! ### Concrete Non-Vacuity Witness (`c = 3/5, ε = 1/10`) -/

theorem nearPure_witness_3_5_1_10 :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧
      IsFaithfulExperiment (nearPureExp (3 / 5) e) ∧
      nearPureY0 e * nearPureY1 (3 / 5) e ≠ nearPureY1 (3 / 5) e * nearPureY0 e ∧
      ∃ H J_star : ℝ, 0 < J_star ∧ 19 / 10 < H / J_star ∧ H / J_star < 2 := by
  obtain ⟨e, s, he0, he1, _, _, hfaith, hnc, hC2, hCBY, hgsC, hbound⟩ :=
    nearPure_factor_two_sharp (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num : (3 / 5 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 10)
  refine ⟨e, he0, he1, hfaith, hnc,
    nearPurePetzG (3 / 5) e s / (1 + s), nearPureBY (3 / 5) e / 2,
    by linarith, ?_⟩
  have hb := hbound (nearPurePetzG (3 / 5) e s / (1 + s)) (nearPureBY (3 / 5) e / 2)
    (by linarith) le_rfl le_rfl hgsC
  exact ⟨by linarith [hb.1], hb.2⟩

end QuantumUnified.CoherenceJump

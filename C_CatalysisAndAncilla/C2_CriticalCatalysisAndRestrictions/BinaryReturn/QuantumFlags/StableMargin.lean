import QuantumFlags.PairData
import QuantumFlags.FiniteTest
import QuantumFlags.LogWindow
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace QuantumFlags

theorem four_gain : 2 * (Real.log 2 / 3) + 335 / 10000 < entropy P Q := by
  have h := log_ratio (pp/qp) ((one_le_div qp_pos).mpr qp_lt_pp.le)
  have u : pp * (2 * (pp / qp - 1) / (pp / qp + 1)) =
      2 * pp * (pp - qp) / (pp + qp) := by
    have ha := qp_pos
    have hb := pp_pos
    field_simp
  have s := mul_le_mul_of_nonneg_left h pp_pos.le
  rw [u] at s
  have m : -10 < Real.log (pm/qm) := (abs_lt.mp
    (log_likelihood _ (likelihood_bounds 3).1 (likelihood_bounds 3).2)).1
  have l1 : Real.log (((4:ℝ)/9)/(1/9)) = 2 * Real.log 2 := by
    rw [show ((4:ℝ)/9)/(1/9) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have l2 : Real.log (((1:ℝ)/9)/(4/9)) = -(2 * Real.log 2) := by
    rw [show ((1:ℝ)/9)/(4/9) = (2^2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  unfold entropy
  rw [Fin.sum_univ_four]
  change _ < 4/9 * Real.log ((4/9)/(1/9)) + 1/9 * Real.log ((1/9)/(4/9)) +
    pp * Real.log (pp/qp) + pm * Real.log (pm/qm)
  rw [l1,l2]
  linarith only [pair_gain, s, mul_lt_mul_of_pos_left m pm_pos]

def flagged (u : Fin 4 → ℝ) : Fin 5 → ℝ :=
  Fin.cons ((1-eta)*(4/15)+eta/2)
    (fun i => (1-eta)*(11/15)*u i + if i = 0 then eta/2 else 0)

def ratio : Fin 5 → ℝ := Fin.cons 1 (fun i => P i / Q i)

theorem ratio_pos (i : Fin 5) : 0 < ratio i := by
  cases i using Fin.cases with
  | zero => exact zero_lt_one
  | succ j => exact div_pos (P_pos j) (Q_pos j)

theorem ratio_window (i : Fin 5) : |Real.log (ratio i)| ≤ 10 := by
  cases i using Fin.cases with
  | zero => norm_num [ratio]
  | succ j => exact (log_likelihood _ (likelihood_bounds j).1 (likelihood_bounds j).2).le

theorem flagged_pos (u : Fin 4 → ℝ) (h : ∀ i, 0 < u i) (i : Fin 5) :
    0 < flagged u i := by
  have e := eta_pos
  have he := sub_pos.mpr eta_lt_one
  cases i using Fin.cases with
  | zero =>
    change 0 < (1-eta)*(4/15)+eta/2
    positivity
  | succ j =>
    change 0 < (1-eta)*(11/15)*u j + if j = 0 then eta/2 else 0
    have := h j
    split <;> positivity

theorem flagged_mass (u : Fin 4 → ℝ) (h : ∑ i, u i = 1) : ∑ i, flagged u i = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [flagged, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib,
    ← Finset.mul_sum, h]
  simp
  ring

theorem flagged_score :
    score (flagged P) (flagged Q) ratio =
      (1-eta)*(11/15)*entropy P Q + eta/2 * (Real.log 4 - 3) := by
  let a := (1-eta)*(11/15)
  have row (i : Fin 4) :
      flagged P i.succ * Real.log (ratio i.succ) - flagged Q i.succ * (ratio i.succ - 1) =
      a * (P i * Real.log (P i/Q i)) - a * (P i-Q i) +
        if i = 0 then eta/2 * (Real.log 4 - 3) else 0 := by
    have e : Q i * (P i / Q i) = P i := mul_div_cancel₀ _ (Q_pos i).ne'
    simp only [flagged, ratio, Fin.cons_succ, a]
    split
    · subst i
      have hz : P 0 / Q 0 = 4 := by norm_num [P,Q]
      rw [hz] at e ⊢
      linear_combination -(1-eta)*(11/15)*e
    · linear_combination -(1-eta)*(11/15)*e
  unfold score
  rw [Fin.sum_univ_succ]
  have hz : flagged P 0 * Real.log (ratio 0) - flagged Q 0 * (ratio 0 - 1) = 0 := by
    simp [ratio]
  simp_rw [row]
  rw [hz, zero_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_sub_distrib, P_sum, Q_sum]
  simp [a, entropy]

theorem observed_radius (u : Fin 5 → ℝ) (hu : ∀ i, 0 ≤ u i)
    (su : ∑ i, u i = 1) (e : ℝ) (err : ∑ i, |u i - flagged P i| ≤ 2*e) :
    Real.log 2 / 3 + eta + 4/15 * entropy P Q + 208/1000000 - 20*e <
      entropy u (flagged Q) := by
  apply lt_of_lt_of_le _ (entropy_test u _ ratio hu (flagged_pos Q Q_pos) ratio_pos su
    (flagged_mass Q Q_sum))
  apply lt_of_lt_of_le _ (score_shift _ _ _ _ _ _ (by norm_num : (0:ℝ) ≤ 10) ratio_window err)
  rw [flagged_score]
  have hp := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  unfold eta
  linarith only [four_gain, log_two_upper, hp]

theorem tenfold_radius (u : Fin 5 → ℝ) (hu : ∀ i, 0 ≤ u i)
    (su : ∑ i, u i = 1) (err : ∑ i, |u i - flagged P i| ≤ 2*(10*eta)) :
    Real.log 2 / 3 + eta + 4/15 * entropy P Q + 8/1000000 <
      entropy u (flagged Q) := by
  have h := observed_radius u hu su _ err
  unfold eta at *
  linarith only [h]

theorem stable_observation (u : Fin 5 → ℝ) (hu : ∀ i, 0 ≤ u i)
    (su : ∑ i, u i = 1) (err : ∑ i, |u i - flagged P i| ≤ 2*eta) :
    Real.log 2 / 3 + eta + 4/15 * entropy P Q + 1/6000 < entropy u (flagged Q) := by
  have h := observed_radius u hu su _ err
  unfold eta at *
  linarith only [h]

theorem stable_exclusion {A : Type*} (adm : A → Prop) (u : Fin 5 → ℝ)
    (hu : ∀ i, 0 ≤ u i) (su : ∑ i, u i = 1) (err : ∑ i, |u i - flagged P i| ≤ 2*eta)
    (bound : ∀ a, adm a → entropy u (flagged Q) ≤
      Real.log 2 / 3 + eta + 4/15 * entropy P Q) : ¬ ∃ a, adm a := by
  rintro ⟨a,ha⟩
  linarith only [stable_observation u hu su err, bound a ha]

end QuantumFlags

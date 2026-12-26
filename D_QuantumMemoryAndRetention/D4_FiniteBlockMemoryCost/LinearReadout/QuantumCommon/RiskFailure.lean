import QuantumCommon.RiskLabels

/-! Private success symbols and the common output on failure. -/
noncomputable section
namespace QuantumCommon

variable {O : Type}

def riskPrivate (i : Fin 2) (f : ℝ) (X : O → ℝ) : Fin 2 ⊕ O → ℝ :=
  Sum.elim (fun j => if j = i then 1 - f else 0) (fun t => f * X t)

variable [Fintype O] {J I : Type} [Fintype J] [Fintype I] {C f g : ℝ}

private theorem risk_private_le (hc : 1 ≤ C) (hf : f ∈ Set.Icc 0 (1 / C)) : f ≤ 1 :=
  hf.2.trans ((div_le_iff₀ (zero_lt_one.trans_le hc)).mpr (by simpa using hc))

theorem risk_private_sum (i : Fin 2) (f : ℝ) {X : O → ℝ} (hs : ∑ t, X t = 1) :
    ∑ t, riskPrivate i f X t = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [riskPrivate, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hs, mul_one]
  simp

theorem risk_private_prob (i : Fin 2) {X : J → O → ℝ} (hc : 1 ≤ C)
    (hf : f ∈ Set.Icc 0 (1 / C)) (hx : ∀ j t, 0 ≤ X j t) (hs : ∑ j, ∑ t, X j t = 1) :
    (∀ t, 0 ≤ riskPrivate i f (riskLabel X) t) ∧ ∑ t, riskPrivate i f (riskLabel X) t = 1 := by
  constructor
  · intro t
    cases t with
    | inl a =>
      change 0 ≤ if a = i then 1 - f else 0
      split
      · exact sub_nonneg.mpr (risk_private_le hc hf)
      · exact le_rfl
    | inr t => exact mul_nonneg hf.1 (hx t.1 t.2)
  · apply risk_private_sum
    rw [Fintype.sum_prod_type]
    exact hs

theorem risk_private_bound {X Y : O → ℝ} (hc : 1 ≤ C)
    (hf : f ∈ Set.Icc 0 (1 / C)) (hg : g ∈ Set.Icc 0 (1 / C))
    (hx : ∀ t, 0 ≤ X t) (hy : ∀ t, 0 ≤ Y t) {u : ℝ} (hu : 0 ≤ u) :
    readoutRisk (riskPrivate 0 f X) (riskPrivate 1 g Y) u ≤
      (1 / C) * readoutRisk X Y u := by
  have hf' := sub_nonneg.mpr (risk_private_le hc hf)
  have hg' := mul_nonneg hu (sub_nonneg.mpr (risk_private_le hc hg))
  have hc' := zero_lt_one.trans_le hc
  unfold readoutRisk
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Finset.mul_sum]
  simp only [riskPrivate, Sum.elim_inl, Sum.elim_inr, eq_self, ite_true, zero_ne_one,
    one_ne_zero, ite_false, mul_zero, min_eq_right hf', min_eq_left hg', zero_add]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [mul_min_of_nonneg _ _ (by positivity), mul_left_comm u g]
  exact min_le_min (mul_le_mul_of_nonneg_right hf.2 (hx t))
    (mul_le_mul_of_nonneg_right hg.2 (mul_nonneg hu (hy t)))

theorem risk_failure {P Q : J → I → ℝ} {X Y : J → O → ℝ} (hc : 1 ≤ C)
    (hf : f ∈ Set.Icc 0 (1 / C)) (hg : g ∈ Set.Icc 0 (1 / C))
    (hx : ∀ j t, 0 ≤ X j t) (hy : ∀ j t, 0 ≤ Y j t)
    (h : ∀ j, ∀ u, 0 ≤ u → readoutRisk (X j) (Y j) u ≤ C * readoutRisk (P j) (Q j) u) :
    ∀ u, 0 ≤ u → readoutRisk (riskPrivate 0 f (riskLabel X))
      (riskPrivate 1 g (riskLabel Y)) u ≤ readoutRisk (riskForget P) (riskForget Q) u := by
  intro u hu
  have hc' := zero_lt_one.trans_le hc
  refine (risk_private_bound (X := riskLabel X) (Y := riskLabel Y) hc hf hg
    (fun t => hx t.1 t.2) (fun t => hy t.1 t.2) hu).trans ?_
  refine (mul_le_mul_of_nonneg_left (risk_labels hc'.le h u hu) (by positivity : 0 ≤ 1 / C)).trans ?_
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hc'.ne', one_mul]

end QuantumCommon


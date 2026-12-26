import QuantumCommon.RiskData

/-! Forgetting a classical label can only increase binary testing risk. -/
noncomputable section
namespace QuantumCommon

variable {J I O : Type}

def riskForget [Fintype J] (P : J → I → ℝ) (i : I) : ℝ := ∑ j, P j i

def riskLabel (X : J → O → ℝ) (t : J × O) : ℝ := X t.1 t.2

variable [Fintype J] [Fintype I] [Fintype O]

theorem risk_label_sum (X Y : J → O → ℝ) (u : ℝ) :
    readoutRisk (riskLabel X) (riskLabel Y) u = ∑ j, readoutRisk (X j) (Y j) u := by
  simp only [readoutRisk, Fintype.sum_prod_type, riskLabel]

theorem risk_forget (P Q : J → I → ℝ) (u : ℝ) :
    ∑ j, readoutRisk (P j) (Q j) u ≤ readoutRisk (riskForget P) (riskForget Q) u := by
  unfold readoutRisk riskForget
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => le_min ?_ ?_
  · exact Finset.sum_le_sum fun j _ => min_le_left _ _
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => min_le_right _ _

theorem risk_labels {P Q : J → I → ℝ} {X Y : J → O → ℝ} {C : ℝ}
    (hc : 0 ≤ C)
    (h : ∀ j, ∀ u, 0 ≤ u → readoutRisk (X j) (Y j) u ≤ C * readoutRisk (P j) (Q j) u) :
    ∀ u, 0 ≤ u → readoutRisk (riskLabel X) (riskLabel Y) u ≤
      C * readoutRisk (riskForget P) (riskForget Q) u := by
  intro u hu
  rw [risk_label_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (risk_forget P Q u) hc)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h j u hu

end QuantumCommon

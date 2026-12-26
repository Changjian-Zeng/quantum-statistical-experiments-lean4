import QuantumCommon.RiskFrame

/-! Risk of the disjoint union of all pair outputs and the residual outcomes. -/
noncomputable section
namespace QuantumCommon

variable {I O : Type} [Fintype I] [Fintype O] {d : ℕ}

def riskJoin (X : Fin d → Fin d → O → ℝ) (R : Fin d → ℝ) :
    ((Fin d × Fin d) × O) ⊕ Fin d → ℝ :=
  Sum.elim (fun t => X t.1.1 t.1.2 t.2) R

theorem risk_join (X Y : Fin d → Fin d → O → ℝ) (R S : Fin d → ℝ) (u : ℝ) :
    readoutRisk (riskJoin X R) (riskJoin Y S) u =
      (∑ i, ∑ j, readoutRisk (X i j) (Y i j) u) + readoutRisk R S u := by
  simp only [readoutRisk, riskJoin, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Sum.elim_inl, Sum.elim_inr]

theorem risk_collect {V δ Z : Fin d → Fin d → ℝ} {r : Fin d → ℝ} {w : ℝ}
    (hw : 0 ≤ w) (hv : ∑ i, ∑ j, V i j ≤ 2 * (d : ℝ) * w)
    (hδ : ∀ i, ∑ j, δ i j ≤ 3/32)
    (hz : ∀ i j, Z i j ≤ 512 * (d : ℝ) * V i j + (49152 * (d : ℝ) * w) * δ i j)
    (hr : ∀ i, r i ≤ 8192 * (d : ℝ) * w) :
    (∑ i, ∑ j, Z i j) + ∑ i, r i ≤ 13824 * (d : ℝ)^2 * w := by
  have hs : ∑ i, ∑ j, δ i j ≤ (d : ℝ) * (3/32) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hδ i)
  have ht : ∑ i, r i ≤ (d : ℝ) * (8192 * (d : ℝ) * w) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
  calc
    _ ≤ (∑ i, ∑ j, (512 * (d : ℝ) * V i j + (49152 * (d : ℝ) * w) * δ i j)) +
        (d : ℝ) * (8192 * (d : ℝ) * w) :=
      add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hz i j) ht
    _ = 512 * (d : ℝ) * (∑ i, ∑ j, V i j) +
        (49152 * (d : ℝ) * w) * (∑ i, ∑ j, δ i j) + (d : ℝ) * (8192 * (d : ℝ) * w) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 512 * (d : ℝ) * (2 * (d : ℝ) * w) +
        (49152 * (d : ℝ) * w) * ((d : ℝ) * (3/32)) + (d : ℝ) * (8192 * (d : ℝ) * w) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity))
        (mul_le_mul_of_nonneg_left hs (by positivity))) le_rfl
    _ = _ := by ring

/-- Both tables are fixed before the prior is varied. -/
theorem risk_total (W : Fin d → Fin d → Prop) [DecidableRel W]
    {δ : Fin d → Fin d → ℝ} {P Q : I → ℝ} {A B : Fin d → I → ℝ}
    {X Y : Fin d → Fin d → O → ℝ} {R S : Fin d → ℝ}
    (hP : ∀ l, 0 ≤ P l) (hQ : ∀ l, 0 ≤ Q l)
    (ha : ∀ i l, 0 ≤ A i l) (hb : ∀ j l, 0 ≤ B j l)
    (hA : ∀ l, ∑ i, A i l ≤ 2 * P l) (hB : ∀ l, ∑ j, B j l ≤ 2 * Q l)
    (hrow : ∀ i, (∑ j, if W i j then δ i j else 0) ≤ 3/32)
    (hcell : ∀ i j, W i j → ∀ u, 0 ≤ u →
      readoutRisk (X i j) (Y i j) u ≤ 512 * (d : ℝ) * readoutRisk (A i) (B j) u +
        (49152 * (d : ℝ) * readoutRisk P Q u) * δ i j)
    (hzero : ∀ i j, ¬ W i j → X i j = 0 ∧ Y i j = 0)
    (hrest : ∀ i, ∀ u, 0 ≤ u → min (R i) (u * S i) ≤ 8192 * (d : ℝ) * readoutRisk P Q u) :
    ∀ u, 0 ≤ u → readoutRisk (riskJoin X R) (riskJoin Y S) u ≤
      (2 : ℝ)^14 * (d : ℝ)^2 * readoutRisk P Q u := by
  intro u hu
  rw [risk_join]
  have hw := readout_risk_nonneg hP hQ hu
  refine le_trans (b := 13824 * (d : ℝ)^2 * readoutRisk P Q u) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hw)
  refine risk_collect (V := fun i j => readoutRisk (A i) (B j) u)
    (δ := fun i j => if W i j then δ i j else 0)
    (Z := fun i j => readoutRisk (X i j) (Y i j) u) (r := fun i => min (R i) (u * S i))
    hw (risk_frame hA hB hu) hrow ?_ (fun i => hrest i u hu)
  intro i j
  by_cases h : W i j
  · rw [ite_eq_left h]
    exact hcell i j h u hu
  · obtain ⟨hx, hy⟩ := hzero i j h
    have hz : readoutRisk (X i j) (Y i j) u = 0 := by simp [hx, hy, readoutRisk]
    rw [ite_eq_right h, hz, mul_zero, add_zero]
    exact mul_nonneg (by positivity) (readout_risk_nonneg (ha i) (hb j) hu)

end QuantumCommon


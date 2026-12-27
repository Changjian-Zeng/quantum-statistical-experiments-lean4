import NobExWeights

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {T D : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
variable {L : ℕ}

theorem weighted_tail (A : Unit ⊕ T → Sq D) (ha : ∀ i, (A i).PosSemidef)
    {μ : ℝ} (hu : μ ≤ 1) (hA : ∑ i, AuditWeight i • A i ≤ (1 - μ/2) • (1:Sq D))
    (f : (Fin L → Unit ⊕ T) → Prop) [DecidablePred f] (q : ℕ)
    (hf : ∀ w, f w → massCount w ≤ q)
    (h : (q:ℝ) ≤ μ * L/2) :
    (∑ w with f w, SlotTensor (fun j => A (w j))) ≤ Real.exp (-μ * L/8) • (1:Sq (Fin L → D)) := by
  have hw (w : Fin L → Unit ⊕ T) :
      0 ≤ SlotTensor (fun j => A (w j)) :=
    (piMat_pos (E := fun _ : Fin L => D) (A := fun j => A (w j)) (fun j => ha _)).nonneg
  have hn : (∑ i, AuditWeight i • A i).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro i _
    apply (ha _).smul
    cases i <;> norm_num 
  have ht : Tens L (∑ i, AuditWeight i • A i) ≤ (1 - μ/2)^L • (1:Sq (Fin L → D)) := by
    have hle := piMat_mono (E := fun _ : Fin L => D) (A := fun _ => ∑ i, AuditWeight i • A i)
      (B := fun _ => (1 - μ/2) • (1:Sq D)) (fun _ => hn) (fun _ => hA)
    rw [piMat_smul,piMat_one,prod_const,card_univ,Fintype.card_fin] at hle
    exact hle
  calc
    _ ≤ (2:ℝ)^q • (∑ w : Fin L → Unit ⊕ T, ((2:ℝ)⁻¹^massCount w) • SlotTensor (fun j => A (w j))) := by
      rw [Finset.sum_filter,Finset.smul_sum]
      apply Finset.sum_le_sum
      intro w _
      rw [smul_smul]
      split
      · nth_rw 1 [← one_smul ℝ (SlotTensor (fun j => A (w j)))]
        apply smul_le_smul_of_nonneg_right _ (hw w)
        rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
        exact pow_le_pow_right₀ (by norm_num) (hf w ‹_›)
      exact smul_nonneg (by positivity) (hw w)
    _ ≤ (2:ℝ)^q • ((1-μ/2)^L • (1:Sq (Fin L → D))) := by
      rw [half_word_sum]
      exact smul_le_smul_of_nonneg_left ht (by positivity)
    _ ≤ _ := by
      rw [smul_smul]
      exact smul_le_smul_of_nonneg_right (exp_weight_bound hu h) zero_le_one

end NonorthogonalBalancing

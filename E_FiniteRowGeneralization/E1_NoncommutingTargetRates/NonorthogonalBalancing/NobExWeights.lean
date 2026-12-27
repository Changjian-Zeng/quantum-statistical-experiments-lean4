import CentralTargetRates

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker


variable {T D : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
variable {L : ℕ}

scoped notation "AuditWeight" => (fun {τ : Type} (a : Unit ⊕ τ) =>
  Sum.elim (fun _ => (1:ℝ)) (fun _ => 1/2) a)
def massCount (w : Fin L → Unit ⊕ T) : ℕ :=
    ∑ i : T, (univ.filter (fun j => w j = Sum.inr i)).card

theorem mass_weight (w : Fin L → Unit ⊕ T) :
    (∏ j, AuditWeight (w j)) = (2 : ℝ)⁻¹ ^ massCount w := by
  unfold massCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro j _
  cases w j with
  | inl a => simp 
  | inr i => simp [one_div]

theorem exp_weight_bound {μ : ℝ} {q : ℕ} (hu : μ ≤ 1)
    (h : (q:ℝ) ≤ μ * L/2) :
    (2:ℝ) ^ q * (1 - μ/2) ^ L ≤ Real.exp (-μ * L/8) := by
  have h₂ : (2:ℝ) ≤ Real.exp (3/4) := by
    have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/20+1) (Real.add_one_le_exp _) 5
    rw [← Real.exp_nat_mul] at t
    norm_num at t
    linarith
  have hm : 1 - μ/2 ≤ Real.exp (-μ/2) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (by norm_num) h₂ q)
    (pow_le_pow_left₀ (by linarith) hm L) (pow_nonneg (by linarith) _)
    (pow_nonneg (Real.exp_pos _).le _))
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith

omit [Fintype D] [DecidableEq D] [DecidableEq T] in
theorem full_word_sum (A : T → Sq D) :
    ∑ w : Fin L → T, SlotTensor (fun j => A (w j)) =
      Tens L (∑ i, A i) := by
  ext x y
  simp only [Matrix.sum_apply,Matrix.of_apply,Fintype.prod_sum]

omit [DecidableEq T] in
theorem one_word_sum (A : T → Sq D) (h : ∑ i, A i = 1) :
    ∑ w : Fin L → T, SlotTensor (fun j => A (w j)) = 1 := by
  rw [full_word_sum,h]
  exact piMat_one (J := Fin L) (fun _ => D)

omit [Fintype D] [DecidableEq D] in
theorem half_word_sum (A : Unit ⊕ T → Sq D) :
    ∑ w : Fin L → Unit ⊕ T, ((2 : ℝ)⁻¹ ^ massCount w) • SlotTensor (fun j => A (w j)) =
      Tens L (∑ i, AuditWeight i • A i) := by
  rw [← full_word_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [← mass_weight]
  exact (piMat_smul (J := Fin L) (F := fun _ => D) (E := fun _ => D)
    (fun j => AuditWeight (w j)) (fun j => A (w j))).symm

end NonorthogonalBalancing

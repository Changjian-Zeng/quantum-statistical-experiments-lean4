import NobExWeights

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {T D : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
variable [Nonempty T]

scoped notation "ExclusionMean" => (fun {τ ι : Type} [Fintype τ] [DecidableEq ι] (P : τ → Sq ι) =>
  (Fintype.card τ : ℝ)⁻¹ • ∑ i, (1 - P i))

omit [Fintype T] [Nonempty T] [DecidableEq T] in
theorem defect_positive (P : T → Sq D)
    (hs : ∀ i, (P i)ᴴ = P i) (hp : ∀ i, P i * P i = P i) (i : T) :
    (1-P i).PosSemidef :=
  projection_positive (by rw [conjTranspose_sub,conjTranspose_one,hs])
    (by rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp,sub_self,sub_zero])

omit [DecidableEq T] in
theorem exclusion_effects (P : T → Sq D)
    (hs : ∀ i, (P i)ᴴ = P i) (hp : ∀ i, P i * P i = P i)
    {μ : ℝ} (hμ : μ • (1:Sq D) ≤ ExclusionMean P) :
    ∃ A : Unit ⊕ T → Sq D, (∀ a, (A a).PosSemidef) ∧ (∑ a, A a) = 1 ∧
      (∀ i, A (.inr i) * P i = 0) ∧
      (∑ a, AuditWeight a • A a) ≤ (1-μ/2) • (1:Sq D) := by
  let b := (Fintype.card T:ℝ)⁻¹
  have hb : 0 ≤ b := by unfold b; positivity
  let A : Unit ⊕ T → Sq D := Sum.elim (fun _ => b • ∑ i, P i) (fun i => b • (1 - P i))
  have hsum : (∑ a, A a) = 1 := by
    simp only [A,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
      ← Finset.smul_sum,← smul_add,Finset.sum_sub_distrib]
    rw [add_sub_cancel,Finset.sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul,inv_mul_cancel₀ (by positivity : (Fintype.card T:ℝ) ≠ 0),one_smul]
  refine ⟨A,?_,hsum,?_,?_⟩
  · rintro (x|i)
    · exact (Matrix.posSemidef_sum _ (fun i _ => projection_positive (hs i) (hp i))).smul hb
    exact (defect_positive P hs hp i).smul hb
  · intro i
    simp [A,Matrix.sub_mul,hp]
  have he : (∑ a, AuditWeight a • A a) = 1 - (1/2:ℝ) • ExclusionMean P := by
    calc
      _ = (∑ a, A a) - (1/2:ℝ) • ExclusionMean P := by
        simp only [Fintype.sum_sum_type,A,Fintype.sum_unique,Sum.elim_inl,
          Sum.elim_inr,one_smul,← Finset.smul_sum,b]
        module
      _ = _ := by rw [hsum]
  rw [he,sub_smul,one_smul,show μ/2 = (1/2)*μ by ring,mul_smul]
  exact sub_le_sub_left (smul_le_smul_of_nonneg_left hμ (by norm_num : (0:ℝ) ≤ 1/2)) _

end NonorthogonalBalancing

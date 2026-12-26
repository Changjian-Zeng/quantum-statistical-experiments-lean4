import CatalystCenterPetz.CatalystCenterReduction

/-! Converting a single copy with an independent return is sufficient
for unit asymptotic rate with that same catalyst. -/
namespace QuantumSynergy
open CatalystCenterPetz

private theorem one_coordinate {h a : ℕ} (X : Experiment h a) :
    ExactConvertible (expTensorPow X 1) X ∧ ExactConvertible X (expTensorPow X 1) := by
  let e : Fin (a ^ 1) ≃ Fin a := (tensorCommEquiv 1 a).trans (finMulOneEquiv a)
  have act (i : Fin h) : (equivCPTP e).apply (expTensorPow X 1 i) = X i := by
    change (equivCPTP ((tensorCommEquiv 1 a).trans (finMulOneEquiv a))).apply
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ X i) = X i
    rw [equivCPTP_trans_apply,equivCPTP_tensorCommEquiv_apply]
    ext j k
    have coord (t : Fin a) : (finMulOneEquiv a).symm t =
        finProdFinEquiv (t, ⟨0,Nat.one_pos⟩) := rfl
    rw [equivCPTP_apply_entry,coord,coord,matTensor_apply,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply,Matrix.one_apply_eq,mul_one]
  refine ⟨⟨equivCPTP e,act⟩,⟨equivCPTP e.symm,fun i => ?_⟩⟩
  rw [← act i,equivCPTP_symm_comp_apply]

theorem single_rate {h a b d : ℕ} (hb : 0 < b)
    (X : Experiment h a) (hx : IsFaithfulExperiment X) (inj : Function.Injective X)
    (Y : Experiment h b) (hy : IsValidExperiment Y)
    (K : Experiment h d) (hk : IsPairwiseNonOrthogonal K)
    (hc : CatalyticConvertibleWith X Y K) : 1 ≤ catalyticAsymptoticRate X Y K := by
  have block : CatalyticConvertibleWith (expTensorPow X 1) (expTensorPow Y 1) K :=
    ((one_coordinate X).1.tensor (ExactConvertible.refl K)).trans
      (ExactConvertible.trans hc ((one_coordinate Y).2.tensor (ExactConvertible.refl K)))
  obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp hk.1 K
  rw [catalyst_center_rate_decomposition hb X hx inj Y hy K hk.2.1 D]
  simpa using single_block_catalytic_rate_le_iInf_minimalCentral
    hb X hx inj Y hy K hk.2.1 D Nat.one_pos block

end QuantumSynergy

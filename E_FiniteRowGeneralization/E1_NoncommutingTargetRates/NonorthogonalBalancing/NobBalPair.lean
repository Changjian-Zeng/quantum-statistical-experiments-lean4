import NobBalCone

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {X Y I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype I] [DecidableEq I]

theorem bal_pair_effect (S : Submodule ℂ (Matrix Y X ℂ)) (P Q : I → Matrix Y X ℂ)
    (hP : ∀ i, P i ∈ S) (hQ : ∀ i, Q i ∈ S) (A : Sq I) (ha : ‖A‖ ≤ 1) :
    balCone S (((∑ i, (P i)ᴴ * P i) + ∑ i, (Q i)ᴴ * Q i) +
      (balPair P Q A + (balPair P Q A)ᴴ)) := by
  have h : 0 ≤ 1 - Aᴴ * A := sub_nonneg.mpr
    (by simpa using bal_gram_le A 1 ha)
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  change 1-Aᴴ*A = Bᴴ*B at hB
  have hc := bal_add
    (bal_rows (fun i => P i + balMix A Q i)
      (fun i => S.add_mem (hP i) (bal_mix_mem S A Q hQ i)))
    (bal_rows (balMix B Q) (bal_mix_mem S B Q hQ))
  have hd : (∑ i, (balMix A Q i)ᴴ * P i) = (balPair P Q A)ᴴ := by
    rw [← bal_pair_mix]
    simp only [Matrix.conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose]
  have he : balPair Q Q (1-Aᴴ*A) = (∑ i, (Q i)ᴴ * Q i) - balPair Q Q (Aᴴ*A) := by
    rw [← bal_pair_one]
    simp only [balPair,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib]
  simp only [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Finset.sum_add_distrib,
    bal_mix_gram,← hB,he,hd,bal_pair_mix] at hc
  convert hc using 1
  abel

end NonorthogonalBalancing

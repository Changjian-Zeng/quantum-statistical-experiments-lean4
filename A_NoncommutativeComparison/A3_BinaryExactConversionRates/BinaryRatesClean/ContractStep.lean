import ContractTest
import ContractScalar
import ContractChannel

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid JointLift
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2000000

variable {D : Type} [Fintype D] [DecidableEq D]

theorem contract_test {K L X Y : Sq D} (h : Kᴴ*K + Lᴴ*L = 1)
    (hg : (Y*K)ᴴ*(Y*K) = Xᴴ*X) {s δ t : ℝ} (hu : s < 1)
    (q : ∀ (I : Type) [Fintype I] [DecidableEq I] (T : Sq (I × D)), T.PosSemidef →
      Signed s (exp ((-s*δ)*((1-s)⁻¹)) * statistic s X T +
        exp ((-s*t)*((1-s)⁻¹)) *
          statistic s (1:Sq D) (((1:Sq I) ⊗ₖ L)*T*((1:Sq I) ⊗ₖ L)ᴴ))
        (statistic s X T)) :
    Full (contractChannel K L h) X
      (fromBlocks (exp (-s*δ/2) • Y) 0 0 (exp (-s*t/2) • (1:Sq D))) s 0 := by
  apply (test_iff hu).mpr
  intro I _ _ T ht
  have a := ht.mul_mul_conjTranspose_same ((1:Sq I) ⊗ₖ K)
  have b := ht.mul_mul_conjTranspose_same ((1:Sq I) ⊗ₖ L)
  rw [contract_amp, input_form a b, shift_stat s δ Y a, shift_stat s t _ b, gram_stat hu hg ht]
  exact q I T ht

theorem contract_step {K L X Y : Sq D} (h : Kᴴ*K + Lᴴ*L = 1) (hx : X.PosDef)
    (hg : (Y*K)ᴴ*(Y*K) = Xᴴ*X) {s δ : ℝ} (hu : s < 1) (ne : s ≠ 0) (hd : 0 < δ) :
    ∃ b : ℝ, ∀ t : ℝ, (0 < s → t = b) → Full (contractChannel K L h) X
      (fromBlocks (exp (-s*δ/2) • Y) 0 0 (exp (-s*t/2) • (1:Sq D))) s 0 := by
  rcases lt_or_gt_of_ne ne with hs|hs
  · refine ⟨0, ?_⟩
    intro t _
    apply contract_test h hg hu
    intro I _ _ T ht
    refine ⟨fun p => (hs.not_ge p.le).elim, fun _ => ?_⟩
    have a : 1 ≤ exp ((-s*δ)*((1-s)⁻¹)) :=
      one_le_exp_iff.mpr (mul_nonneg (mul_nonneg (neg_pos.mpr hs).le hd.le)
        (inv_nonneg.mpr (sub_pos.mpr hu).le))
    have b := statistic_nonneg (ht.mul_mul_conjTranspose_same ((1:Sq I) ⊗ₖ L)) s (1:Sq D)
    exact (le_mul_of_one_le_left (statistic_nonneg ht s X) a).trans
      (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le b))
  · obtain ⟨c,hc,k⟩ := rest_stat hx L hs hu
    obtain ⟨b,hb⟩ := choose_rest hs hu hd hc
    refine ⟨b, ?_⟩
    intro t eq
    rw [eq hs]
    apply contract_test h hg hu
    intro I _ _ T ht
    refine ⟨fun _ => ?_, fun p => (hs.not_ge p.le).elim⟩
    have v := mul_le_mul_of_nonneg_right hb (statistic_nonneg ht s X)
    rw [add_mul, one_mul, mul_assoc _ c (statistic s X T)] at v
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (k I T ht) (exp_pos _).le)).trans v

end SingleSign

#print axioms SingleSign.contract_test
#print axioms SingleSign.contract_step

import CtTrimSupply

namespace CentralTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {I J B G T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B] [Fintype G]

theorem trim_distance_order {A : Sq I} (ha : IsSelfAdjoint A) {ξ : ℝ} (h : ‖A‖ ≤ ξ) :
    A ≤ ξ • (1:Sq I) := by
  have ht := IsSelfAdjoint.le_algebraMap_norm_self _ ha
  rw [Algebra.algebraMap_eq_smul_one] at ht
  exact ht.trans (smul_le_smul_of_nonneg_right h zero_le_one)

theorem trim_remainder {F : Sq I} (hf : 0 ≤ F) {ξ : ℝ} (hx' : ξ ≤ 1)
    (h : ‖1 - F‖ ≤ ξ) :
    0 ≤ 1 - (((1-ξ):ℝ):ℂ) • F ∧ 1 - (((1-ξ):ℝ):ℂ) • F ≤ ((2*ξ:ℝ):ℂ) • (1:Sq I) := by
  have hs := IsSelfAdjoint.of_nonneg hf
  have hu : F ≤ (1+ξ) • (1:Sq I) := by
    rw [add_smul,one_smul,add_comm,← sub_le_iff_le_add]
    exact trim_distance_order (hs.sub (IsSelfAdjoint.one _)) ((norm_sub_rev _ _).trans_le h)
  have hl : (1-ξ) • (1:Sq I) ≤ F := by
    rw [sub_smul,one_smul,sub_le_comm]
    exact trim_distance_order ((IsSelfAdjoint.one _).sub hs) h
  have hr : 0 ≤ 1-ξ := sub_nonneg.mpr hx'
  rw [Complex.coe_smul,Complex.coe_smul]
  constructor
  · rw [sub_nonneg]
    apply (smul_le_smul_of_nonneg_left hu hr).trans
    rw [smul_smul]
    exact smul_le_of_le_one_left zero_le_one (by nlinarith [sq_nonneg ξ])
  rw [sub_le_comm,show (1:Sq I) - (2*ξ) • (1:Sq I) = (1-2*ξ) • (1:Sq I)
    by rw [sub_smul,one_smul]]
  apply le_trans _ (smul_le_smul_of_nonneg_left hl hr)
  rw [smul_smul]
  exact smul_le_smul_of_nonneg_right (by nlinarith [sq_nonneg ξ]) zero_le_one

theorem trim_group_cost (P Q : G → CPMap I J) {δ ξ : ℝ}
    (hsize : Fintype.card G * (2*δ) ≤ ξ)
    (ht : ∀ g ρ, IsQuantumState ρ → SplitCost ((P g).apply ρ - (Q g).apply ρ) (2*δ))
    (ρ : Sq I) (hρ : IsQuantumState ρ) :
    SplitCost ((∑ g, (P g).apply ρ) - ∑ g, (Q g).apply ρ) ξ := by
  rw [← sum_sub_distrib]
  refine split_mono (split_sum _ (fun _ => 2*δ) (fun g => ht g ρ hρ)) ?_
  simpa using hsize

theorem trim_groups [Finite T] (X : T → Sq I) (hx : ∀ i, IsQuantumState (X i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ (G J : Type) [Fintype G] [Fintype J] [DecidableEq J] (s : G → Finset T)
      (P : G → CPMap (Fin n → I) J), (∀ g, (P g).krausSum ≤ 1) →
    ∀ η : ℝ, 0 ≤ η → (∀ g, ∀ i ∈ s g, ((P g).apply (tensorPowerMat (X i) n)).trace.re ≤ η) →
    ∀ δ ξ : ℝ, 0 < δ → C^n * √η ≤ δ → Fintype.card G * (2*δ) ≤ ξ →
    ∃ Q : G → CPMap (Fin n → I) J,
      (∀ g ρ, (Q g).apply ρ = (P g).apply ((1-SpanCut X n (s g)) * ρ * (1-SpanCut X n (s g))ᴴ)) ∧
      (∀ g, ∀ i ∈ s g, (Q g).apply (tensorPowerMat (X i) n) = 0) ∧
      ‖(∑ g, (P g).krausSum) - ∑ g, (Q g).krausSum‖ ≤ ξ ∧
      ∀ ρ, IsQuantumState ρ →
        SplitCost ((∑ g, (P g).apply ρ) - ∑ g, (Q g).apply ρ) ξ := by
  obtain ⟨C,hC,h⟩ := trim_branch X hx
  refine ⟨C,hC,?_⟩
  intro n hn G J _ _ _ s P hp η hη ht δ ξ hd hu hsize
  choose Q hq hz _ he hc using fun g => h n hn (s g) J (P g) (hp g) η hη (ht g) δ hd hu
  refine ⟨Q,hq,hz,?_,trim_group_cost P Q hsize hc⟩
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ (2*δ) (fun g _ => he g)).trans
  simpa using hsize

end CentralTargetRates

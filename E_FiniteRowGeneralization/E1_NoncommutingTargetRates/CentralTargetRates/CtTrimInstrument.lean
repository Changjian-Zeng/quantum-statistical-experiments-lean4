import CtTrimError

namespace CentralTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {I J B W U T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B] [Fintype W] [Fintype U] [DecidableEq U]

theorem trim_residual_fixed (P Q : W → CPMap I J)
    (hp : ∑ w, (P w).krausSum ≤ 1) {δ ξ : ℝ} (hξ : ξ ≤ 1)
    (hsize : Fintype.card W * (2*δ) ≤ ξ)
    (h : ∀ w, ‖(P w).krausSum - (Q w).krausSum‖ ≤ 2*δ) :
    ∃ R : Sq I, 0 ≤ R ∧ R ≤ ((2*ξ:ℝ):ℂ) • (1:Sq I) ∧
      ∀ M : Sq I, M + ∑ w, (P w).krausSum = 1 →
        ((1-ξ:ℝ):ℂ) • (M + ∑ w, (Q w).krausSum) + R = 1 := by
  let F := (1-∑ w, (P w).krausSum) + ∑ w, (Q w).krausSum
  have hf : 0 ≤ F :=
    add_nonneg (sub_nonneg.mpr hp) (sum_nonneg fun w _ => (branch_positive (Q w)).nonneg)
  have ht : ‖1-F‖ ≤ ξ := by
    rw [show 1-F = (∑ w, (P w).krausSum) - ∑ w, (Q w).krausSum by unfold F; abel,
      ← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply (sum_le_card_nsmul _ _ (2*δ) (fun g _ => h g)).trans
    simpa using hsize
  obtain ⟨hr,hu⟩ := trim_remainder hf hξ ht
  refine ⟨_,hr,hu,?_⟩
  intro M hM
  rw [eq_sub_of_add_eq hM,show _ = F from rfl,add_sub_cancel]

theorem trim_instrument_join (a : W → U) (M : U → CPMap I J) (P Q : W → CPMap I J)
    (V : U → CPMap B J) (R : Sq I)
    (he : (∑ u, (M u).krausSum) + ∑ w, (P w).krausSum = 1)
    (hv : ∑ u, (V u).krausSum = 1)
    {δ ξ : ℝ} (hd : 0 ≤ δ) (hsize : Fintype.card W * (2*δ) ≤ ξ)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ 1)
    (hr : 0 ≤ R) (hu : R ≤ ((2*ξ:ℝ):ℂ) • (1:Sq I))
    (hf : ((1-ξ:ℝ):ℂ) • ((∑ u, (M u).krausSum) + ∑ w, (Q w).krausSum) + R = 1)
    (h : ∀ w ρ, IsQuantumState ρ → SplitCost ((P w).apply ρ - (Q w).apply ρ) (2*δ)) :
    ∃ L : U → CPMap (B × I) J, (∑ u, (L u).krausSum) = 1 ∧
      ∀ Z ρ, IsQuantumState Z → IsQuantumState ρ →
      (∀ u, (L u).apply (Z ⊗ₖ ρ) =
        ((1-ξ:ℝ):ℂ) • ((M u).apply ρ + ByTag a (fun w => (Q w).apply ρ) u) +
        (R*ρ).trace • (V u).apply Z) ∧
      ∑ u, 2 * halfTrace ((M u).apply ρ + ByTag a (fun w => (P w).apply ρ) u -
        (L u).apply (Z ⊗ₖ ρ)) ≤ 4*ξ := by
  obtain ⟨D,hD,hd'⟩ := trim_pair_tags a M Q
  obtain ⟨L,hL,hl⟩ := trim_tag_supply D V hx' R hr (by rw [hD,hf]) hv
  refine ⟨L,hL,?_⟩
  intro Z ρ hz hρ
  obtain ⟨ht,ht'⟩ := trim_weight hr hu hρ
  refine ⟨fun u => by rw [hl _ _ _ hz.2,hd'],?_⟩
  simp only [hl _ _ _ hz.2,hd']
  exact trim_instrument_cost a M P Q V Z ρ hz hρ he hv (by positivity) hsize hx hx' ht ht'
    (fun w => h w ρ hρ)

theorem trim_instrument [Finite T] (X : T → Sq I) (hx : ∀ i, IsQuantumState (X i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ (W U J : Type) [Fintype W] [Fintype U] [DecidableEq U] [Fintype J] [DecidableEq J]
      (a : W → U) (bad : U → Finset T) (P : W → CPMap (Fin n → I) J),
    (∑ w, (P w).krausSum) ≤ 1 →
    ∀ η : ℝ, 0 ≤ η → (∀ w, ∀ i ∈ bad (a w), ((P w).apply (tensorPowerMat (X i) n)).trace.re ≤ η) →
    ∀ δ ξ : ℝ, 0 < δ → C^n * √η ≤ δ → Fintype.card W * (2*δ) ≤ ξ → ξ ≤ 1 →
    ∃ (Q : W → CPMap (Fin n → I) J) (R : Sq (Fin n → I)),
      (∀ w ρ, (Q w).apply ρ = (P w).apply
        ((1-SpanCut X n (bad (a w))) * ρ * (1-SpanCut X n (bad (a w)))ᴴ)) ∧
      (∀ w, ∀ i ∈ bad (a w), (Q w).apply (tensorPowerMat (X i) n) = 0) ∧
      0 ≤ R ∧ R ≤ ((2*ξ:ℝ):ℂ) • (1:Sq (Fin n → I)) ∧
      ∀ (B : Type) [Fintype B] [DecidableEq B] (V : U → CPMap B J),
      ∑ u, (V u).krausSum = 1 → ∀ M : U → CPMap (Fin n → I) J,
      (∑ u, (M u).krausSum) + (∑ w, (P w).krausSum) = 1 →
      ∃ L : U → CPMap (B × (Fin n → I)) J, (∑ u, (L u).krausSum) = 1 ∧
        ∀ Z ρ, IsQuantumState Z → IsQuantumState ρ →
        (∀ u, (L u).apply (Z ⊗ₖ ρ) =
          ((1-ξ:ℝ):ℂ) • ((M u).apply ρ + ByTag a (fun w => (Q w).apply ρ) u) +
          (R*ρ).trace • (V u).apply Z) ∧
        ∑ u, 2 * halfTrace ((M u).apply ρ + ByTag a (fun w => (P w).apply ρ) u -
          (L u).apply (Z ⊗ₖ ρ)) ≤ 4*ξ := by
  obtain ⟨C,hC,h⟩ := trim_branch X hx
  refine ⟨C,hC,?_⟩
  intro n hn W U J _ _ _ _ _ a bad P hp η hη ht δ ξ hd hu hsize hξ
  have hp' (w : W) : (P w).krausSum ≤ 1 :=
    (single_le_sum (fun w _ => (branch_positive (P w)).nonneg) (mem_univ w)).trans hp
  choose Q hq hz _ he hc using fun w => h n hn (bad (a w)) J (P w) (hp' w) η hη (ht w) δ hd hu
  obtain ⟨R,hr,hR,hf⟩ := trim_residual_fixed P Q hp hξ hsize he
  refine ⟨Q,R,hq,hz,hr,hR,?_⟩
  intro B _ _ V hv M hm
  exact trim_instrument_join a M P Q V R hm hv hd.le hsize
    (le_trans (by positivity) hsize) hξ hr hR (hf _ hm) hc

end CentralTargetRates

import CtTrimControl

namespace CentralTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ENNReal

variable {I J B T W U : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B] [Fintype W] [Fintype U] [DecidableEq U]

theorem trim_ready_for (X : T → Sq I) (hx : ∀ i, IsQuantumState (X i))
    (a : W → U) (bad : U → Finset T) (P Q : W → CPMap I J)
    (hp : ∑ w, (P w).krausSum ≤ 1)
    (hq : ∀ w, ∀ i ∈ bad (a w), (Q w).apply (X i) = 0)
    {δ ξ : ℝ} (hd : 0 ≤ δ) (hsize : Fintype.card W * (2*δ) ≤ ξ) (hξ : ξ ≤ 1)
    (he : ∀ w, ‖(P w).krausSum - (Q w).krausSum‖ ≤ 2*δ)
    (hc : ∀ w ρ, IsQuantumState ρ → SplitCost ((P w).apply ρ - (Q w).apply ρ) (2*δ))
    (E σ : U → Sq J) (hs : ∀ u, (E u)ᴴ = E u ∧ E u * E u = E u)
    (hσ : ∀ u, IsQuantumState (σ u)) (heσ : ∀ u, E u * σ u = σ u)
    (hP : ∀ i u, E u * ByTag a (fun w => (P w).apply (X i)) u =
      ByTag a (fun w => (P w).apply (X i)) u)
    (Z : T → Sq B) (hz : ∀ i, IsQuantumState (Z i))
    (V : U → CPMap B J) (hv : ∑ u, (V u).krausSum = 1)
    (hV : ∀ u, ∀ i ∈ bad u, (V u).apply (Z i) = 0) :
    ∃ R : T → U → Sq J, (∀ i u, (R i u).PosSemidef) ∧
      (∀ i u, E u * R i u = R i u) ∧ (∀ u, ∀ i ∈ bad u, R i u = 0) ∧
      (∀ i u, TrimClose (R i u) (ByTag a (fun w => (P w).apply (X i)) u) (4*ξ)) ∧
      ∀ M : U → CPMap I J,
      (∑ u, (M u).krausSum) + (∑ w, (P w).krausSum) = 1 →
      (∀ i u, E u * (M u).apply (X i) = (M u).apply (X i)) →
      ∃ L : U → CPMap (B × I) J, (∑ u, (L u).krausSum) = 1 ∧
        (∀ i u, (L u).apply (Z i ⊗ₖ X i) = ((1-ξ:ℝ):ℂ) • (M u).apply (X i) + R i u) ∧
        (∀ u ρ, E u * (L u).apply ρ = (L u).apply ρ) ∧
        ∀ i u, TrimClose ((L u).apply (Z i ⊗ₖ X i))
          ((M u).apply (X i) + ByTag a (fun w => (P w).apply (X i)) u) (4*ξ) := by
  choose H hH hh using fun u => trim_projection_channel (E u) (hs u).1 (hs u).2
    (σ u) (hσ u) (heσ u)
  obtain ⟨F,hf,hu,ht⟩ := trim_residual_fixed P Q hp hξ hsize he
  have h₀ : 0 ≤ ξ := le_trans (by positivity) hsize
  have hbound (i : T) (u : U) := trim_tag_bound a P Q (X i) (hx i) V hv (Z i) (hz i)
    (by positivity) hsize hξ F hf hu (fun w => hc w _ (hx i)) u (H u)
  let R := fun i u => (H u).apply (((1-ξ:ℝ):ℂ) • ByTag a (fun w => (Q w).apply (X i)) u +
    (F * X i).trace • (V u).apply (Z i))
  refine ⟨R,?_,fun _ u => hH u _,?_,?_,?_⟩
  · intro i u
    apply (H u).apply_posSemidef
    exact ((trim_tag_positive a Q _ (hx i) u).smul
      (Complex.real_le_real.mpr (sub_nonneg.mpr hξ))).add
      (((V u).apply_posSemidef (hz i).1).smul (trim_weight hf hu (hx i)).1)
  · intro u i hi
    have hz' := trim_tag_zero a (fun w => (Q w).apply (X i)) u
      (fun w hw => hq w i (hw.symm ▸ hi))
    unfold R
    rw [hz',hV u i hi,smul_zero,smul_zero,add_zero,CPTPMap.apply_zero]
  · intro i u
    have h := hbound i u 0 PosSemidef.zero (by rw [zero_add]; exact trim_tag_trace a P hp _ (hx i) u)
      (by rw [zero_add]; exact hh u _ (trim_tag_positive a P _ (hx i) u) (hP i u))
    simpa only [zero_add] using h
  intro M hm hM
  obtain ⟨D,hD,ha⟩ := trim_instrument_join a M P Q V F hm hv hd hsize h₀ hξ hf hu (ht _ hm) hc
  choose L hL hl using fun u => chain_tp (D u) (H u)
  refine ⟨L,by simp only [hL,hD],?_,?_,?_⟩
  · intro i u
    rw [hl,(ha _ _ (hz i) (hx i)).1,smul_add,add_assoc,CPTPMap.apply_add,
      CPTPMap.apply_smul,hh u _ ((M u).apply_posSemidef (hx i).1) (hM i u)]
  · intro u ρ
    rw [hl,hH]
  intro i u
  rw [hl,(ha _ _ (hz i) (hx i)).1]
  apply hbound i u _ ((M u).apply_posSemidef (hx i).1) (trim_tag_main_trace a M P hm _ (hx i) u)
  apply hh
  · exact ((M u).apply_posSemidef (hx i).1).add (trim_tag_positive a P _ (hx i) u)
  rw [Matrix.mul_add,hM,hP]

theorem trim_ready [Finite T] (X : T → Sq I) (hx : ∀ i, IsQuantumState (X i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ (W U J : Type) [Fintype W] [Fintype U] [DecidableEq U] [Fintype J] [DecidableEq J]
      (a : W → U) (bad : U → Finset T) (P : W → CPMap (Fin n → I) J),
    (∑ w, (P w).krausSum) ≤ 1 →
    ∀ η : ℝ, 0 ≤ η → (∀ w, ∀ i ∈ bad (a w), ((P w).apply (tensorPowerMat (X i) n)).trace.re ≤ η) →
    ∀ δ ξ : ℝ, 0 < δ → C^n * √η ≤ δ → Fintype.card W * (2*δ) ≤ ξ → ξ ≤ 1 →
    ∀ (E σ : U → Sq J), (∀ u, (E u)ᴴ = E u ∧ E u * E u = E u) →
    (∀ u, IsQuantumState (σ u)) → (∀ u, E u * σ u = σ u) →
    (∀ i u, E u * ByTag a (fun w => (P w).apply (tensorPowerMat (X i) n)) u =
      ByTag a (fun w => (P w).apply (tensorPowerMat (X i) n)) u) →
    ∀ (B : Type) [Fintype B] [DecidableEq B] (Z : T → Sq B), (∀ i, IsQuantumState (Z i)) →
    ∀ V : U → CPMap B J, ∑ u, (V u).krausSum = 1 →
    (∀ u, ∀ i ∈ bad u, (V u).apply (Z i) = 0) →
    ∃ R : T → U → Sq J, (∀ i u, (R i u).PosSemidef) ∧
      (∀ i u, E u * R i u = R i u) ∧ (∀ u, ∀ i ∈ bad u, R i u = 0) ∧
      (∀ i u, TrimClose (R i u) (ByTag a (fun w => (P w).apply (tensorPowerMat (X i) n)) u) (4*ξ)) ∧
      ∀ M : U → CPMap (Fin n → I) J,
      (∑ u, (M u).krausSum) + (∑ w, (P w).krausSum) = 1 →
      (∀ i u, E u * (M u).apply (tensorPowerMat (X i) n) = (M u).apply (tensorPowerMat (X i) n)) →
      ∃ L : U → CPMap (B × (Fin n → I)) J, (∑ u, (L u).krausSum) = 1 ∧
        (∀ i u, (L u).apply (Z i ⊗ₖ tensorPowerMat (X i) n) = ((1-ξ:ℝ):ℂ) • (M u).apply (tensorPowerMat (X i) n) + R i u) ∧
        (∀ u ρ, E u * (L u).apply ρ = (L u).apply ρ) ∧
        ∀ i u, TrimClose ((L u).apply (Z i ⊗ₖ tensorPowerMat (X i) n))
          ((M u).apply (tensorPowerMat (X i) n) + ByTag a (fun w => (P w).apply (tensorPowerMat (X i) n)) u) (4*ξ) := by
  obtain ⟨C,hC,h⟩ := trim_branch X hx
  refine ⟨C,hC,?_⟩
  intro n hn W U J _ _ _ _ _ a bad P hp η hη ht δ ξ hd hu hsize hξ
  have hp' (w : W) : (P w).krausSum ≤ 1 :=
    (single_le_sum (fun w _ => (branch_positive (P w)).nonneg) (mem_univ w)).trans hp
  choose Q _ hz _ he hc using fun w => h n hn (bad (a w)) J (P w) (hp' w) η hη (ht w) δ hd hu
  intro E σ hs hσ heσ hP B _ _ Z hZ V hv hV
  exact trim_ready_for (fun i => tensorPowerMat (X i) n)
    (fun i => tensorPowerMat_isQuantumState (hx i) n) a bad P Q hp hz hd.le hsize hξ he hc
    E σ hs hσ heσ hP Z hZ V hv hV

end CentralTargetRates

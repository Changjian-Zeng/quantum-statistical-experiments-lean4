import CtResetTensor

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory DirectionalCalibration Finset
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J T : Type} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

theorem residual_channel {K : Type} [Fintype K] [DecidableEq K]
    {γ b : ℝ} {τ : Sq J} {σ : Sq K} (D G : CPTPMap K K)
    (hD : ∀ B, D.apply B = (1-b) • G.apply B + b • (B.trace • σ))
    (hτ : IsQuantumState τ) (hγ : 0 < γ) (hγ' : γ < 1) (hb : b ≤ 1) :
    ∃ H : CPTPMap (J × K) (J × K), ∀ A B, LocalDepol γ τ A ⊗ₖ D.apply B =
      (1-γ*b) • H.apply (A ⊗ₖ B) + (γ*b) • ((A ⊗ₖ B).trace • (τ ⊗ₖ σ)) := by
  obtain ⟨R,hR⟩ := constant_state_channel J τ hτ
  have hp : 0 < 1-γ*b := by nlinarith
  have hw : (1-γ)/(1-γ*b) + γ*(1-b)/(1-γ*b) = 1 := by
    rw [← add_div,div_eq_iff hp.ne']
    ring
  obtain ⟨H,hH⟩ := RowEmission.combine (kronChannel (CPTPMap.id J) D) (kronChannel R G)
    (div_nonneg (sub_nonneg.mpr hγ'.le) hp.le)
    (div_nonneg (mul_nonneg hγ.le (sub_nonneg.mpr hb)) hp.le) hw
  refine ⟨H,fun A B => ?_⟩
  rw [hH,kron_apply,kron_apply,hR,CPTPMap.id_apply,smul_add,smul_smul,smul_smul,
    mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']
  exact slot_depol_comp A B D G (hD B)

theorem depol_tensor {k : ℕ} (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1)
    (τ : Fin k → Sq J) (hτ : ∀ j, IsQuantumState (τ j)) :
    ∃ D G : CPTPMap (Fin k → J) (Fin k → J),
      (∀ B, D.apply B = (1-γ^k) • G.apply B + γ^k • (B.trace • SlotTensor τ)) ∧
      ∀ A : Fin k → Sq J, D.apply (SlotTensor A) =
        SlotTensor (fun j => LocalDepol γ (τ j) (A j)) := by
  induction k with
  | zero =>
    obtain ⟨D,hD⟩ := constant_state_channel (Fin 0 → J) _ (slot_tensor_state τ hτ)
    refine ⟨D,D,fun B => by simp [hD],fun A => ?_⟩
    rw [hD,slot_tensor_trace]
    simp
  | succ k ih =>
    let σ := fun i : Fin k => τ i.succ
    obtain ⟨D,G,hD,h⟩ := ih σ (fun i => hτ _)
    obtain ⟨H,hH⟩ := residual_channel D G hD (hτ 0) hγ hγ' (pow_le_one₀ hγ.le hγ'.le)
    let e := stepWord J k
    obtain ⟨R,hR⟩ := constant_state_channel (Fin (k+1) → J) _ (slot_tensor_state τ hτ)
    have hb : γ ^ (k+1) ≤ 1 := pow_le_one₀ hγ.le hγ'.le
    obtain ⟨L,hL⟩ := RowEmission.combine (relabel e e H) R
      (sub_nonneg.mpr hb) (pow_nonneg hγ.le _) (sub_add_cancel _ _)
    refine ⟨L,relabel e e H,fun B => by rw [hL,hR],fun A => ?_⟩
    let B := fun i : Fin k => A i.succ
    have ht : (SlotTensor A).trace = (A 0 ⊗ₖ SlotTensor B).trace := by
      rw [slot_tensor_trace,Fin.prod_univ_succ,trace_kronecker,slot_tensor_trace]
    rw [hL,hR,ht,pow_succ',slot_tensor_succ A,slot_tensor_succ τ,slot_tensor_succ]
    have hh := hH (A 0) (SlotTensor B)
    rw [h] at hh
    rw [relabel_apply]
    exact (congrArg (fun M => Matrix.submatrix M e e) hh).symm

end CentralTargetRates

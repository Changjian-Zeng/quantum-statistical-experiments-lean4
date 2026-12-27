import CtResetProduct

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory DirectionalCalibration Finset
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J T : Type} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

variable {k : ℕ} {E : Fin k → Sq J} {d : Fin k → ℝ} {γ C : ℝ}
    {p : T → (Unit ⊕ T) → ℝ}

omit [DecidableEq J] in
theorem local_fix {R : Sq J} {s : ℝ} (γ : ℝ) (ht : R.trace = (s : ℂ)) (hs : 0 < s) :
    LocalDepol γ (s⁻¹ • R) R = R := by
  dsimp only
  rw [ht,Complex.coe_smul,smul_inv_smul₀ hs.ne',← add_smul,sub_add_cancel,one_smul]

omit [DecidableEq J] in
theorem normalized_projection {R : Sq J} {s : ℝ} (hs : 0 < s) (ht : R.trace = (s : ℂ))
    (hh : Rᴴ = R) (hi : R * R = R) : IsQuantumState (s⁻¹ • R) := by
  have h : R.PosSemidef := by simpa [hh,hi] using posSemidef_conjTranspose_mul_self R
  refine ⟨h.smul (by positivity),?_⟩
  rw [trace_smul,ht,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast hs.ne')]

theorem depol_word (hγ : 0 < γ) (hγ' : γ < 1) (hd : ∀ j, 0 < d j)
    (ht : ∀ j, (E j).trace = (d j : ℂ)) (hs : ∀ j, (E j)ᴴ = E j)
    (he : ∀ j, E j * E j = E j) :
    let P := SlotTensor E
    let w := ∏ j, d j
    Pᴴ = P ∧ P * P = P ∧ IsQuantumState (w⁻¹ • P) ∧
      ∃ D G : CPTPMap (Fin k → J) (Fin k → J),
      (∀ B, D.apply B = (1-γ^k) • G.apply B + γ^k • (B.trace • (w⁻¹ • P))) ∧
      D.apply P = P ∧ ∀ A : Fin k → Sq J, D.apply (SlotTensor A) =
        SlotTensor (fun j => LocalDepol γ ((d j)⁻¹ • E j) (A j)) := by
  intro P w
  have hτ := fun j => normalized_projection (hd j) (ht j) (hs j) (he j)
  obtain ⟨D,G,hD,h⟩ := depol_tensor γ hγ hγ' _ hτ
  refine ⟨?_,?_,?_,D,G,?_,?_,h⟩
  · unfold P
    rw [slot_tensor_star]
    simp only [hs]
  · unfold P
    rw [slot_tensor_mul]
    simp only [he]
  · rw [← slot_tensor_scale]
    exact slot_tensor_state _ hτ
  · intro B
    rw [hD,slot_tensor_scale]
  · unfold P
    rw [h]
    simp only [local_fix γ (ht _) (hd _)]

theorem reset_supported (D G : CPTPMap J J) {A ρ : T → Sq J} {P : Sq J} {s α : ℝ}
    (hA : ∀ i, IsQuantumState (A i)) (hρ : ∀ i, IsQuantumState (ρ i))
    (hp : ∀ i, ∑ t, p i t = 1) (hu : IsUnit (Win p).det)
    (hC : 0 < C) (hP : ∀ t, ∑ i, ‖(Win p)⁻¹ t i‖ ≤ C)
    (hd : 0 < s) (ha : 0 < α) (ha' : α ≤ 1) (hs : Pᴴ = P) (he : P * P = P)
    (hτ : IsQuantumState (s⁻¹ • P))
    (hD : ∀ B : Sq J, D.apply B =
      (1-α) • G.apply B + α • (B.trace • (s⁻¹ • P))) (hf : D.apply P = P)
    (h₁ : ∀ i, P * A i = A i) (h₂ : ∀ i, P * ρ i = ρ i)
    (h : ∀ i, ‖ρ i - A i‖ ≤ α/(s*C)) :
    Exact (fun i => diagLaw (p i) ⊗ₖ A i) (fun i => D.apply (ρ i)) := by
  apply reset_absorption D G hA hρ hp hu hC hP hd ha ha' hs he hτ hD
  · intro i
    rw [Matrix.mul_sub,channel_supported D hs he hf (hρ i).1 (h₂ i),
      channel_supported D hs he hf (hA i).1 (h₁ i)]
  · intro i
    rw [← D.apply_sub]
    refine (channel_supported_norm D hs he hf ((hρ i).1.isHermitian.sub
      (hA i).1.isHermitian) ?_).trans (h i)
    rw [Matrix.mul_sub,h₁,h₂]

end CentralTargetRates

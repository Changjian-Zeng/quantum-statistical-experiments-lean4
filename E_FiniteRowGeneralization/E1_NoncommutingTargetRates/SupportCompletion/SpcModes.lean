import CentralTargetRates

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

def rareSpace (P : Sq D) (m l : ℕ) : Submodule ℂ ((Fin m → D) → ℂ) :=
  ⨆ s : Finset (Fin m), ⨆ (_ : s.card ≤ l),
    LinearMap.range (SlotTensor (fun j => if j ∈ s then 1 else P)).mulVecLin

scoped notation "RareProj" => (fun {D : Type} [Fintype D] [DecidableEq D] (P : Sq D) (m l : ℕ) => Ortho (rareSpace P m l))

omit [DecidableEq D] in
theorem fix_mul {A : Type} [Fintype A] (P : Sq D) (e : P * P = P)
    (B : Matrix D A ℂ) (h : LinearMap.range B.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    P * B = B := by
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨y,hy⟩ := h (show B *ᵥ x ∈ LinearMap.range B.mulVecLin from ⟨x,rfl⟩)
  change P *ᵥ y = _ at hy
  rw [← Matrix.mulVec_mulVec,← hy,Matrix.mulVec_mulVec,e]

theorem rare_fix (P : Sq D) (A : Fin m → Sq D) (l : ℕ) (S : Finset (Fin m))
    (hs : S.card ≤ l) (ha : ∀ j ∉ S, P * A j = A j) :
    RareProj P m l * SlotTensor A = SlotTensor A := by
  let B := SlotTensor (fun j => if j ∈ S then 1 else P)
  have he : B * SlotTensor A = SlotTensor A := by
    unfold B
    rw [slot_tensor_mul]
    have e : (fun j => (if j ∈ S then 1 else P) * A j) = A := by
      funext j
      split
      · exact Matrix.one_mul _
      · exact ha j ‹_›
    rw [e]
  apply fix_mul _ (ortho_spec _).2.1
  rw [(ortho_spec _).2.2]
  refine le_trans (b := LinearMap.range B.mulVecLin) ?_
    (le_iSup_of_le S (le_iSup_of_le hs le_rfl))
  rw [← he,Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

end SupportCompletion

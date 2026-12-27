import CentralTargetRates

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker


variable {T D : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
variable {L : ℕ}

def exclusionDomain (P : Sq D) (L l : ℕ) : Submodule ℂ ((Fin L → D) → ℂ) :=
  ⨆ s : Finset (Fin L), ⨆ (_ : s.card ≤ l),
    LinearMap.range (SlotTensor (fun j => if j ∈ s then 1 else P)).mulVecLin

omit [Fintype T] in
theorem excess_kills (A : Unit ⊕ T → Sq D) (P : Sq D) (i : T)
    (h : A (.inr i) * P = 0) (w : Fin L → Unit ⊕ T)
    (l : ℕ) (hw : l < (univ.filter (fun j => w j = Sum.inr i)).card) :
    exclusionDomain P L l ≤ LinearMap.ker (SlotTensor (fun j => A (w j))).mulVecLin := by
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  obtain ⟨j,hj,hjs⟩ := Finset.not_subset.mp (show ¬ (univ.filter (fun j => w j = Sum.inr i)) ⊆ s
      from fun t => hw.not_ge ((Finset.card_le_card t).trans hs))
  have hwj := (Finset.mem_filter.mp hj).2
  have hz : SlotTensor (fun j => A (w j)) *
      SlotTensor (fun j => if j ∈ s then 1 else P) = 0 := by
    rw [slot_tensor_mul]
    ext x y
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hwj,hjs,h]
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec,hz,Matrix.zero_mulVec]

end NonorthogonalBalancing

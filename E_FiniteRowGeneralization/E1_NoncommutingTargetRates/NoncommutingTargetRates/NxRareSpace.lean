import NcLayer
import SupportCompletion

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert SupportCompletion CentralTargetRates
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m l : ℕ} {U Q D : Type} [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype D] [DecidableEq D] {γ b : ℝ}

local notation "W" => Fin m → U ⊕ Q
local notation "R" => Register m l Q
local notation "V" => Space m (U ⊕ Q) Unit
local notation "H" => Space m U R
local notation "S" => Sparse m l U Q
local notation "B" => BMat (Subtype.val : S → W)

omit [Fintype U] [Fintype Q] in
theorem rare_col_on (w : W) (s : Finset (Fin m)) (h : sparseMask w ⊆ s) :
    (SlotTensor (fun j => if j ∈ s then 1 else FloorP U Q)).col w = Pi.single w (1:ℂ) := by
  funext v
  have he (j : Fin m) :
      (if j ∈ s then 1 else FloorP U Q) (v j) (w j) =
      if v j = w j then (1:ℂ) else 0 := by
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj,Matrix.one_apply]
    rw [ite_eq_right hj]
    have hh : (w j).isRight ≠ true := fun hx => hj (h ((sparseMask_mem w j).mpr hx))
    cases hw : w j <;> cases hv : v j <;> simp [Matrix.one_apply,hw] at hh ⊢
  simp only [Matrix.col_apply,Matrix.of_apply,he,Pi.single_apply]
  by_cases h : v = w
  · subst w; simp
  rw [ite_eq_right h]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

omit [Fintype U] [Fintype Q] in
theorem rare_col_off (w : W) (s : Finset (Fin m)) (h : ¬ sparseMask w ⊆ s) :
    (SlotTensor (fun j => if j ∈ s then 1 else FloorP U Q)).col w = 0 := by
  funext v
  obtain ⟨j,hj,hj'⟩ := not_subset.mp h
  simp only [Matrix.col_apply,Matrix.of_apply,Pi.zero_apply]
  apply prod_eq_zero (mem_univ j)
  have hh := (sparseMask_mem w j).mp hj
  rw [ite_eq_right hj']
  cases hw : w j <;> cases hv : v j <;> simp [hw] at hh ⊢

omit [Fintype U] [Fintype Q] in
theorem rare_basis_col (x : S) : (B).col x = Pi.single x.val (1:ℂ) := by
  funext y
  simp [Pi.single_apply]

theorem rare_space_eq (m l : ℕ) (U Q : Type) [Fintype U] [Fintype Q]
    [DecidableEq U] [DecidableEq Q] :
    rareSpace (FloorP U Q) m l = LinearMap.range
      (BMat (Subtype.val : Sparse m l U Q → (Fin m → U ⊕ Q))).mulVecLin := by
  unfold rareSpace
  simp only [Matrix.range_mulVecLin]
  apply le_antisymm
  · refine iSup_le fun s => iSup_le fun hs => Submodule.span_le.mpr ?_
    rintro _ ⟨w,rfl⟩
    by_cases hh : sparseMask w ⊆ s
    · rw [rare_col_on w s hh]
      exact Submodule.subset_span
        ⟨⟨w,(card_le_card hh).trans hs⟩,rare_basis_col _⟩
    · rw [rare_col_off w s hh]
      exact Submodule.zero_mem _
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w,rfl⟩
  apply Submodule.mem_iSup_of_mem (sparseMask w.val)
  apply Submodule.mem_iSup_of_mem w.property
  exact Submodule.subset_span ⟨w.val,(rare_col_on _ _ Subset.rfl).trans (rare_basis_col w).symm⟩

theorem rare_space_span (m l : ℕ) (U Q : Type) [Fintype U] [Fintype Q]
    [DecidableEq U] [DecidableEq Q] :
    rareSpace (FloorP U Q) m l = Submodule.span ℂ
      (Set.range (fun w : Sparse m l U Q => Pi.single w.val (1:ℂ))) := by
  rw [rare_space_eq,Matrix.range_mulVecLin]
  exact congrArg (fun f => Submodule.span ℂ (Set.range f)) (funext rare_basis_col)

end NoncommutingTargetRates

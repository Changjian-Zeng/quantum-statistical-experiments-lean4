import NxWordRare

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open scoped MatrixOrder ComplexOrder Kronecker
variable {m l : ℕ} {D U Q J I : Type} [Fintype D] [Fintype U] [Fintype Q] [Fintype I]
    [DecidableEq D] [DecidableEq U] [DecidableEq Q] [DecidableEq I]


local notation "W" => Fin m → U ⊕ Q
local notation "V" => Space m (U ⊕ Q) Unit
local notation "E" => Space m D Unit
local notation "B" => BMat (manyIn Q : Space m U Unit → V)

omit [Fintype Q] in
theorem frame_image (m : ℕ) (U Q : Type) [Fintype U] [DecidableEq U] [DecidableEq Q] :
    let A := BMat (manyIn Q : Space m U Unit → Space m (U ⊕ Q) Unit)
    A * Aᴴ = ManySpace m Unit (FloorP U Q) := by
  have hh := many_inset_tensor Q (fun _ : Fin m => (1:Sq U)) (1:Sq Unit)
  rw [floor_tensor_const,tensorPowerMat_one,one_kronecker_one,floor_tensor_const] at hh
  dsimp only at hh
  rw [Matrix.mul_one] at hh
  exact hh

theorem frame_sparse {X : Sq W} (hx : ∀ a b, l < (sparseMask a).card ∨
    l < (sparseMask b).card → X a b = 0) :
    LinearMap.range X.mulVecLin ≤ rareSpace (FloorP U Q) m l := by
  rw [rare_space_eq,Matrix.range_mulVecLin]
  apply Submodule.span_le.mpr
  rintro _ ⟨b,rfl⟩
  refine ⟨fun s => X s.val b,?_⟩
  funext w
  rw [mulVecLin_apply,mulVec,dotProduct]
  by_cases hw : (sparseMask w).card ≤ l
  · rw [sum_eq_single (⟨w,hw⟩ : Sparse m l U Q)]
    · simp
    · intro s _ hs
      have hn : w ≠ s.val := fun e => hs (Subtype.ext e.symm)
      simp [hn]
    · simp
  · have hh (s : Sparse m l U Q) : w ≠ s.val :=
      fun e => hw (e.symm ▸ s.property)
    simp [hh,hx w b (.inl (not_le.mp hw))]

end NoncommutingTargetRates

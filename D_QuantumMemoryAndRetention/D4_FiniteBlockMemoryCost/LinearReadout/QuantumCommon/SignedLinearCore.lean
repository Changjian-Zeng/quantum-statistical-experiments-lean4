import QuantumCommon.SignedUniversalRate

/-! Failure of generation for a single crossing admits a witness in as many
output dimensions as there are source labels. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Classical MatrixOrder ComplexOrder
variable {τ ι : Type} [Fintype τ] [DecidableEq τ] [Fintype ι]
    {X : τ → Matrix ι ι ℂ} {k : ℕ} {S T U V : Set τ}

noncomputable def sideVec (S : Set τ) : τ → ℂ := fun i => if i ∈ S then 1 else 0

noncomputable def sideGram (S T : Set τ) : Matrix τ τ ℂ :=
  1 + vecProj (sideVec S) + vecProj (sideVec T)

theorem side_factor (S T : Set τ) :
    ∃ D : Matrix τ τ ℂ, Dᴴ * D = sideGram S T ∧ Function.Injective D.mulVecLin := by
  have hg : (sideGram S T).PosDef := by
    unfold sideGram
    exact (Matrix.PosDef.one.add_posSemidef (vecProj_posSemidef _)).add_posSemidef
      (vecProj_posSemidef _)
  obtain ⟨D,hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hg.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose] at hD
  refine ⟨D,hD.symm,?_⟩
  intro u v he
  apply Matrix.mulVec_injective_iff_isUnit.mpr hg.isUnit
  change D *ᵥ u = D *ᵥ v at he
  rw [hD,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he]

omit [Fintype τ] in
theorem sideGram_off {i j : τ} (hi : i ∉ S) (hj : j ∉ T) (hd : i ≠ j) :
    sideGram S T i j = 0 := by
  simp [sideGram,vecProj,sideVec,vecMulVec_apply,hd,hi,hj]

omit [Fintype τ] in
theorem sideGram_on {i j : τ} (h : (i ∈ S ∧ j ∈ S) ∨ (i ∈ T ∧ j ∈ T)) :
    sideGram S T i j ≠ 0 := by
  simp only [sideGram,Matrix.add_apply,vecProj,vecMulVec_apply,Pi.star_apply,sideVec,Matrix.one_apply]
  rcases h with ⟨hi,hj⟩|⟨hi,hj⟩ <;> simp only [hi,hj,ite_true] <;> split_ifs <;> norm_num

def SideSpace (X : τ → Matrix ι ι ℂ) (D : Matrix τ τ ℂ) (S T : Set τ) (i : τ) :
    Submodule ℂ (τ → ℂ) where
  carrier := {v | ∃ x, D.mulVecLin x = v ∧ ∀ j, x j ≠ 0 → j ∈ S ∪ T ∧
    ¬ LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin}
  zero_mem' := ⟨0,map_zero _,by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    refine ⟨x+y,map_add _ _ _,fun j h => ?_⟩
    by_cases he : x j = 0
    · exact hy j (by simpa [he] using h)
    · exact hx j he
  smul_mem' := by
    rintro c _ ⟨x,rfl,hx⟩
    exact ⟨c • x,map_smul _ _ _,fun j h => hx j (fun he => h (by simp [he]))⟩

variable {D : Matrix τ τ ℂ}
omit [DecidableEq τ] in
theorem side_mono {i j : τ} (h : LinearMap.range (X i).mulVecLin ≤
    LinearMap.range (X j).mulVecLin) : SideSpace X D S T i ≤ SideSpace X D S T j := by
  rintro v ⟨x,rfl,hx⟩
  exact ⟨x,rfl,fun a ha => ⟨(hx a ha).1,fun hh => (hx a ha).2 (h.trans hh)⟩⟩

theorem side_inner (hD : Dᴴ * D = sideGram S T) (x y : τ → ℂ) :
    star (D.mulVecLin x) ⬝ᵥ D.mulVecLin y = star x ⬝ᵥ (sideGram S T *ᵥ y) := by
  rw [mulVecLin_apply,mulVecLin_apply,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,hD]

theorem side_basis {i a : τ} (ha : a ∈ S ∪ T)
    (hi : ¬ LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X a).mulVecLin) :
    D.mulVecLin (Pi.single a 1) ∈ SideSpace X D S T i := by
  refine ⟨_,rfl,fun j h => ?_⟩
  have hj : j = a := by
    by_contra hn
    exact h (Pi.single_eq_of_ne hn _)
  exact hj.symm ▸ ⟨ha,hi⟩

end QuantumCommon

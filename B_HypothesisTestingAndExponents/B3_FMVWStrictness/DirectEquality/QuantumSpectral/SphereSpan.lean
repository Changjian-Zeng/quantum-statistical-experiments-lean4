import QuantumSpectral.StrongDimension
import QuantumSpectral.SymmetricEnergy
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! The trace pairing embeds invariant matrices into the dual of the word span. -/
namespace QuantumSpectral
open Matrix Set ZeroInterDuality

theorem sphere_span {m n : ℕ} {W : Space (m^n)} (hW : W ∈ symSubalg m n) :
    W ∈ wordSpan (univ : Set (Space m)) n := by
  have hs := isUnitalStarSubalg_symSubalg m n
  let A : Submodule ℂ (Space (m^n)) :=
    { carrier := symSubalg m n
      zero_mem' := hs.zero_mem
      add_mem' := hs.add_mem
      smul_mem' := hs.smul_mem }
  let V := wordSpan (univ : Set (Space m)) n
  have sub : V ≤ A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨Y,rfl⟩
    exact matTensorPow_mem_symSubalg Y.val n
  let L : A →ₗ[ℂ] (V →ₗ[ℂ] ℂ) :=
    { toFun := fun X =>
        { toFun := fun Y => (X.val * Y.val).trace
          map_add' := by intros; simp only [Submodule.coe_add, Matrix.mul_add, trace_add]
          map_smul' := by intros; simp only [Submodule.coe_smul_of_tower, Matrix.mul_smul,
            trace_smul, RingHom.id_apply] }
      map_add' := by
        intro X Y
        apply LinearMap.ext
        intro Z
        exact congrArg trace (Matrix.add_mul X.val Y.val Z.val) |>.trans (trace_add _ _)
      map_smul' := by
        intro c X
        apply LinearMap.ext
        intro Z
        exact congrArg trace (Matrix.smul_mul c X.val Z.val) |>.trans (trace_smul _ _) }
  have inj : Function.Injective L := by
    intro X Y he
    have eq : X.valᴴ = Y.valᴴ := by
      apply symmetric_unique (hs.star_mem X.property) (hs.star_mem Y.property)
      intro Z
      rw [evalWord, evalWord, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
      exact LinearMap.congr_fun he
        ⟨matTensorPow Z n, Submodule.subset_span ⟨⟨Z,mem_univ Z⟩,rfl⟩⟩
    exact Subtype.ext (by simpa using congrArg Matrix.conjTranspose eq)
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_linearMap_self] at dim
  change W ∈ V
  rw [Submodule.eq_of_le_of_finrank_le sub dim]
  exact hW

end QuantumSpectral

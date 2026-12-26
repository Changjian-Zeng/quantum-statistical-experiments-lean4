import QuantumCommon.Core
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace

namespace QuantumCommon
open Matrix Module

/-- Trace-adjoint maps have fixed-point spaces of equal dimension. -/
theorem trace_fixed_dim {d : ℕ} (T S : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (h : ∀ X Y, Matrix.trace (T X * Y) = Matrix.trace (X * S Y)) :
    Module.finrank ℂ (LinearMap.ker (T - LinearMap.id)) =
    Module.finrank ℂ (LinearMap.ker (S - LinearMap.id)) := by
  let M := Matrix (Fin d) (Fin d) ℂ
  let F : M →ₗ[ℂ] Module.Dual ℂ M :=
    { toFun := fun X =>
        { toFun := fun Y => Matrix.trace (X * Y)
          map_add' := fun Y Z => by rw [mul_add,trace_add]
          map_smul' := fun c Y => by rw [mul_smul_comm,trace_smul];rfl }
      map_add' := fun X Z => by
        apply LinearMap.ext
        intro Y
        change Matrix.trace ((X + Z) * Y) = Matrix.trace (X * Y) + Matrix.trace (Z * Y)
        rw [add_mul,trace_add]
      map_smul' := fun c X => by
        apply LinearMap.ext
        intro Y
        change Matrix.trace ((c • X) * Y) = c • Matrix.trace (X * Y)
        rw [smul_mul_assoc,trace_smul] }
  have hF : Function.Injective F := by
    intro X Z he
    exact Matrix.ext_iff_trace_mul_right.mpr fun Y => DFunLike.congr_fun he Y
  have aux (A B : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
      (hab : ∀ X Y, Matrix.trace (A X * Y) = Matrix.trace (X * B Y)) :
      finrank ℂ (LinearMap.ker (A - LinearMap.id)) ≤
      finrank ℂ (LinearMap.ker (B - LinearMap.id)) := by
    let U := LinearMap.ker (A - LinearMap.id)
    let V := LinearMap.range (B - LinearMap.id)
    have hann (X : U) : F X.val ∈ V.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      rintro _ ⟨Y,rfl⟩
      have hx : A X.val - X.val = 0 := X.property
      change Matrix.trace (X.val * (B Y - Y)) = 0
      rw [mul_sub,trace_sub,← hab,sub_eq_zero.mp hx,sub_self]
    let g : U →ₗ[ℂ] V.dualAnnihilator :=
      (F.comp U.subtype).codRestrict V.dualAnnihilator hann
    have hg : Function.Injective g := by
      intro X Z he
      exact Subtype.ext (hF (congrArg Subtype.val he))
    have hdim : finrank ℂ U ≤ finrank ℂ V.dualAnnihilator :=
      LinearMap.finrank_le_finrank_of_injective hg
    have h₁ := Subspace.finrank_add_finrank_dualAnnihilator_eq V
    have h₂ := (B - LinearMap.id).finrank_range_add_finrank_ker
    exact hdim.trans (le_of_eq (Nat.add_left_cancel (h₁.trans h₂.symm)))
  apply le_antisymm (aux T S h)
  apply aux S T
  intro X Y
  rw [Matrix.trace_mul_comm,← h,Matrix.trace_mul_comm]

end QuantumCommon

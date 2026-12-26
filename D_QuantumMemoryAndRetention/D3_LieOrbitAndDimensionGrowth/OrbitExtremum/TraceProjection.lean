import TraceFamily
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace LieMemory
open Matrix Module
open scoped ComplexOrder

variable {d : ℕ} {V : Submodule ℝ (Space d)}

theorem trace_nondegenerate (hh : V ≤ hermitianPart d) {A : Space d}
    (ha : A ∈ complexForm V) (h : ∀ B ∈ complexForm V, (A * B).trace = 0) : A = 0 :=
  trace_mul_conjTranspose_self_eq_zero_iff.mp (h Aᴴ (adjoint_mem hh ha))

theorem trace_identify (hh : V ≤ hermitianPart d) {X Y : Space d}
    (hx : X ∈ complexForm V) (hy : Y ∈ complexForm V)
    (h : ∀ B ∈ complexForm V, (X * B).trace = (Y * B).trace) : X = Y := by
  apply sub_eq_zero.mp
  apply trace_nondegenerate hh ((complexForm V).sub_mem hx hy)
  intro B hb
  rw [Matrix.sub_mul, trace_sub, h B hb, sub_self]

def traceFunctional (V : Submodule ℝ (Space d)) :
    Space d →ₗ[ℂ] Module.Dual ℂ (complexForm V) where
  toFun A := {
    toFun := fun B => (A * (B : Space d)).trace
    map_add' := by
      intro B C
      rw [Submodule.coe_add, Matrix.mul_add, trace_add]
    map_smul' := by
      intro c B
      rw [Submodule.coe_smul, Matrix.mul_smul, trace_smul, RingHom.id_apply] }
  map_add' := by
    intro A B
    apply LinearMap.ext
    intro C
    change ((A + B) * (C : Space d)).trace = (A * (C : Space d)).trace +
      (B * (C : Space d)).trace
    rw [Matrix.add_mul, trace_add]
  map_smul' := by
    intro c A
    apply LinearMap.ext
    intro B
    change ((c • A) * (B : Space d)).trace = c • (A * (B : Space d)).trace
    rw [Matrix.smul_mul, trace_smul]

theorem trace_restriction_bijective (hh : V ≤ hermitianPart d) :
    Function.Bijective ((traceFunctional V).comp (complexForm V).subtype) := by
  let R := (traceFunctional V).comp (complexForm V).subtype
  have hi : Function.Injective R := by
    intro X Y h
    apply Subtype.ext
    apply trace_identify hh X.property Y.property
    intro B hb
    exact congrArg (fun a : Module.Dual ℂ (complexForm V) => a ⟨B, hb⟩) h
  have hd : finrank ℂ (complexForm V) = finrank ℂ (Module.Dual ℂ (complexForm V)) := by
    rw [Subspace.dual_finrank_eq]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := R)).mp hi⟩

theorem trace_projection (hh : V ≤ hermitianPart d) :
    ∃ Q : Space d →ₗ[ℂ] Space d,
      (∀ A, Q A ∈ complexForm V) ∧
      (∀ A ∈ complexForm V, Q A = A) ∧
      (∀ A, Q Aᴴ = (Q A)ᴴ) ∧
      (∀ A, ∀ B ∈ complexForm V, ((A - Q A) * B).trace = 0) := by
  let U := LinearEquiv.ofBijective _ (trace_restriction_bijective hh)
  let Q := (complexForm V).subtype.comp (U.symm.toLinearMap.comp (traceFunctional V))
  have hm (A : Space d) : Q A ∈ complexForm V := (U.symm (traceFunctional V A)).property
  have he (A B : Space d) (hb : B ∈ complexForm V) :
      (Q A * B).trace = (A * B).trace := by
    have e : traceFunctional V (Q A) = traceFunctional V A :=
      U.apply_symm_apply (traceFunctional V A)
    exact LinearMap.congr_fun e ⟨B, hb⟩
  refine ⟨Q, hm, fun A ha => trace_identify hh (hm A) ha (he A), ?_, ?_⟩
  · intro A
    apply trace_identify hh (hm _) (adjoint_mem hh (hm A))
    intro B hb
    have h := congrArg star (he A Bᴴ (adjoint_mem hh hb))
    rw [← trace_conjTranspose, ← trace_conjTranspose, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose] at h
    rw [he Aᴴ B hb, trace_mul_comm, trace_mul_comm (Q A)ᴴ]
    exact h.symm
  · intro A B hb
    rw [Matrix.sub_mul, trace_sub, he A B hb, sub_self]

end LieMemory

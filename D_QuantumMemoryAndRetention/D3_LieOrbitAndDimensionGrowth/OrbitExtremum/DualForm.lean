import JointOrdered
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section
namespace JointTransport
open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev Sq (I : Type) := Matrix I I ℂ

variable {E : Type} [Ring E] [StarRing E] [Algebra ℂ E]
    (f : E →⋆ₐ[ℂ] Sq I) (g : E →⋆ₐ[ℂ] Sq J)
    (D : Sq J)

def inputPair : Sq I →ₗ[ℂ] Module.Dual ℂ E where
  toFun H := {
    toFun := fun b => (f b * H).trace
    map_add' := by intros; simp [Matrix.add_mul]
    map_smul' := by intros; simp }
  map_add' := by intros; ext; simp [Matrix.mul_add]
  map_smul' := by intros; ext; simp

def gram : E →ₗ[ℂ] Module.Dual ℂ E where
  toFun a := {
    toFun := fun b => (g b * (exp D * g a)).trace
    map_add' := by intros; simp [Matrix.add_mul]
    map_smul' := by intros; simp }
  map_add' := by intros; ext; simp [Matrix.mul_add]
  map_smul' := by intros; ext; simp

theorem gram_injective (hd : D.IsHermitian) (faith : ∀ a, g a = 0 → a = 0) :
    Function.Injective (gram g D) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have z : (g (star a) * (exp D * g a)).trace = 0 := DFunLike.congr_fun ha (star a)
  rw [map_star, star_eq_conjTranspose, trace_mul_comm, Matrix.mul_assoc] at z
  have h := (JointOrdered.faithful_square hd (g a)ᴴ).2
  rw [conjTranspose_conjTranspose] at h
  have e := h.mp z
  apply faith
  simpa only [conjTranspose_conjTranspose, conjTranspose_zero] using congrArg conjTranspose e

variable [FiniteDimensional ℂ E]

theorem transfer (C : Sq I) (hd : D.IsHermitian) (faith : ∀ a, g a = 0 → a = 0)
    (comm : ∀ a, Commute D (g a))
    (matchTrace : ∀ a, (exp C * f a).trace = (exp D * g a).trace) :
    ∃ S : Sq I →ₗ[ℂ] E,
      (∀ H b, (g b * (exp D * g (S H))).trace = (f b * H).trace) ∧
      (∀ H, S Hᴴ = star (S H)) ∧ (∀ a, S (exp C * f a) = a) := by
  have hi := gram_injective g D hd faith
  have bi : Function.Bijective (gram g D) := ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq]) (f := gram g D)).mp hi⟩
  let e := LinearEquiv.ofBijective (gram g D) bi
  let S := e.symm.toLinearMap.comp (inputPair f)
  have rep (H) : gram g D (S H) = inputPair f H := e.apply_symm_apply _
  have pair (H b) : (g b * (exp D * g (S H))).trace = (f b * H).trace :=
    DFunLike.congr_fun (rep H) b
  refine ⟨S, pair, ?_, ?_⟩
  · intro H
    apply hi
    rw [rep]
    apply LinearMap.ext
    intro b
    change (f b * Hᴴ).trace = (g b * (exp D * g (star (S H)))).trace
    have z := congrArg star (pair H (star b))
    rw [map_star, map_star, star_eq_conjTranspose, star_eq_conjTranspose,
      ← trace_conjTranspose, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, hd.exp.eq,
      trace_mul_comm _ (g b), trace_mul_comm _ (f b)] at z
    have h := (comm (star (S H))).exp_left.eq
    rw [map_star, star_eq_conjTranspose] at h
    rw [map_star, star_eq_conjTranspose, h]
    exact z.symm
  · intro a
    apply hi
    rw [rep]
    apply LinearMap.ext
    intro b
    change (f b * (exp C * f a)).trace = (g b * (exp D * g a)).trace
    rw [trace_mul_comm (f b), trace_mul_comm (g b), Matrix.mul_assoc, Matrix.mul_assoc,
      ← map_mul, ← map_mul, matchTrace]

end JointTransport
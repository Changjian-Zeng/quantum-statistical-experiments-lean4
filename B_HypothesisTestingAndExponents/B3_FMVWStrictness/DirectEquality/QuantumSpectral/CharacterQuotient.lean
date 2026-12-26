import QuantumSpectral.CharacterInterpolation

/-! Reduction of interpolation on a zero set to the idempotent principle
on the full character space of a Banach algebra quotient. -/
namespace QuantumSpectral
open WeakDual

/-- The clopen idempotent principle, stated as an explicit hypothesis. -/
def ShilovPrinciple : Prop :=
  ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (U : Set (characterSpace ℂ A)), IsClopen U →
    ∃ b : A, IsIdempotentElem b ∧ (∀ φ ∈ U, φ b = 0) ∧
      ∀ φ : characterSpace ℂ A, φ ∉ U → φ b = 1

private theorem quotient_interpolation (h : ShilovPrinciple) {A : Type}
    [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (u : A) (U : Set {φ : characterSpace ℂ A // φ u = 0}) (hu : IsClopen U)
    (J : Ideal A) [IsClosed (J : Set A)] (mem : u ∈ J)
    (vanish : ∀ φ : {φ : characterSpace ℂ A // φ u = 0}, ∀ a ∈ J, φ.val a = 0) :
    ∃ b : A, (∀ φ ∈ U, φ.val b = 0) ∧
      ∀ φ : {φ : characterSpace ℂ A // φ u = 0}, φ ∉ U → φ.val b = 1 := by
  let q := Ideal.Quotient.mkₐ ℂ J
  have qu : q u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr mem
  let pull (χ : characterSpace ℂ (A ⧸ J)) : characterSpace ℂ A :=
    CharacterSpace.equivAlgHom.symm ((CharacterSpace.toAlgHom χ).comp q)
  have ep (χ : characterSpace ℂ (A ⧸ J)) (a : A) : pull χ a = χ (q a) := rfl
  have cp : Continuous pull := by
    apply continuous_induced_rng.mpr
    exact WeakDual.continuous_of_continuous_eval fun a =>
      (gelfandTransform ℂ (A ⧸ J) (q a)).continuous
  have zero (χ) : pull χ u = 0 := by rw [ep, qu, map_zero]
  let toSlice := fun χ => (⟨pull χ, zero χ⟩ : {φ : characterSpace ℂ A // φ u = 0})
  have cont : Continuous toSlice := cp.subtype_mk zero
  have onto : Function.Surjective toSlice := by
    intro φ
    let g := CharacterSpace.toAlgHom φ.val
    have kill : ∀ a ∈ J, g a = 0 := vanish φ
    let l := Ideal.Quotient.liftₐ J g kill
    let χ : characterSpace ℂ (A ⧸ J) := CharacterSpace.equivAlgHom.symm l
    refine ⟨χ, Subtype.ext (CharacterSpace.ext fun a => ?_)⟩
    exact congrArg (fun f : A →ₐ[ℂ] ℂ => f a) (Ideal.Quotient.liftₐ_comp J g kill)
  obtain ⟨b, _, onU, offU⟩ := h (A ⧸ J) (toSlice ⁻¹' U) (hu.preimage cont)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mkₐ_surjective ℂ J b
  refine ⟨a, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨χ, rfl⟩ := onto φ
    change χ (q a) = 0
    exact (congrArg (fun z => χ z) ha).trans (onU χ hφ)
  · intro φ hφ
    obtain ⟨χ, rfl⟩ := onto φ
    change χ (q a) = 1
    exact (congrArg (fun z => χ z) ha).trans (offU χ hφ)

/-- Use the intersection of all character kernels over the slice.
This construction also works for the empty slice, where the quotient is zero. -/
theorem character_interpolation_of_shilov (h : ShilovPrinciple) : CharacterInterpolation := by
  intro A _ _ _ u U hu
  let S := {φ : characterSpace ℂ A // φ u = 0}
  let J : Ideal A := ⨅ φ : S, RingHom.ker (CharacterSpace.toAlgHom φ.val)
  have test (a : A) : a ∈ J ↔ ∀ φ : S, φ.val a = 0 := by
    unfold J
    rw [Ideal.mem_iInf]
    exact Iff.rfl
  have closed : IsClosed (J : Set A) := by
    have e : (J : Set A) = ⋂ φ : S, {a : A | φ.val a = 0} := by
      ext a
      rw [Set.mem_iInter]
      exact test a
    rw [e]
    exact isClosed_iInter fun φ => isClosed_eq φ.val.val.continuous continuous_const
  exact quotient_interpolation h u U hu J ((test u).mpr fun φ => φ.property)
    (fun φ a ha => (test a).mp ha φ)

end QuantumSpectral

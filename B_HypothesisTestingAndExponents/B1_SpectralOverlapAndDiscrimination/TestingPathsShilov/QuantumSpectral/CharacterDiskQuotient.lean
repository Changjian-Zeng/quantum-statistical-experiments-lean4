import QuantumSpectral.CharacterInterpolation
import QuantumSpectral.CharacterDisk

/-! Exact interpolation on a character zero set from strict disk separation. -/
namespace QuantumSpectral
open WeakDual

private theorem quotient_disk {A : Type}
    [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (u : A) (U : Set {φ : characterSpace ℂ A // φ u = 0}) (a : A)
    (l : ∀ φ ∈ U, ‖φ.val a‖ < 1)
    (r : ∀ φ : {φ : characterSpace ℂ A // φ u = 0}, φ ∉ U → 1 < ‖φ.val a‖)
    (J : Ideal A) [IsClosed (J : Set A)] (mem : u ∈ J)
    (vanish : ∀ φ : {φ : characterSpace ℂ A // φ u = 0}, ∀ a ∈ J, φ.val a = 0) :
    ∃ b : A, (∀ φ ∈ U, φ.val b = 0) ∧
      ∀ φ : {φ : characterSpace ℂ A // φ u = 0}, φ ∉ U → φ.val b = 1 := by
  let q := Ideal.Quotient.mkₐ ℂ J
  have qu : q u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr mem
  let pull (χ : characterSpace ℂ (A ⧸ J)) : characterSpace ℂ A :=
    CharacterSpace.equivAlgHom.symm ((CharacterSpace.toAlgHom χ).comp q)
  have ep (χ : characterSpace ℂ (A ⧸ J)) (a : A) : pull χ a = χ (q a) := rfl
  have zero (χ) : pull χ u = 0 := by rw [ep, qu, map_zero]
  let toSlice := fun χ => (⟨pull χ, zero χ⟩ : {φ : characterSpace ℂ A // φ u = 0})
  have onto : Function.Surjective toSlice := by
    intro φ
    let g := CharacterSpace.toAlgHom φ.val
    have kill : ∀ a ∈ J, g a = 0 := vanish φ
    let lift := Ideal.Quotient.liftₐ J g kill
    let χ : characterSpace ℂ (A ⧸ J) := CharacterSpace.equivAlgHom.symm lift
    refine ⟨χ, Subtype.ext (CharacterSpace.ext fun a => ?_)⟩
    exact congrArg (fun f : A →ₐ[ℂ] ℂ => f a) (Ideal.Quotient.liftₐ_comp J g kill)
  obtain ⟨b, onU, offU⟩ := disk_interpolation (A ⧸ J) (toSlice ⁻¹' U) (q a)
    (fun χ hχ => l (toSlice χ) hχ) (fun χ hχ => r (toSlice χ) hχ)
  obtain ⟨z₀, hz₀⟩ := Ideal.Quotient.mkₐ_surjective ℂ J b
  refine ⟨z₀, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨χ, rfl⟩ := onto φ
    change χ (q z₀) = 0
    exact (congrArg (fun z => χ z) hz₀).trans (onU χ hφ)
  · intro φ hφ
    obtain ⟨χ, rfl⟩ := onto φ
    change χ (q z₀) = 1
    exact (congrArg (fun z => χ z) hz₀).trans (offU χ hφ)

/-- Only the values on the zero set must avoid the unit circle. The ideal
of all elements vanishing there also works when this set is empty. -/
theorem disk_on_kernel (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A]
    (u : A) (U : Set {φ : characterSpace ℂ A // φ u = 0}) (a : A)
    (l : ∀ φ ∈ U, ‖φ.val a‖ < 1)
    (r : ∀ φ : {φ : characterSpace ℂ A // φ u = 0}, φ ∉ U → 1 < ‖φ.val a‖) :
    ∃ b : A, (∀ φ ∈ U, φ.val b = 0) ∧
      ∀ φ : {φ : characterSpace ℂ A // φ u = 0}, φ ∉ U → φ.val b = 1 := by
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
  exact quotient_disk u U a l r J ((test u).mpr fun φ => φ.property)
    (fun φ a ha => (test a).mp ha φ)

/-- The strict disk criterion for every clopen portion of a character zero set. -/
def DiskSeparation : Prop :=
  ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (u : A) (U : Set {φ : characterSpace ℂ A // φ u = 0}), IsClopen U →
    ∃ a : A, (∀ φ ∈ U, ‖φ.val a‖ < 1) ∧
      ∀ φ : {φ : characterSpace ℂ A // φ u = 0}, φ ∉ U → 1 < ‖φ.val a‖

theorem character_interpolation_iff_disk : CharacterInterpolation ↔ DiskSeparation := by
  constructor
  · intro h A _ _ _ u U hu
    obtain ⟨b, l, r⟩ := h A u U hu
    refine ⟨b+b, fun φ hp => ?_, fun φ hp => ?_⟩
    · rw [map_add, l φ hp]
      norm_num
    · rw [map_add, r φ hp, one_add_one_eq_two]
      norm_num
  · intro h A _ _ _ u U hu
    obtain ⟨a, l, r⟩ := h A u U hu
    exact disk_on_kernel A u U a l r

end QuantumSpectral

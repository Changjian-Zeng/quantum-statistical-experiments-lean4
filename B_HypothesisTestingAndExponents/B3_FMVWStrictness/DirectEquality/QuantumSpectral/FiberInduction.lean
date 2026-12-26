import QuantumSpectral.FiberTypes
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Topology.Algebra.Ring.Ideal

noncomputable section
namespace QuantumSpectral.Interpolation
open WeakDual Set
open scoped Classical

private def Room (n : ℕ) : Prop :=
  ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (U : Set (characterSpace ℂ A)) (S : List A), S.length = n → IsClopen U →
    (∀ φ ∈ U, ∀ ψ : characterSpace ℂ A, ψ ∉ U → ∃ t ∈ S, φ t ≠ ψ t) →
    ∃ b : A, IsIdempotentElem b ∧ (∀ φ ∈ U, φ b = 0) ∧
      ∀ φ : characterSpace ℂ A, φ ∉ U → φ b = 1

variable {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem finite_coordinates (U : Set (characterSpace ℂ A)) (hu : IsClopen U) :
    ∃ S : List A, ∀ φ ∈ U, ∀ ψ : characterSpace ℂ A, ψ ∉ U → ∃ t ∈ S, φ t ≠ ψ t := by
  let V (t : A) := {p : characterSpace ℂ A × characterSpace ℂ A | p.1 t ≠ p.2 t}
  have op (t : A) : IsOpen (V t) :=
    isOpen_ne_fun ((gelfandTransform ℂ A t).continuous.comp continuous_fst)
      ((gelfandTransform ℂ A t).continuous.comp continuous_snd)
  have cov : U ×ˢ Uᶜ ⊆ ⋃ t, V t := by
    rintro ⟨φ,ψ⟩ ⟨hp,hq⟩
    by_contra bad
    have eq : φ = ψ := CharacterSpace.ext fun t => by
      by_contra h
      exact bad (mem_iUnion.mpr ⟨t,h⟩)
    exact hq (eq ▸ hp)
  obtain ⟨F,hF⟩ :=
    (hu.isClosed.isCompact.prod hu.isOpen.isClosed_compl.isCompact).elim_finite_subcover V op cov
  refine ⟨F.toList,fun φ hp ψ hq => ?_⟩
  obtain ⟨x,hx,he⟩ := mem_iUnion₂.mp (hF (show (φ,ψ) ∈ U ×ˢ Uᶜ from ⟨hp,hq⟩))
  exact ⟨x,Finset.mem_toList.mpr hx,he⟩

private theorem lift_on_quotient {n : ℕ} (ih : Room n)
    (x : A) (U : Set (characterSpace ℂ A)) (S : List A) (len : S.length = n)
    (hu : IsClopen U)
    (split : ∀ φ ∈ U, ∀ ψ : characterSpace ℂ A, ψ ∉ U → ∃ t ∈ x :: S, φ t ≠ ψ t)
    (z : ℂ) (J : Ideal A) [IsClosed (J : Set A)] (mem : algebraMap ℂ A z - x ∈ J)
    (vanish : ∀ φ : characterSpace ℂ A, φ x = z → ∀ a ∈ J, φ a = 0) :
    ∃ a : A, a*a-a ∈ J ∧
      ∀ φ : characterSpace ℂ A, φ x = z → φ a = (if φ ∈ U then 0 else 1) := by
  let q := Ideal.Quotient.mkₐ ℂ J
  have qu : q (algebraMap ℂ A z - x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr mem
  let pull (χ : characterSpace ℂ (A ⧸ J)) : characterSpace ℂ A :=
    CharacterSpace.equivAlgHom.symm ((CharacterSpace.toAlgHom χ).comp q)
  have ep (χ) (a : A) : pull χ a = χ (q a) := rfl
  have cp : Continuous pull := by
    apply continuous_induced_rng.mpr
    exact WeakDual.continuous_of_continuous_eval fun a =>
      (gelfandTransform ℂ (A ⧸ J) (q a)).continuous
  have zero (χ) : pull χ x = z := by
    have hz : pull χ (algebraMap ℂ A z - x) = 0 := by rw [ep,qu,map_zero]
    rw [map_sub,AlgHomClass.commutes] at hz
    exact (sub_eq_zero.mp hz).symm
  have onto (φ : characterSpace ℂ A) (hp : φ x = z) : ∃ χ, pull χ = φ := by
    let g := CharacterSpace.toAlgHom φ
    have kill : ∀ a ∈ J, g a = 0 := vanish φ hp
    let l := Ideal.Quotient.liftₐ J g kill
    let χ : characterSpace ℂ (A ⧸ J) := CharacterSpace.equivAlgHom.symm l
    refine ⟨χ, CharacterSpace.ext fun a => ?_⟩
    exact congrArg (fun f : A →ₐ[ℂ] ℂ => f a) (Ideal.Quotient.liftₐ_comp J g kill)
  have test : ∀ χ ∈ pull ⁻¹' U, ∀ η : characterSpace ℂ (A ⧸ J), η ∉ pull ⁻¹' U →
      ∃ t ∈ S.map q, χ t ≠ η t := by
    intro χ hχ η hη
    obtain ⟨t,ht,ne⟩ := split (pull χ) hχ (pull η) hη
    rcases List.mem_cons.mp ht with h|h
    · exact False.elim (ne (by rw [h,zero,zero]))
    exact ⟨q t,List.mem_map.mpr ⟨t,h,rfl⟩,ne⟩
  obtain ⟨b,hb,onU,offU⟩ := ih (A ⧸ J) (pull ⁻¹' U) (S.map q)
    (by rw [List.length_map,len]) (hu.preimage cp) test
  obtain ⟨a,ha⟩ := Ideal.Quotient.mkₐ_surjective ℂ J b
  refine ⟨a,Ideal.Quotient.eq_zero_iff_mem.mp ?_,?_⟩
  · change q (a*a-a) = 0
    rw [map_sub,map_mul,ha]
    exact sub_eq_zero.mpr hb
  · intro φ hp
    obtain ⟨χ,rfl⟩ := onto φ hp
    rw [ep,ha]
    split
    · exact onU χ ‹_›
    · exact offU χ ‹_›

private theorem fiber_of_room {n : ℕ} (ih : Room n)
    (x : A) (U : Set (characterSpace ℂ A)) (S : List A) (len : S.length = n)
    (hu : IsClopen U)
    (split : ∀ φ ∈ U, ∀ ψ : characterSpace ℂ A, ψ ∉ U → ∃ t ∈ x :: S, φ t ≠ ψ t)
    (z : ℂ) : FiberIdem x U z := by
  let I : Ideal A := Ideal.span ({algebraMap ℂ A z - x} : Set A)
  have mem : algebraMap ℂ A z - x ∈ I.closure :=
    subset_closure (show algebraMap ℂ A z - x ∈ I from Ideal.subset_span (by simp))
  have closed : IsClosed (I.closure : Set A) := isClosed_closure
  have vanish : ∀ φ : characterSpace ℂ A, φ x = z → ∀ a ∈ I.closure, φ a = 0 := by
    intro φ hp
    have incl : (I : Set A) ⊆ {a | φ a = 0} := by
      intro a ha
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
      show φ ((algebraMap ℂ A z - x)*b) = 0
      rw [map_mul,map_sub,AlgHomClass.commutes,hp]
      simp
    exact fun _ ha => closure_minimal incl (isClosed_eq φ.val.continuous continuous_const) ha
  obtain ⟨a,ha,he⟩ := lift_on_quotient ih x U S len hu split z I.closure mem vanish
  intro ε hε
  obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp (show a*a-a ∈ closure (I : Set A) from ha) ε hε
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hw
  rw [dist_eq_norm] at hd
  exact ⟨a,b,hd,he⟩

private theorem all_rooms (h : FiberStep) (n : ℕ) : Room n := by
  induction n with
  | zero =>
    intro A _ _ _ U S len _ sp
    have hz := List.length_eq_zero_iff.mp len
    by_cases test : U.Nonempty
    · obtain ⟨φ,hφ⟩ := test
      refine ⟨0,by show (0:A)*0=0; simp,fun ψ _ => map_zero ψ,?_⟩
      intro ψ hψ
      obtain ⟨t,ht,_⟩ := sp φ hφ ψ hψ
      simp [hz] at ht
    · exact ⟨1,by show (1:A)*1=1; simp,fun φ hφ => (test ⟨φ,hφ⟩).elim,fun ψ _ => map_one ψ⟩
  | succ n ih =>
    intro A _ _ _ U S len hu sp
    cases S with
    | nil => simp at len
    | cons x S =>
      have hs : S.length = n := Nat.succ.inj len
      exact h A x U hu (fiber_of_room ih x U S hs hu sp)

theorem shilov_of_fiberStep (h : FiberStep) : QuantumSpectral.ShilovPrinciple := by
  intro A _ _ _ U hu
  obtain ⟨S,hS⟩ := finite_coordinates U hu
  exact all_rooms h S.length A U S rfl hu hS

end QuantumSpectral.Interpolation

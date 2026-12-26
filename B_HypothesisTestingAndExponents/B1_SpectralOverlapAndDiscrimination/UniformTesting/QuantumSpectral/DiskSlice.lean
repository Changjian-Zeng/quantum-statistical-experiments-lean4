import QuantumSpectral.CharacterDiskQuotient
import QuantumSpectral.SliceCharacter
import QuantumSpectral.RadialBridge

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open Set WeakDual

/-- Only one polynomial and a strict gap are needed. -/
def DiskWitness (K : Set (Space m)) (t : ℝ) (U : Set (TraceSlice K t)) : Prop :=
  ∃ p : Space m → ℂ, Poly p ∧
    (∀ Z ∈ U, ‖p Z.val‖ < 1) ∧ (∀ Z : TraceSlice K t, Z ∉ U → 1 < ‖p Z.val‖)

theorem disk_iff_extension {K : Set (Space m)} (kc : IsCompact K) (kh : hull K = K)
    {t : ℝ} (U : Set (TraceSlice K t)) :
    DiskWitness K t U ↔ ExtendsSlice K t U := by
  constructor
  · rintro ⟨p,hp,small,large⟩
    have : CompactSpace K := isCompact_iff_compactSpace.mp kc
    let A := uniformFunctions K
    let F := {φ : characterSpace ℂ A // φ (traceDifference K t) = 0}
    let project : F → TraceSlice K t := fun φ =>
      ⟨characterMatrix φ.val,by
        have mem := character_in_hull φ.val
        rw [kh] at mem
        exact mem,
        (character_trace φ.val t).mp φ.property⟩
    obtain ⟨b,h0,h1⟩ := disk_on_kernel A (traceDifference K t) (project ⁻¹' U)
      (restrictPolynomial K hp)
      (fun φ h => by rw [character_polynomial]; exact small (project φ) h)
      (fun φ h => by rw [character_polynomial]; exact large (project φ) h)
    obtain ⟨f,app,ev⟩ := uniform_extension b
    let e : TraceSlice K t → F := fun x =>
      ⟨pointCharacter ⟨x.val,x.property.1⟩,
        (character_trace _ t).mpr (by rw [point_matrix]; exact x.property.2)⟩
    have inv (x : TraceSlice K t) : project (e x) = x := Subtype.ext (point_matrix _)
    have at_x (x : TraceSlice K t) : f x.val = (e x).val b :=
      ev ⟨x.val,x.property.1⟩
    refine ⟨f,app,?_,?_⟩
    · intro x hx
      rw [at_x]
      exact h0 _ (show project (e x) ∈ U by rwa [inv])
    · intro x hx
      rw [at_x]
      exact h1 _ (show project (e x) ∉ U by rwa [inv])
  · rintro ⟨f,ap,h0,h1⟩
    obtain ⟨p,hp,b⟩ := ap (1/4) (by norm_num)
    refine ⟨fun X => 2*p X,(Poly.const 2).mul hp,fun x hx => ?_,fun x hx => ?_⟩
    · have small := b x.val x.property.1
      rw [h0 x hx,sub_zero] at small
      rw [norm_mul,Complex.norm_ofNat]
      linarith
    · have large := b x.val x.property.1
      rw [h1 x hx,norm_sub_rev] at large
      have near := norm_sub_norm_le (1:ℂ) (p x.val)
      rw [norm_one] at near
      rw [norm_mul,Complex.norm_ofNat]
      linarith

def DiskCut (A B : Set (Space m)) (t : ℝ) : Prop :=
  ∃ U : Set (TraceSlice (hull (A ∪ B)) t), DiskWitness (hull (A ∪ B)) t U ∧
    (∀ Z : TraceSlice (hull (A ∪ B)) t, Z.val ∈ A → Z ∈ U) ∧
      (∀ Z : TraceSlice (hull (A ∪ B)) t, Z.val ∈ B → Z ∉ U)

theorem disk_cut_split {A B : Set (Space m)} (ka : IsCompact A) (kb : IsCompact B)
    {t : ℝ} (h : DiskCut A B t) : BoundedSplit A B t := by
  obtain ⟨U,u,l,r⟩ := h
  have kc := poly_hull_compact (ka.union kb)
  exact slice_split kc ((disk_iff_extension kc (hull_idem _) U).mp u) l r

end QuantumSpectral

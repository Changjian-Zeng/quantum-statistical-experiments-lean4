import SegmentWindow

noncomputable section
namespace BandMass

open Finset Module InnerProductSpace ContinuousLinearMap SegmentProjection
open scoped InnerProductSpace ComplexOrder

variable {m p : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {e : ℤ → E}

def bandSpace (p : ℕ) (e : ℤ → E) (i : Fin m) : Submodule ℂ E :=
  Submodule.span ℂ (e '' {x : ℤ | |x - (i.val : ℤ)| < (p : ℤ)})

def window (p : ℕ) (i : Fin m) : Finset ℤ :=
  Ioo ((i.val:ℤ)-p) ((i.val:ℤ)+p)

theorem mem_window (i : Fin m) (x : ℤ) :
    x ∈ window p i ↔ |x - (i.val:ℤ)| < (p:ℤ) := by
  rw [window,mem_Ioo,abs_lt]
  omega

theorem window_range (i : Fin m) {x : ℤ} (h : x ∈ window p i) :
    -(p:ℤ) ≤ x ∧ x < (m:ℤ)+p := by
  rw [window,mem_Ioo] at h
  omega

omit [FiniteDimensional ℂ E] in
theorem window_orthonormal (he : Standard m p e) (i : Fin m) :
    Orthonormal ℂ (fun x : ↥(window p i) => e x.val) := by
  apply orthonormal_iff_ite.mpr
  intro x y
  have a := window_range i x.property
  have b := window_range i y.property
  rw [he _ _ a.1 a.2 b.1 b.2]
  exact if_congr Subtype.val_injective.eq_iff rfl rfl

theorem range_projection {I : Type} [Fintype I] {v : I → E} (h : Orthonormal ℂ v) :
    (Submodule.span ℂ (Set.range v)).starProjection = ∑ j, rankOne ℂ (v j) (v j) := by
  let b := Basis.span h.linearIndependent
  have hb : Orthonormal ℂ b := by
    convert! orthonormal_span h
    simp [b,Basis.span_apply]
  have eq := (b.toOrthonormalBasis hb).starProjection_eq_sum_rankOne
  simpa [b,Basis.span_apply] using eq

theorem band_projection (he : Standard m p e) (i : Fin m) :
    (bandSpace p e i).starProjection =
      ∑ x ∈ window p i, rankOne ℂ (e x) (e x) := by
  have s : e '' {x : ℤ | |x - (i.val:ℤ)| < (p:ℤ)} =
      Set.range (fun x : ↥(window p i) => e x.val) := by
    ext z
    constructor
    · rintro ⟨x,h,rfl⟩
      exact ⟨⟨x,(mem_window i x).mpr h⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,(mem_window i x.val).mp x.property,rfl⟩
  rw [bandSpace,s,range_projection (window_orthonormal he i)]
  exact sum_coe_sort _ (fun x => rankOne ℂ (e x) (e x))

end BandMass

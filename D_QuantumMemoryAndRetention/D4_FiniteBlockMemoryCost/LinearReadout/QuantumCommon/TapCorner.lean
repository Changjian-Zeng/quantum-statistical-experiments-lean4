import QuantumCommon.TapWord

/-! A nonzero projection inside a minimal commutant block has
one-dimensional range if every word compresses to a scalar. -/
namespace QuantumCommon
open Matrix CatalystCenterPetz
variable {σ : Type} {d : ℕ} {X : σ → Matrix (Fin d) (Fin d) ℂ}
    {E P : Matrix (Fin d) (Fin d) ℂ}

theorem tap_corner (hx : ∀ i, (X i).IsHermitian) (he : IsMinProjIn (rowComm X) E)
    (hp : IsOrthProj P) (hn : P ≠ 0) (hep : E * P = P)
    (hc : ∀ l : List σ, ∃ c : ℂ, P * (l.map X).prod * P = c • P) :
    ∃ u : Fin d → ℂ, u ≠ 0 ∧ P *ᵥ u = u ∧ ∀ x, ∃ c : ℂ, P *ᵥ x = c • u := by
  obtain ⟨x,hx'⟩ : ∃ x, P *ᵥ x ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext_of_mulVec_single (fun j => by rw [h,zero_mulVec]))
  let u := P *ᵥ x
  have hu : P *ᵥ u = u := by rw [show u = P *ᵥ x from rfl,mulVec_mulVec,hp.2]
  have heu : E *ᵥ u = u := by rw [show u = P *ᵥ x from rfl,mulVec_mulVec,hep]
  refine ⟨u,hx',hu,fun y => ?_⟩
  have hy : P *ᵥ y ∈ LinearMap.range E.mulVecLin :=
    ⟨P *ᵥ y,by rw [mulVecLin_apply,mulVec_mulVec,hep]⟩
  rw [tap_range_eq hx he hx' heu] at hy
  have aux (z : Fin d → ℂ)
      (hz : z ∈ Submodule.span ℂ (Set.range (fun l : List σ => tapWord X l u))) :
      ∃ c : ℂ, P *ᵥ z = c • u := by
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l,rfl⟩ := hw
      obtain ⟨c,hc'⟩ := hc l
      refine ⟨c,?_⟩
      have h := congrArg (fun A => A *ᵥ u) hc'
      rw [← mulVec_mulVec,hu,← mulVec_mulVec,smul_mulVec,hu] at h
      change P *ᵥ tapWord X l u = c • u
      rw [tapWord_prod]
      exact h
    | zero => exact ⟨0,by rw [mulVec_zero,zero_smul]⟩
    | add w w' _ _ hw hw' =>
      obtain ⟨c,hc'⟩ := hw
      obtain ⟨b,hb⟩ := hw'
      exact ⟨c+b,by rw [mulVec_add,hc',hb,add_smul]⟩
    | smul c w _ hw =>
      obtain ⟨b,hb⟩ := hw
      exact ⟨c*b,by rw [mulVec_smul,hb,mul_smul]⟩
  obtain ⟨c,hh⟩ := aux _ hy
  exact ⟨c,by rwa [mulVec_mulVec,hp.2] at hh⟩

end QuantumCommon

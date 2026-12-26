import QuantumCommon.CornerFinal

/-! All ordered products of the rows acting on a nonzero vector
in a minimal commutant projection span the range of this projection. -/
noncomputable section
namespace QuantumCommon
open Matrix CatalystCenterPetz
variable {σ : Type} {d : ℕ}

def tapWord (X : σ → Matrix (Fin d) (Fin d) ℂ) : List σ → (Fin d → ℂ) → (Fin d → ℂ)
  | [], u => u
  | i :: l, u => X i *ᵥ tapWord X l u

theorem tapWord_prod (X : σ → Matrix (Fin d) (Fin d) ℂ) (l : List σ) (u : Fin d → ℂ) :
    tapWord X l u = (l.map X).prod *ᵥ u := by
  induction l with
  | nil => rw [tapWord,List.map_nil,List.prod_nil,one_mulVec]
  | cons i l h => rw [tapWord,h,List.map_cons,List.prod_cons,mulVec_mulVec]

variable {X : σ → Matrix (Fin d) (Fin d) ℂ} {E : Matrix (Fin d) (Fin d) ℂ}
    {u : Fin d → ℂ}

private theorem tap_preserves (i : σ) (x : Fin d → ℂ)
    (hx : x ∈ Submodule.span ℂ (Set.range (fun l : List σ => tapWord X l u))) :
    X i *ᵥ x ∈ Submodule.span ℂ (Set.range (fun l : List σ => tapWord X l u)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l,rfl⟩ := hy
    exact Submodule.subset_span ⟨i :: l,rfl⟩
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [mulVec_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [mulVec_smul]; exact Submodule.smul_mem _ c hy

private theorem tap_fixed (hc : E ∈ rowComm X) (heu : E *ᵥ u = u)
    (x : Fin d → ℂ) (hx : x ∈ Submodule.span ℂ (Set.range (fun l : List σ => tapWord X l u))) :
    E *ᵥ x = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l,rfl⟩ := hy
    change E *ᵥ tapWord X l u = tapWord X l u
    induction l with
    | nil => exact heu
    | cons i l h => rw [tapWord,mulVec_mulVec,hc i,← mulVec_mulVec,h]
  | zero => rw [mulVec_zero]
  | add y z _ _ hy hz => rw [mulVec_add,hy,hz]
  | smul c y _ hy => rw [mulVec_smul,hy]

/-- Minimality forces the orthogonal projection onto the word span to be E. -/
theorem tap_range_eq (hx : ∀ i, (X i).IsHermitian)
    (he : IsMinProjIn (rowComm X) E) (hu : u ≠ 0) (heu : E *ᵥ u = u) :
    LinearMap.range E.mulVecLin =
      Submodule.span ℂ (Set.range (fun l : List σ => tapWord X l u)) := by
  let W := Submodule.span ℂ (Set.range (fun l : List σ => tapWord X l u))
  let V : Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
    W.comap (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).toLinearMap
  obtain ⟨F,hF⟩ := Matrix.toEuclideanLin.surjective V.starProjection.toLinearMap
  have hv (x : Fin d → ℂ) :
      F *ᵥ x = WithLp.ofLp (V.starProjection (WithLp.toLp 2 x)) :=
    congrArg WithLp.ofLp (LinearMap.congr_fun hF (WithLp.toLp 2 x))
  have mem (x : Fin d → ℂ) : F *ᵥ x ∈ W := by
    rw [hv]
    exact (V.orthogonalProjectionOnto (WithLp.toLp 2 x)).property
  have fix (x : Fin d → ℂ) (hm : x ∈ W) : F *ᵥ x = x := by
    have hm' : WithLp.toLp 2 x ∈ V := hm
    rw [hv,V.starProjection_eq_self_iff.mpr hm']
  have herm : Fᴴ = F := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,hF]
    exact V.starProjection_isSymmetric.adjoint_eq
  have idem : F * F = F := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec]
    exact fix _ (mem _)
  have hc : F ∈ rowComm X := by
    intro i
    have stable : F * (X i * F) = X i * F := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [← mulVec_mulVec,← mulVec_mulVec _ (X i)]
      exact fix _ (tap_preserves i _ (mem _))
    have e := congrArg Matrix.conjTranspose stable
    rw [conjTranspose_mul,conjTranspose_mul,herm,(hx i).eq,Matrix.mul_assoc,stable] at e
    exact e.symm
  have hn : F ≠ 0 := by
    have hf := fix u (Submodule.subset_span ⟨[],rfl⟩)
    intro h
    rw [h,zero_mulVec] at hf
    exact hu hf.symm
  have hef : E * F = F := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec]
    exact tap_fixed he.1.1 heu _ (mem _)
  rw [← he.2.2 F ⟨hc,herm,idem⟩ hn hef]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact mem x
  · exact fun x hx => ⟨x,fix x hx⟩

end QuantumCommon

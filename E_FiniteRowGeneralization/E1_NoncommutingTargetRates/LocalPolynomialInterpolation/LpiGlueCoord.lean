import LpiGlueSpan

namespace LocalPolynomialInterpolation
open Finset MvPolynomial SymmetricCondition

variable {σ T ι : Type}
local notation "Poly" => MvPolynomial σ ℂ

theorem glue_coordinates (F : ι → Poly) (hf : ∀ i, (F i).IsHomogeneous 1) :
    ∃ (φ : Poly →ₐ[ℂ] MvPolynomial (σ ⊕ σ) ℂ) (ψ : MvPolynomial (σ ⊕ σ) ℂ →ₐ[ℂ] Poly),
      (∀ p, ψ (φ p) = p) ∧
      (∀ n (p : Poly), p.IsHomogeneous n → (φ p).IsHomogeneous n) ∧
      Ideal.map φ (Ideal.span (Set.range F)) ≤ Ideal.span (X '' Set.range (Sum.inl : σ → σ ⊕ σ)) ∧
      Ideal.map ψ (Ideal.span (X '' Set.range (Sum.inl : σ → σ ⊕ σ))) ≤ Ideal.span (Set.range F) := by
  let S := Submodule.span ℂ (Set.range F)
  obtain ⟨T,hT⟩ := S.exists_isCompl
  let P := S.projection T hT
  have hs (p : Poly) : P p ∈ S := Submodule.projection_apply_mem hT p
  have he (i : ι) : P (F i) = F i :=
    Submodule.projection_apply_left hT ⟨F i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hsh : S ≤ homogeneousSubmodule σ ℂ 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (mem_homogeneousSubmodule _ _).mpr (hf i)
  have hp (p : Poly) : (P p).IsHomogeneous 1 :=
    (mem_homogeneousSubmodule _ _).mp (hsh (hs p))
  let L : Poly →ₐ[ℂ] MvPolynomial (σ ⊕ σ) ℂ := aeval fun i => X (.inl i)
  let R : Poly →ₐ[ℂ] MvPolynomial (σ ⊕ σ) ℂ := aeval fun i => X (.inr i)
  let f := L.toLinearMap + R.toLinearMap.comp (LinearMap.id - P)
  have hf' (p : Poly) : f p = L p + R (p-P p) := by
    simp only [f,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.id_apply,AlgHom.toLinearMap_apply]
  let φ := aeval (R := ℂ) (fun i => f (X i))
  let ψ : MvPolynomial (σ ⊕ σ) ℂ →ₐ[ℂ] Poly := aeval (Sum.elim (fun i => P (X i)) X)
  have hr : ψ.comp R = AlgHom.id ℂ Poly := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [ψ,R]
  have ha (p : Poly) : ψ (R p) = p := DFunLike.congr_fun hr p
  have hb (i : σ) : ψ (L (X i)) = P (X i) := by simp [ψ,L]
  have hv : ψ.comp φ = AlgHom.id ℂ Poly := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,show φ (X i) = f (X i) from aeval_X _ _]
    rw [hf',AlgHom.id_apply]
    rw [map_add,hb,ha,add_sub_cancel]
  have hu {p : Poly} (h : p.IsHomogeneous 1) : (f p).IsHomogeneous 1 := by
    rw [hf']
    have ha : (L p).IsHomogeneous 1 := by
      simpa only [one_mul] using h.aeval (fun i => X (Sum.inl (β := σ) i) : σ → MvPolynomial (σ ⊕ σ) ℂ)
        (fun i => isHomogeneous_X ℂ _)
    have hb : (R (p-P p)).IsHomogeneous 1 := by
      simpa only [one_mul] using (h.sub (hp p)).aeval
        (fun i => X (Sum.inr (α := σ) i) : σ → MvPolynomial (σ ⊕ σ) ℂ) (fun _ => isHomogeneous_X ℂ _)
    exact ha.add hb
  refine ⟨φ,ψ,fun p => DFunLike.congr_fun hv p,?_,?_,?_⟩
  · intro n p h
    simpa only [one_mul] using h.aeval (fun i => f (X i)) (fun i => hu (isHomogeneous_X ℂ i))
  · rw [Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    have hφ : φ (F i) = L (F i) := by
      rw [show φ (F i) = f (F i) from glue_linear_action f (hf i)]
      rw [hf']
      rw [he,sub_self,map_zero,add_zero]
    change φ (F i) ∈ Ideal.span (X '' Set.range (Sum.inl : σ → σ ⊕ σ))
    rw [hφ]
    have hk := Ideal.mem_map_of_mem L (glue_span_ideal (glue_linear_span (hf i)))
    rw [Ideal.map_span,← Set.range_comp] at hk
    rw [← Set.range_comp]
    simpa only [L,Function.comp_def,aeval_X] using hk
  rw [Ideal.map_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩
  change ψ (X (.inl i)) ∈ Ideal.span (Set.range F)
  rw [show ψ (X (.inl i)) = P (X i) by simp [ψ]]
  exact glue_span_ideal (hs _)

end LocalPolynomialInterpolation

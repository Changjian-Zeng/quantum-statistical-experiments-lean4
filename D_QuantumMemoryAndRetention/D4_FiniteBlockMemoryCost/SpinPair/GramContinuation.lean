import GramComplement

noncomputable section
namespace GramContinuation
open Module Finset Submodule InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

variable {I D H E : Type} [Fintype I] [Fintype D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem adjoint_sum (K : D → H →L[ℂ] E)
    (h : ∀ x y, ∑ z, ⟪K z x,K z y⟫_ℂ = ⟪x,y⟫_ℂ) :
    ∑ z, (adjoint (K z)).comp (K z) = 1 := by
  apply ContinuousLinearMap.ext
  intro y
  refine ext_inner_left ℂ (fun x => ?_)
  simp only [_root_.sum_apply,ContinuousLinearMap.comp_apply,
    _root_.one_apply_eq_self,inner_sum,adjoint_inner_right,h]

theorem continue_gram [Nontrivial E] {k : ℕ} {u : I → H} {A : D → I → E}
    (g : ∀ i j, ∑ d, ⟪A d i,A d j⟫_ℂ = ⟪u i,u j⟫_ℂ)
    (b : ∀ d, finrank ℂ (span ℂ (Set.range (A d))) ≤ k) :
    ∃ K : D ⊕ Fin (finrank ℂ H) → H →L[ℂ] E,
      (∀ d i, K (Sum.inl d) (u i) = A d i) ∧
      (∀ j i, K (Sum.inr j) (u i) = 0) ∧
      (∀ z, finrank ℂ (LinearMap.range (K z).toLinearMap) ≤ max 1 k) ∧
      (∀ x y, ∑ z, ⟪K z x,K z y⟫_ℂ = ⟪x,y⟫_ℂ) ∧
      (∑ z, (adjoint (K z)).comp (K z) = 1) ∧
      ∀ i, ∑ z, rankOne ℂ (K z (u i)) (K z (u i)) = ∑ d, rankOne ℂ (A d i) (A d i) := by
  obtain ⟨S,mem,L,oncol,rng,ip⟩ := lift_gram g
  obtain ⟨v,hv⟩ := unit_direction (E := E)
  let K : D ⊕ Fin (finrank ℂ H) → H →L[ℂ] E := Sum.elim L (patch S v)
  have e (x y : H) : ∑ z, ⟪K z x,K z y⟫_ℂ = ⟪x,y⟫_ℂ := by
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·) (ip x y) (patch_inner S hv x y)).trans (projection_split S x y)
  refine ⟨K,oncol,(fun j i => patch_zero v j (mem i)),?_,e,adjoint_sum K e,?_⟩
  · rintro (d|j)
    · exact (Submodule.finrank_mono (rng d)).trans ((b d).trans (le_max_right _ _))
    · exact (patch_rank S v j).trans (le_max_left _ _)
  intro i
  simp [K,Fintype.sum_sum_type,oncol,patch_zero v _ (mem i)]

end GramContinuation

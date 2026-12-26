import GramLift

noncomputable section
namespace GramContinuation
open Module Finset Submodule InnerProductSpace
open scoped InnerProductSpace

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ H]

theorem projection_split (S : Submodule ℂ H) (x y : H) :
    ⟪S.starProjection x,S.starProjection y⟫_ℂ +
      ⟪Sᗮ.starProjection x,Sᗮ.starProjection y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [S.inner_starProjection_left_eq_right,Sᗮ.inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (S.starProjection_apply_mem y),
    starProjection_eq_self_iff.mpr (Sᗮ.starProjection_apply_mem y),← inner_add_right,
    starProjection_add_starProjection_orthogonal]

def patch (S : Submodule ℂ H) (v : E) (j : Fin (finrank ℂ H)) : H →L[ℂ] E :=
  (rankOne ℂ v (stdOrthonormalBasis ℂ H j)).comp Sᗮ.starProjection

theorem patch_zero {S : Submodule ℂ H} (v : E) (j : Fin (finrank ℂ H)) {x : H} (hx : x ∈ S) :
    patch S v j x = 0 := by
  have e := starProjection_add_starProjection_orthogonal (K := S) x
  rw [starProjection_eq_self_iff.mpr hx] at e
  have h : Sᗮ.starProjection x = 0 := add_left_cancel (e.trans (add_zero x).symm)
  rw [patch,ContinuousLinearMap.comp_apply,h,map_zero]

theorem patch_inner (S : Submodule ℂ H) {v : E} (hv : ⟪v,v⟫_ℂ = 1) (x y : H) :
    ∑ j, ⟪patch S v j x,patch S v j y⟫_ℂ = ⟪Sᗮ.starProjection x,Sᗮ.starProjection y⟫_ℂ := by
  refine Eq.trans ?_ ((stdOrthonormalBasis ℂ H).sum_inner_mul_inner (Sᗮ.starProjection x) (Sᗮ.starProjection y))
  refine sum_congr rfl fun j _ => ?_
  rw [patch,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,rankOne_apply,rankOne_apply,
    inner_smul_left,inner_smul_right,inner_conj_symm,hv,mul_one]

theorem patch_rank [FiniteDimensional ℂ E] (S : Submodule ℂ H) (v : E) (j : Fin (finrank ℂ H)) :
    finrank ℂ (LinearMap.range (patch S v j).toLinearMap) ≤ 1 := by
  let a : Unit → E := fun _ => v
  have l : LinearMap.range (patch S v j).toLinearMap ≤ span ℂ (Set.range a) := by
    rintro _ ⟨x,rfl⟩
    change patch S v j x ∈ span ℂ (Set.range a)
    rw [patch,ContinuousLinearMap.comp_apply,rankOne_apply]
    exact Submodule.smul_mem _ _ (subset_span ⟨(),rfl⟩)
  exact (Submodule.finrank_mono l).trans ((finrank_range_le_card a).trans (by simp))

theorem unit_direction [Nontrivial E] [FiniteDimensional ℂ E] : ∃ v : E, ⟪v,v⟫_ℂ = 1 := by
  let i : Fin (finrank ℂ E) := ⟨0,Module.finrank_pos⟩
  let b := stdOrthonormalBasis ℂ E
  exact ⟨b i,by simp⟩

end GramContinuation

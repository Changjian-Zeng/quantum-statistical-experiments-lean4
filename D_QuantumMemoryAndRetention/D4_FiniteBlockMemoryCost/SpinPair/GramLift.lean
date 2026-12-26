import Tables

noncomputable section
namespace GramContinuation
open Finset Module Submodule
open scoped InnerProductSpace

variable {I D H E : Type} [Fintype I] [Fintype D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {u : I → H} {A : D → I → E}

def synth (u : I → H) : (I → ℂ) →ₗ[ℂ] H where
  toFun c := ∑ i, c i • u i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' r x := by simp [mul_smul,smul_sum]

theorem synth_single [DecidableEq I] (u : I → H) (i : I) :
    synth u (fun j => if i=j then 1 else 0) = u i := by
  simp [synth,ite_smul]

theorem synth_inner (g : ∀ i j, ∑ d, ⟪A d i,A d j⟫_ℂ = ⟪u i,u j⟫_ℂ)
    (x y : I → ℂ) :
    ∑ d, ⟪synth (A d) x,synth (A d) y⟫_ℂ = ⟪synth u x,synth u y⟫_ℂ := by
  simp only [synth,LinearMap.coe_mk,AddHom.coe_mk,sum_inner,inner_sum,inner_smul_left,
    inner_smul_right]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,sum_comm]
  simp only [← mul_sum,g]

theorem synth_kernel (g : ∀ i j, ∑ d, ⟪A d i,A d j⟫_ℂ = ⟪u i,u j⟫_ℂ)
    {x : I → ℂ} (h : synth u x = 0) (d : D) : synth (A d) x = 0 := by
  have eq : ∑ j, ‖synth (A j) x‖^2 = 0 := by
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ),← map_sum,synth_inner g,h,inner_zero_left,map_zero]
  have v := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖synth (A j) x‖)).mp eq d (mem_univ _)
  simpa using v

theorem same_vector (g : ∀ i j, ∑ d, ⟪A d i,A d j⟫_ℂ = ⟪u i,u j⟫_ℂ)
    {x y : I → ℂ} (h : synth u x = synth u y) (d : D) :
    synth (A d) x = synth (A d) y := by
  have h' : synth u (x-y) = 0 := by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans (synth_kernel g h' d))

variable [FiniteDimensional ℂ H]

omit [FiniteDimensional ℂ H] in
theorem sections (u : I → H) :
    ∃ c : H →ₗ[ℂ] (I → ℂ), ∀ x, synth u (c x) = (synth u).range.starProjection x := by
  obtain ⟨s,h⟩ := LinearMap.exists_rightInverse_of_surjective
    (synth u).rangeRestrict (LinearMap.range_rangeRestrict _)
  refine ⟨s.comp (synth u).range.orthogonalProjectionOnto.toLinearMap, fun x => ?_⟩
  have eq := LinearMap.congr_fun h ((synth u).range.orthogonalProjectionOnto x)
  exact congrArg Subtype.val eq

theorem lift_gram (g : ∀ i j, ∑ d, ⟪A d i,A d j⟫_ℂ = ⟪u i,u j⟫_ℂ) :
    ∃ S : Submodule ℂ H, (∀ i, u i ∈ S) ∧ ∃ L : D → H →L[ℂ] E,
      (∀ d i, L d (u i) = A d i) ∧
      (∀ d, LinearMap.range (L d).toLinearMap ≤ span ℂ (Set.range (A d))) ∧
      ∀ x y, ∑ d, ⟪L d x,L d y⟫_ℂ = ⟪S.starProjection x,S.starProjection y⟫_ℂ := by
  classical
  obtain ⟨c,hc⟩ := sections u
  have mem (i : I) : u i ∈ (synth u).range := ⟨_,synth_single u i⟩
  let L := fun d => LinearMap.toContinuousLinearMap ((synth (A d)).comp c)
  refine ⟨(synth u).range,mem,L,?_,?_,?_⟩
  · intro d i
    have h := (hc (u i)).trans (starProjection_eq_self_iff.mpr (mem i))
    exact (same_vector g (h.trans (synth_single u i).symm) d).trans (synth_single (A d) i)
  · rintro d _ ⟨x,rfl⟩
    change (∑ i, c x i • A d i) ∈ span ℂ (Set.range (A d))
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (subset_span (Set.mem_range_self i))
  · intro x y
    rw [← hc,← hc]
    exact synth_inner g _ _

end GramContinuation

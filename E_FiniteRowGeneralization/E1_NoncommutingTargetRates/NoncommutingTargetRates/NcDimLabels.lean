import NcDimBasis

namespace NoncommutingTargetRates
open Finset Matrix
variable {m g : ℕ} {D I O : Type} [DecidableEq D]

variable [Fintype D]

theorem dim_fiber (a : D) (S : Finset (Fin m)) (V : Finset (Fin m → Letter D)) :
    (V.filter (fun w => dimSupport w = S)).card ≤ (Fintype.card D ^ 4) ^ S.card := by
  let p : Letter D → SlotPair D := Sum.elim (fun _ => ((a,a),(a,a))) id
  let F : (Fin m → Letter D) → (↥S → SlotPair D) := fun w j => p (w j)
  have hh : Set.InjOn F ↑(V.filter (fun w => dimSupport w = S)) := by
    intro u hu v hv he
    have h₁ := (mem_filter.mp hu).2
    have h₂ := (mem_filter.mp hv).2
    funext j
    by_cases hj : j ∈ S
    · have ha : u j ≠ .inl () := mem_dimSupport.mp (h₁.symm ▸ hj)
      have hb : v j ≠ .inl () := mem_dimSupport.mp (h₂.symm ▸ hj)
      have hc : p (u j) = p (v j) := congrFun he ⟨j,hj⟩
      cases hu' : u j with
      | inl x => cases x; exact (ha hu').elim
      | inr x =>
        cases hv' : v j with
        | inl y => cases y; exact (hb hv').elim
        | inr y =>
          rw [hu',hv'] at hc
          exact congrArg Sum.inr (show x = y from hc)
    have ha : u j = .inl () := by
      by_contra h
      exact hj (h₁ ▸ mem_dimSupport.mpr h)
    have hb : v j = .inl () := by
      by_contra h
      exact hj (h₂ ▸ mem_dimSupport.mpr h)
    exact ha.trans hb.symm
  have h := card_le_card_of_injOn F (t := univ) (fun _ _ => mem_univ _) hh
  rw [card_univ,Fintype.card_fun,Fintype.card_coe] at h
  have he : Fintype.card (SlotPair D) = (Fintype.card D)^4 := by
    simp only [SlotPair,Fintype.card_prod]
    ring
  rwa [he] at h

theorem dim_labels (a : D) (m g : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    (∑ w : Fin m → Letter D, if (dimSupport w).card ≤ g then
          M^(dimSupport w).card else 0) ≤
      DimSeries m g ((Fintype.card D:ℝ)^4 * M) := by
  let V := (univ : Finset (Fin m → Letter D)).filter (fun w => (dimSupport w).card ≤ g)
  have h : ∀ w ∈ V, dimSupport w ∈ smallSets m g :=
    fun _ hw => mem_smallSets.mpr (mem_filter.mp hw).2
  rw [← sum_filter,← dim_sets,← sum_fiberwise_of_maps_to h]
  refine sum_le_sum fun S hs => ?_
  calc
    _ = ∑ _ ∈ V.filter (fun w => dimSupport w = S), M^S.card :=
      sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hM _)
      exact_mod_cast dim_fiber a S V

end NoncommutingTargetRates

import AnchorCharacterLimit
import AnchorPull

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1200000

variable {A : Type*} [CommRing A] [Algebra ℝ A] {ν : A →ₐ[ℝ] ℝ}
    {S : Set A} {K : Set ν.toLinearMap.ker} {e w : ν.toLinearMap.ker}
    {u : ℝ → A} {x y z : A} {t r : ℝ}

theorem compact_cuts (b : OrderBase K e) (W : ℝ → ν.toLinearMap.ker)
    (h : ∀ a < t, ∃ ℓ : ν.toLinearMap.ker →ₗ[ℝ] ℝ, ℓ e = 1 ∧
      (∀ v ∈ K, 0 ≤ ℓ v) ∧ (∀ a v, ℓ (act ν a v) = ℓ (act ν a e) * ℓ v) ∧
      ∀ s ≤ a, ℓ (W s) ≤ 0) :
    ∃ ℓ : ν.toLinearMap.ker →ₗ[ℝ] ℝ, ℓ e = 1 ∧
      (∀ v ∈ K, 0 ≤ ℓ v) ∧ (∀ a v, ℓ (act ν a v) = ℓ (act ν a e) * ℓ v) ∧
      ∀ s < t, ℓ (W s) ≤ 0 := by
  let F (s : Set.Iio t) := {g : ν.toLinearMap.ker → ℝ |
    (∀ a v, g (act ν a v) = g (act ν a e) * g v) ∧ g (W s.val) ≤ 0}
  have cl (s : Set.Iio t) : IsClosed (F s) := by
    simp only [F,Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter ?_ (isClosed_le (continuous_apply _) continuous_const)
    exact isClosed_iInter fun a => isClosed_iInter fun v =>
      isClosed_eq (continuous_apply (act ν a v))
        ((continuous_apply (act ν a e)).mul (continuous_apply v))
  have fip (J : Finset (Set.Iio t)) : (anchorStates K e ∩ ⋂ j ∈ J, F j).Nonempty := by
    rcases J.eq_empty_or_nonempty with rfl|ne
    · obtain ⟨g,hg⟩ := state_nonempty b
      exact ⟨g,hg,mem_iInter₂.mpr fun _ hj => (Finset.notMem_empty _ hj).elim⟩
    obtain ⟨a,_,top⟩ := Finset.exists_max_image J (fun j => j.val) ne
    obtain ⟨ℓ,p,k,d,f⟩ := h a.val a.property
    refine ⟨ℓ,⟨map_add ℓ,fun r v => map_smul ℓ r v,k,p⟩,?_⟩
    exact mem_iInter₂.mpr fun j hj => ⟨d,f j.val (top j hj)⟩
  obtain ⟨g,hg,all⟩ := (state_compact b).inter_iInter_nonempty F cl fip
  obtain ⟨a,ha⟩ := exists_lt t
  exact ⟨stateForm g hg,hg.2.2.2,hg.2.2.1,(mem_iInter.mp all ⟨a,ha⟩).1,
    fun s hs => (mem_iInter.mp all ⟨s,hs⟩).2⟩

end AnchorRates
#print axioms AnchorRates.compact_cuts
import QuantumCommon.CenterRestriction
import QuantumCommon.SignedLinearCore

namespace QuantumCommon
open CatalystCenterPetz Matrix BlockDiagMemory
open scoped ComplexOrder

noncomputable def triCatalyst (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if i = 0 then thinFlag true else if i = 1 then thinFlag false
  else (1/2 : ℂ) • vecProj (fun _ => 1)

theorem tri_valid : IsValidExperiment triCatalyst := by
  apply (center_valid_iff _).mpr
  intro i
  unfold triCatalyst
  split
  · exact thin_flag_valid true
  split
  · exact thin_flag_valid false
  refine ⟨(vecProj_posSemidef _).smul (show (0:ℂ) ≤ 1/2 by simp),?_⟩
  norm_num [Matrix.trace,Fin.sum_univ_two,vecProj,vecMulVec_apply]

theorem tri_bridge : CoupledRows triCatalyst 0 1 := by
  refine ⟨triCatalyst 2,StarGen.gen 2,?_⟩
  intro hh
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) hh
  norm_num [triCatalyst,thinFlag,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.single_apply,vecProj,vecMulVec_apply] at h

theorem tri_endpoints : triCatalyst 0 * triCatalyst 1 = 0 ∧
    triCatalyst 1 * triCatalyst 0 = 0 := by
  simp [triCatalyst,thinFlag]

theorem tri_no_bridge {m : ℕ} (hm : m ≤ 2) (f : Fin m → Fin 3)
    {p q : Fin m} (hp : f p = 0) (hq : f q = 1) :
    ¬ CoupledRows (triCatalyst ∘ f) p q := by
  have ne : p ≠ q := fun h => by simp [h,hq] at hp
  have hk : IsValidExperiment (triCatalyst ∘ f) := fun i => tri_valid (f i)
  obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp (by decide : 0 < 2) (triCatalyst ∘ f)
  have hc : ∀ t, (triCatalyst ∘ f) p * (triCatalyst ∘ f) t =
      (triCatalyst ∘ f) t * (triCatalyst ∘ f) p := by
    intro t
    rcases (show t = p ∨ t = q by omega) with rfl|rfl
    · rfl
    · simp only [Function.comp_apply,hp,hq,tri_endpoints.1,tri_endpoints.2]
  rw [← coactive_iff_coupled hk D,commuting_coactive_iff hk D p q hc]
  simp only [Function.comp_apply,hp,hq,tri_endpoints.1,ne_eq,not_true_eq_false,not_false_eq_true]

theorem tri_restrictions :
    RestrictionPass (probeSource 0 1) (probeTarget 0) triCatalyst 2 := by
  intro m hm f _
  have hk : IsValidExperiment (triCatalyst ∘ f) := fun i => tri_valid (f i)
  apply (pointwise_catalyst_iff (X := probeSource 0 1 ∘ f) (Y := probeTarget 0 ∘ f)
    (by decide) (by decide) (fun i => probe_source_valid _ _ (f i))
    (fun _ _ => by simp only [Function.comp_apply,probeSource,full_flag_top])
    (fun i => probe_target_valid _ (f i)) hk).mpr
  intro p q e
  refine ⟨?_,by simp only [Function.comp_apply,probeTarget,full_flag_top]⟩
  have aux (s t : Fin m) (he : CoupledRows (triCatalyst ∘ f) s t)
      (hs : f s = 0) (ht : f t ≠ 0)
      (eq : probeSource 0 1 (f s) = probeSource 0 1 (f t)) : False := by
    by_cases hh : f t = 1
    · exact tri_no_bridge hm f hs hh he
    exact full_flag_ne (by simpa [probeSource,hs,ht,hh] using eq)
  intro eq
  by_cases hp : f p = 0
  · by_cases hq : f q = 0
    · simp only [Function.comp_apply,hp,hq]
    exact (aux p q e hp hq eq).elim
  by_cases hq : f q = 0
  · obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp (by decide : 0 < 2) (triCatalyst ∘ f)
    obtain ⟨t,h1,h2⟩ := (coactive_iff_coupled hk D p q).mpr e
    exact (aux q p ((coactive_iff_coupled hk D q p).mp ⟨t,h2,h1⟩) hq hp eq.symm).elim
  simp [probeTarget,hp,hq]

theorem tri_catalytic_zero :
    catalyticAsymptoticRate (probeSource 0 1) (probeTarget 0) triCatalyst = 0 := by
  apply le_antisymm _ bot_le
  exact le_of_not_gt fun h =>
    (probe_coupled (by decide) tri_valid (by decide : (0 : Fin 3) ≠ 1)).mp h tri_bridge

end QuantumCommon

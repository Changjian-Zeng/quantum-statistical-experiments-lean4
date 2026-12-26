import QuantumCommon.CenterFinite

/-! The finite word test via repeated sums of subspaces. -/
namespace QuantumCommon
open Matrix CatalystCenterPetz
variable {h a b d : ℕ} {K : Experiment h d} {X : Experiment h a} {Y : Experiment h b}

noncomputable def orbitStage (K : Experiment h d) (j : Fin h) :
    ℕ → Submodule ℂ (Fin d → ℂ)
  | 0 => LinearMap.range (K j).mulVecLin
  | n+1 => let U := orbitStage K j n
           U ⊔ ⨆ t, Submodule.map (K t).mulVecLin U

theorem orbit_stage_eq (K : Experiment h d) (j : Fin h) (n : ℕ) :
    orbitStage K j n = centerWordSpace K j n := by
  induction n with
  | zero =>
    refine le_antisymm (center_word_range K j 0) (Submodule.span_le.mpr ?_)
    rintro _ ⟨w,hw,u,rfl⟩
    have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    exact ⟨u,by simp [he]⟩
  | succ n ih =>
    rw [orbitStage,ih]
    refine le_antisymm (sup_le (center_word_mono K j n) (iSup_le ?_)) (Submodule.span_le.mpr ?_)
    · intro t
      rintro _ ⟨v,hv,rfl⟩
      exact center_word_step t hv
    · rintro _ ⟨w,hw,u,rfl⟩
      cases w with
      | nil =>
        apply Submodule.mem_sup_left
        exact Submodule.subset_span ⟨[],Nat.zero_le _,u,rfl⟩
      | cons t w =>
        apply Submodule.mem_sup_right
        apply Submodule.mem_iSup_of_mem t
        exact ⟨_,Submodule.subset_span ⟨w,by simpa using hw,u,rfl⟩,by
          simp only [List.map_cons,List.prod_cons,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,Matrix.mul_assoc]⟩

theorem short_link_orbit (K : Experiment h d) (i j : Fin h) :
    ShortLink K i j ↔ ¬ orbitStage K j (d + 1 - ((K i).rank + (K j).rank)) ≤
      LinearMap.ker (K i).mulVecLin := by
  rw [orbit_stage_eq]
  constructor
  · rintro ⟨w,hw,hne⟩ hle
    apply hne
    apply Matrix.ext_of_mulVec_single
    intro t
    rw [Matrix.zero_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact hle (Submodule.subset_span ⟨w,hw,_,rfl⟩)
  · intro hn
    by_contra h
    unfold ShortLink at h
    push Not at h
    exact hn (center_word_kernel h)

theorem fixed_orbit_criterion (hb : 0 < b) (hd : 0 < d)
    (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hy : IsValidExperiment Y) (hk : IsValidExperiment K) :
    0 < catalyticAsymptoticRate X Y K ↔
      ∀ i j, ¬ orbitStage K j (d + 1 - ((K i).rank + (K j).rank)) ≤
        LinearMap.ker (K i).mulVecLin → 0 < subsetAsymptoticRate {i,j} X Y := by
  simp only [fixed_positive_iff_short_pairs hb hd hx he hy hk,short_link_orbit]

end QuantumCommon

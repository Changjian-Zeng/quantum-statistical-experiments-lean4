import QuantumCommon.SignedCommon
import QuantumCommon.Sufficient

/-! For faithful sources with distinct rows, fixed-catalyst positivity is a condition
on the target supports along the connected components of the active sets. -/
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
variable {h a b d : ℕ} {P : Experiment h a} {Q : Experiment h b} {K : Experiment h d}

theorem active_positive_common (hb : 0 < b) (hx : IsValidExperiment P)
    (hy : IsValidExperiment Q) (T : Finset (Fin h))
    (he : ∀ i ∈ T, ∀ j ∈ T, P i = P j → Q i = Q j)
    (hc : ∀ i ∈ T, ∀ j ∈ T,
      LinearMap.range (Q i).mulVecLin = LinearMap.range (Q j).mulVecLin) :
    0 < subsetAsymptoticRate T P Q := by
  let _ : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have ht : SupportTests (fun i : ↥T => P i) (fun i : ↥T => Q i) :=
    tests_of_common_range (fun i => (center_valid_iff Q).mp hy i)
      (fun i j => he i i.property j j.property) (fun i j => hc i i.property j j.property)
  obtain ⟨n,hn,hn'⟩ := prepare_of_tests (X := fun i : ↥T => P i) (Y := fun i : ↥T => Q i)
    (fun i => (center_valid_iff P).mp hx i) (fun i => (center_valid_iff Q).mp hy i) ht
  refine (active_positive_one hx hy T).mpr ⟨n,hn,?_⟩
  exact (plain_one_iff (fun i : ↥T => P i) (fun i : ↥T => Q i) n).mpr hn'

/-- Sufficiency only needs consistency of equal source rows within each active set. -/
theorem fixed_positive_of_coactive (hb : 0 < b) (hx : IsValidExperiment P)
    (hy : IsValidExperiment Q) (hk : IsValidExperiment K) (D : MinimalCatalystCentralDecomp K)
    (he : ∀ i j, Coactive D i j → P i = P j → Q i = Q j)
    (hc : ∀ i j, Coactive D i j →
      LinearMap.range (Q i).mulVecLin = LinearMap.range (Q j).mulVecLin) :
    0 < catalyticAsymptoticRate P Q K := by
  apply fixed_positive_of_active hb hx hy hk D
  intro t
  exact active_positive_common hb hx hy _
    (fun i hi j hj => he i j ⟨t,hi,hj⟩) (fun i hi j hj => hc i j ⟨t,hi,hj⟩)

theorem fixed_positive_iff_coactive (hb : 0 < b) (hx : IsFaithfulExperiment P)
    (hi : Function.Injective P) (hy : IsValidExperiment Q) (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) :
    0 < catalyticAsymptoticRate P Q K ↔
    ∀ i j, Coactive D i j →
      LinearMap.range (Q i).mulVecLin = LinearMap.range (Q j).mulVecLin := by
  refine ⟨fun hr i j e => fixed_chain_range hb hx hi hy hk D hr (.rel i j e), ?_⟩
  exact fixed_positive_of_coactive hb hx.isValid hy hk D (fun _ _ _ h => congrArg Q (hi h))

theorem fixed_positive_iff_chain (hb : 0 < b) (hx : IsFaithfulExperiment P)
    (hi : Function.Injective P) (hy : IsValidExperiment Q) (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) :
    0 < catalyticAsymptoticRate P Q K ↔
    ∀ i j, Relation.EqvGen (Coactive D) i j →
      LinearMap.range (Q i).mulVecLin = LinearMap.range (Q j).mulVecLin := by
  refine ⟨fun hr _ _ e => fixed_chain_range hb hx hi hy hk D hr e, fun hc => ?_⟩
  exact (fixed_positive_iff_coactive hb hx hi hy hk D).mpr (fun i j e => hc i j (.rel i j e))

theorem fixed_chain_entry (hb : 0 < b) (hd : 0 < d) (hx : IsFaithfulExperiment P)
    (hi : Function.Injective P) (hy : IsValidExperiment Q) (hk : IsValidExperiment K) :
    ∃ D : MinimalCatalystCentralDecomp K, (0 < catalyticAsymptoticRate P Q K ↔
      ∀ i j, Relation.EqvGen (Coactive D) i j →
        LinearMap.range (Q i).mulVecLin = LinearMap.range (Q j).mulVecLin) := by
  obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp hd K
  exact ⟨D,fixed_positive_iff_chain hb hx hi hy hk D⟩

end QuantumCommon

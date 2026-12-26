import QuantumCommon.AltHellyPad
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace QuantumCommon
open Set

variable {E J : Type} {f : J → E → ℝ} {K : Set E}

/-- All simultaneous lower thresholds attained on a compact set form a closed set. -/
theorem lower_thresholds_closed [TopologicalSpace E] (hc : IsCompact K)
    (hf : ∀ j, Continuous (f j)) :
    IsClosed {r : ℝ | ∃ x ∈ K, ∀ j, r ≤ f j x} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let A := {p : ℝ × K | ∀ j, p.1 ≤ f j p.2.val}
  have ha : IsClosed A := by
    unfold A
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun j =>
      isClosed_le continuous_fst ((hf j).comp (continuous_subtype_val.comp continuous_snd))
  have he : {r : ℝ | ∃ x ∈ K, ∀ j, r ≤ f j x} = Prod.fst '' A := by
    ext r
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨(r,⟨x,hx⟩),h,rfl⟩
    · rintro ⟨⟨r,⟨x,hx⟩⟩,h,rfl⟩
      exact ⟨x,hx,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ ha

/-- The dual thresholds remain closed even with a fixed limit on the number of directions. -/
theorem upper_thresholds_closed [TopologicalSpace J] [CompactSpace J] (n : ℕ)
    (K : Set E) (hj : ∀ x, Continuous fun j => f j x) :
    IsClosed {r : ℝ | ∃ (q : Fin n → J) (v : Fin n → ℝ), (∀ i, 0 ≤ v i) ∧
      (∑ i, v i) = 1 ∧ ∀ x ∈ K, (∑ i, v i * f (q i) x) ≤ r} := by
  let D := {v : Fin n → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}
  have hd : IsCompact D := by
    refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · unfold D
      simp_rw [Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le continuous_const
        (continuous_apply i)).inter (isClosed_eq
          (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    · intro v hv
      refine ⟨hv.1, fun i => ?_⟩
      exact (Finset.single_le_sum (f := v) (fun j _ => hv.1 j)
        (Finset.mem_univ i)).trans_eq hv.2
  let : CompactSpace D := isCompact_iff_compactSpace.mp hd
  let A := {p : ℝ × (Fin n → J) × D | ∀ x ∈ K, (∑ i, p.2.2.val i * f (p.2.1 i) x) ≤ p.1}
  have ha : IsClosed A := by
    unfold A
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (continuous_finsetSum _ fun i _ => ?_) continuous_fst
    exact ((continuous_apply i).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).mul
      ((hj x).comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
  have he : {r : ℝ | ∃ (q : Fin n → J) (v : Fin n → ℝ), (∀ i, 0 ≤ v i) ∧
      (∑ i, v i) = 1 ∧ ∀ x ∈ K, (∑ i, v i * f (q i) x) ≤ r} = Prod.fst '' A := by
    ext r
    constructor
    · rintro ⟨q,v,hv,hs,h⟩
      exact ⟨(r,q,⟨v,hv,hs⟩),h,rfl⟩
    · rintro ⟨⟨r,q,⟨v,hv,hs⟩⟩,h,rfl⟩
      exact ⟨q,v,hv,hs,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ ha

end QuantumCommon

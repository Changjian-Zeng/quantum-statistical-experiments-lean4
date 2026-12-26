import QuantumSynergy.GramLift
import QuantumSynergy.RatPath
import QuantumSynergy.Reduction
import QuantumSynergy.Tables

namespace QuantumSynergy
open MultiHypCatalysis Matrix
open scoped ENNReal

variable {s d e : ℕ}

/-- A rational representation on four times the original ambient dimension. -/
theorem rational_model (hs : 1 ≤ s) (g : Fin s → SOGroup 6 ℚ) (T : SOGroup 6 ℚ) :
    ∃ L : Experiment 6 (4*(144*s+10)),
      Represents L (sixBlockExp hs (fun i => SOGroup.ratToReal (g i)) (SOGroup.ratToReal T)) := by
  obtain ⟨W,hw,eq⟩ := rational_frame _ (isPD_sixBlockGram hs _ _) (rational_six g T)
  refine ⟨_, ?_, block_language hs _ _ W (by omega) eq⟩
  apply rect_rational W _ _ hw (rational_six_proj s)
  intro i
  exact ⟨1 / (blockDim s i : ℚ), by push_cast; rfl⟩

theorem rational_partner (hs : 1 ≤ s) (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ)
    (mem : T ∈ Subgroup.closure (Set.range g)) (L : Experiment 6 d)
    (lang : SameWords L (sixBlockExp hs g T)) :
    ∃ (j : ℕ) (J : Experiment 6 j),
      RatExp J ∧ IsPairwiseNonOrthogonal J ∧ HasSpanningWord J ∧
      HasSpanningWord (expTensor (trivialOneDimExp 6) J) ∧
      ¬ HasSpanningWord (expTensor L J) := by
  obtain ⟨n,c,onto,_,span,base,miss⟩ := separating_path_of_mem hs g mem
  obtain ⟨J,rj,hj,e⟩ := rational_path n c onto
  have idlang : SameWords (trivialOneDimExp 6) (trivialOneDimExp 6) := fun _ => Iff.rfl
  exact ⟨_,J,rj,hj,(same_span e).mpr span,(same_span (same_tensor idlang e)).mpr base,
    fun w => miss ((same_span (same_tensor lang e)).mp w)⟩

theorem universal_transfer {K : Experiment 6 e} {L : Experiment 6 d}
    (rep : Represents L K) (same : UniversalAuxActiveSubsetEquiv K) :
    Future Eq L := by
  intro j J hj valid a b hb X hx he inj Y hy
  refine future_of_subsets L rep.2.1 ?_ J hj valid hb X hx he inj Y hy
  intro m M S
  have e : SameWords M M := fun _ => Iff.rfl
  exact (same_subset (same_tensor rep.2.2 e) S).trans (same m M S)

theorem inert_transfer (hs : 1 ≤ s) (g : Fin s → WordPair) (w : WordPair)
    (L : Experiment 6 d) (rep : Represents L (catalystOfF2ProdWord hs g w)) :
    CommonEquality L ∧ CommonEquality (trivialOneDimExp 6) := by
  have old := (six_hyp_universal_catalysis_undecidability_reduction hs g).1 w
  exact ⟨(semantic_iff (by decide) _ rep.2.1).mpr ((same_span rep.2.2).mpr old.2.2.2),
    (alone_inert hs g w).2⟩

end QuantumSynergy

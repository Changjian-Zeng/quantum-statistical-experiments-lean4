import QuantumSynergy.Operational
import MultiHypCatalysis.SixHypUndecidability

/-! Inclusion of the attainable letter sets reverses the order of fixed
catalytic rates. A connecting word can introduce extra letters, so the
transfer uses the full set of letters in the word actually constructed. -/
namespace QuantumSynergy
open CatalystCenterPetz

private theorem cover_blocks {h d e : ℕ}
    (K : Experiment h d) (J : Experiment h e)
    (hk : IsValidExperiment K) (hj : IsValidExperiment J)
    (sub : ∀ S, MultiHypCatalysis.HasSubsetSpanningWord K S →
      MultiHypCatalysis.HasSubsetSpanningWord J S)
    (D : MinimalCatalystCentralDecomp K) (E : MinimalCatalystCentralDecomp J)
    (t : Fin D.m) : ∃ u : Fin E.m, D.activeSet t ⊆ E.activeSet u := by
  obtain ⟨w,seen,live⟩ := block_walk K hk D t (D.activeSet t) (Finset.Subset.refl _)
  have witness : MultiHypCatalysis.HasSubsetSpanningWord K w.toFinset :=
    ⟨w,fun _ hi => List.mem_toFinset.mpr hi,fun _ hi => List.mem_toFinset.mp hi,
      fun hz => live (by rw [hz,Matrix.mul_zero])⟩
  obtain ⟨v,_,all,nz⟩ := sub _ witness
  obtain ⟨u,hit⟩ := word_in_block J hj E.toCentralDecomp v nz
  exact ⟨u,fun i hi => hit i (all i (List.mem_toFinset.mpr (seen i hi)))⟩

private theorem faithful_reverse {h a b d e : ℕ} (hb : 0 < b)
    (X : Experiment h a) (hx : IsFaithfulExperiment X) (inj : Function.Injective X)
    (Y : Experiment h b) (hy : IsValidExperiment Y)
    (K : Experiment h d) (J : Experiment h e) (hd : 0 < d) (hd' : 0 < e)
    (hk : IsValidExperiment K) (hj : IsValidExperiment J)
    (sub : ∀ S, MultiHypCatalysis.HasSubsetSpanningWord K S →
      MultiHypCatalysis.HasSubsetSpanningWord J S) :
    catalyticAsymptoticRate X Y J ≤ catalyticAsymptoticRate X Y K := by
  obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp hd K
  obtain ⟨E⟩ := exists_minimalCatalystCentralDecomp hd' J
  rw [catalyst_center_rate_decomposition hb X hx inj Y hy J hj E,
    catalyst_center_rate_decomposition hb X hx inj Y hy K hk D]
  apply le_iInf
  intro t
  obtain ⟨u,hu⟩ := cover_blocks K J hk hj sub D E t
  exact (iInf_le (fun i => subsetAsymptoticRate (E.activeSet i) X Y) u).trans
    (subsetAsymptoticRate_antitone hu X Y)

theorem subset_transfer {a b d e : ℕ} (hb : 0 < b)
    (X : Experiment 6 a) (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (inj : Function.Injective X) (Y : Experiment 6 b) (hy : IsValidExperiment Y)
    (K : Experiment 6 d) (J : Experiment 6 e) (hd : 0 < d) (hd' : 0 < e)
    (hk : IsValidExperiment K) (hj : IsValidExperiment J)
    (same : ∀ S, MultiHypCatalysis.HasSubsetSpanningWord K S ↔
      MultiHypCatalysis.HasSubsetSpanningWord J S) :
    catalyticAsymptoticRate X Y K = catalyticAsymptoticRate X Y J := by
  obtain ⟨r,Z,hz,xz,zx⟩ := compress_shared (by decide) hx he
  have iz : Function.Injective Z :=
    fun {i j} eq => inj ((source_equality_iff xz zx i j).mpr eq)
  rw [le_antisymm (fixed_rate_precompose zx Y K) (fixed_rate_precompose xz Y K),
    le_antisymm (fixed_rate_precompose zx Y J) (fixed_rate_precompose xz Y J)]
  exact le_antisymm
    (faithful_reverse hb Z hz iz Y hy J K hd' hd hj hk fun S => (same S).mpr)
    (faithful_reverse hb Z hz iz Y hy K J hd hd' hk hj fun S => (same S).mp)

end QuantumSynergy

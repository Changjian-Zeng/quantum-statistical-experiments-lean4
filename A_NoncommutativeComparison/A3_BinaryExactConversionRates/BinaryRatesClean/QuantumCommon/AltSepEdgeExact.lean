import QuantumCommon.AltSepEdgeGrid

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set
open scoped ComplexOrder

set_option maxHeartbeats 1000000

def altEdgeLeft : AltInterval := ⟨-1, by constructor <;> norm_num⟩

/-- The logarithmic test and the right endpoint can both be present. -/
theorem altEdge_part_gap (T : Finset AltInterval) (ht : altEdgeLeft ∉ T)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℚ, 1 < (c : ℝ) ∧ (c : ℝ) < 2 ∧ 2 - δ < (c : ℝ) ∧
      AltPart altEdgeSource altEdgeTarget c T 0 altEdgeChoi ∧
      ¬ ∃ Ψ, WinMeets altEdgeSource altEdgeTarget Ψ c := by
  let S := (fun s : AltInterval => s.val) '' (T : Set AltInterval)
  have hs : S ⊆ Ioi (-1) := by
    rintro _ ⟨s,hs,rfl⟩
    refine lt_of_le_of_ne s.property.1 ?_
    intro he
    have h : altEdgeLeft = s := Subtype.ext he
    exact ht (h.symm ▸ hs)
  obtain ⟨c,hc,hc',hd,hh⟩ := altEdge_rational_gap
    ((T.finite_toSet.image _).isCompact) hs hδ
  refine ⟨c,hc,hc',hd,⟨altEdgeChoi_mem,fun s hs => ?_⟩,?_⟩
  · rw [zero_smul, sub_zero]
    exact (altEdge_path_psd (s := s.val) (zero_lt_one.trans hc) altEdgeChannel).mpr
      (hh _ (mem_image_of_mem _ hs)).le
  · rw [altEdge_threshold]
    exact hc'.not_ge

/-- A finite set of exponents decides all scales exactly if and only if
    it contains the left endpoint. -/
theorem altEdge_part_iff (T : Finset AltInterval) :
    (∀ c : ℝ, 1 ≤ c → ((∃ C, AltPart altEdgeSource altEdgeTarget c T 0 C) ↔
      ∃ Ψ, WinMeets altEdgeSource altEdgeTarget Ψ c)) ↔ altEdgeLeft ∈ T := by
  constructor
  · intro h
    by_contra ht
    obtain ⟨c,hc,_,_,hp,hn⟩ := altEdge_part_gap T ht one_pos
    exact hn ((h c hc.le).mp ⟨_,hp⟩)
  · intro ht c hc
    constructor
    · rintro ⟨C,hC,h⟩
      obtain ⟨Ψ,rfl,_,_⟩ := winSDP_iff.mp hC
      have he := h altEdgeLeft ht
      rw [zero_smul, sub_zero] at he
      have hp := zero_lt_one.trans_le hc
      have h₁ := (altEdge_path_psd (s := -1) hp Ψ).mp he
      rw [altEdgeGap_endpoint hp] at h₁
      exact (altEdge_threshold c).mpr (by linarith only [h₁])
    · rintro ⟨Ψ,h⟩
      have hC := (altLevel_channel (altEdgePair_state 0).1 (altEdgeTarget_state 0).1
        _ _ hc Ψ).mpr h
      exact ⟨_,hC.1, fun s _ => hC.2 s⟩

theorem altEdge_dim : altDim altEdgeSource.W altEdgeTarget.W = 1 := by
  change altDim Unit Unit = 1
  simp [altDim]

/-- Both the critical scale and its dimension-bounded test family are unique. -/
theorem altEdge_critical_unique (p : ℝ) (T : Finset AltInterval) (hp : 1 ≤ p)
    (hcard : T.card ≤ altDim altEdgeSource.W altEdgeTarget.W)
    (h : ∀ c : ℝ, 1 ≤ c →
      ((∃ Ψ, WinMeets altEdgeSource altEdgeTarget Ψ c) ↔ p ≤ c) ∧
      ((∃ C, AltPart altEdgeSource altEdgeTarget c T 0 C) ↔ p ≤ c)) :
    p = 2 ∧ T = {altEdgeLeft} := by
  have ht := (altEdge_part_iff T).mp fun c hc => (h c hc).2.trans (h c hc).1.symm
  have hp' := (h 2 (by norm_num)).1.mp ((altEdge_threshold 2).mpr le_rfl)
  have hp'' := (altEdge_threshold p).mp ((h p hp).1.mpr le_rfl)
  rw [altEdge_dim] at hcard
  refine ⟨le_antisymm hp' hp'', ?_⟩
  ext s
  rw [Finset.mem_singleton]
  exact ⟨fun hs => Finset.card_le_one.mp hcard _ hs _ ht, fun e => e.symm ▸ ht⟩

end QuantumCommon


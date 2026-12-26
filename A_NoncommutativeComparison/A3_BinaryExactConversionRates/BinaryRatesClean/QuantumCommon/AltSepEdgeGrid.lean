import QuantumCommon.AltSepEdgeLine

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set Filter
open scoped ComplexOrder Topology

set_option maxHeartbeats 900000

/-- A compact set of parameters avoiding the first endpoint has a uniform
    neighborhood of scale two on which all its tests are strictly positive. -/
theorem altEdge_neighborhood {S : Set ℝ} (hk : IsCompact S) (hs : S ⊆ Ioi (-1)) :
    ∀ᶠ c in 𝓝 (2 : ℝ), 1 < c ∧ ∀ s ∈ S, 0 < altEdgeGap c s := by
  let F (p : ℝ × ℝ) := altEdgeGap (max p.1 1) p.2
  have hmax : Continuous fun p : ℝ × ℝ => max p.1 1 := continuous_fst.max continuous_const
  have hpos (p : ℝ × ℝ) : 0 < max p.1 1 * (1/4 : ℝ) :=
    mul_pos (zero_lt_one.trans_le (le_max_right _ _)) (by norm_num)
  have hc : Continuous F := by
    have ha := winSlope_cont (by norm_num : 0 < (1/4:ℝ)⁻¹)
    have hb := winSlope_cont (by norm_num : 0 < (3/4:ℝ)⁻¹)
    exact (((ha.add hb).div_const 2).comp continuous_snd).sub
      (altSlope_joint ((hmax.mul continuous_const).inv₀ (fun t => (hpos t).ne'))
        continuous_snd (fun t => inv_pos.mpr (hpos t)))
  have hsub : ({2} : Set ℝ) ×ˢ S ⊆ {p | 0 < F p} := by
    rintro ⟨c,s⟩ ⟨(rfl : c = 2), ht⟩
    change 0 < altEdgeGap (max 2 1) s
    rw [max_eq_left (by norm_num : (1 : ℝ) ≤ 2)]
    exact altEdgeGap_pos (hs ht)
  obtain ⟨U,V,hu,_,hu',hv,h⟩ := generalized_tube_lemma isCompact_singleton hk
    (isOpen_lt continuous_const hc) hsub
  filter_upwards [hu.mem_nhds (singleton_subset_iff.mp hu'),
    lt_mem_nhds (by norm_num : (1:ℝ) < 2)] with c hcu hcl
  refine ⟨hcl,fun s hS => ?_⟩
  have he : 0 < altEdgeGap (max c 1) s := h (mk_mem_prod hcu (hv hS))
  rwa [max_eq_left hcl.le] at he

/-- Scales witnessing the gap can be rational and arbitrarily close to two. -/
theorem altEdge_rational_gap {S : Set ℝ} (hk : IsCompact S) (hs : S ⊆ Ioi (-1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℚ, 1 < (c : ℝ) ∧ (c : ℝ) < 2 ∧ 2 - δ < (c : ℝ) ∧
      ∀ s ∈ S, 0 < altEdgeGap c s := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (altEdge_neighborhood hk hs)
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn (sub_lt_self (2:ℝ) (lt_min hδ hε))
  have hmem : (c : ℝ) ∈ Metric.ball (2:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hc')]
    linarith only [hc, min_le_right δ ε]
  obtain ⟨h₁,h₂⟩ := he hmem
  exact ⟨c,h₁,hc',by linarith only [hc,min_le_left δ ε],h₂⟩

theorem altEdge_reads {c s : ℝ} (hc : 0 < c) (h : 0 < altEdgeGap c s) :
    WinReads altEdgeSource altEdgeTarget altEdgeChannel c s := by
  by_cases hs : s = 0
  · rw [WinReads, hs, _root_.inv_zero, zero_smul]
    exact PosSemidef.zero
  rw [WinReads, ← altPath_eq (altEdgePair_state 0).1 (altEdgeTarget_state 0).1
    _ _ hc hs altEdgeChannel]
  exact (altEdge_path_psd hc altEdgeChannel).mpr h.le

/-- Every finite rational grid missing the left endpoint accepts the fixed
    anchored identity at some scale strictly below the true threshold. -/
theorem altEdge_grid_gap (T : Finset ℚ) (ht : ∀ q ∈ T, -1 < (q : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℚ, 1 < (c : ℝ) ∧ (c : ℝ) < 2 ∧ 2 - δ < (c : ℝ) ∧
      WinSDP altEdgeSource altEdgeTarget c T altEdgeChoi ∧
      ¬ ∃ Ψ, WinMeets altEdgeSource altEdgeTarget Ψ c := by
  let S := (fun q : ℚ => (q : ℝ)) '' (T : Set ℚ)
  have hs : S ⊆ Ioi (-1) := by
    rintro _ ⟨q,hq,rfl⟩
    exact ht q hq
  obtain ⟨c,hc,hc',hd,hh⟩ := altEdge_rational_gap
    ((T.finite_toSet.image _).isCompact) hs hδ
  refine ⟨c,hc,hc',hd,winSDP_iff.mpr ⟨altEdgeChannel,rfl,altEdge_anchor,?_⟩,?_⟩
  · exact fun q hq => altEdge_reads (zero_lt_one.trans hc)
      (hh _ (mem_image_of_mem _ hq))
  · rw [altEdge_threshold]
    exact hc'.not_ge

theorem altEdge_grid (N : ℕ) (hN : 2 ≤ N) :
    ∃ c : ℚ, 1 < (c : ℝ) ∧ (c : ℝ) < 2 ∧
      WinSDP altEdgeSource altEdgeTarget c (winNetNat N) altEdgeChoi ∧
      ¬ ∃ Ψ, WinMeets altEdgeSource altEdgeTarget Ψ c := by
  obtain ⟨c,hc,hc',_,h⟩ := altEdge_grid_gap _ (fun q hq => (winNetNat_good hN q hq).1) one_pos
  exact ⟨c,hc,hc',h⟩

end QuantumCommon


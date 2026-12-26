import QuantumCommon.AltSepEdgeExact

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set
open scoped ComplexOrder

set_option maxHeartbeats 900000

/-- The true critical family is the singleton consisting of the left endpoint. -/
theorem altEdge_critical :
    ∃ Ψ, (∀ c : ℝ, 1 ≤ c →
      (WinMeets altEdgeSource altEdgeTarget Ψ c ↔ 2 ≤ c) ∧
      ((∃ C, AltPart altEdgeSource altEdgeTarget c {altEdgeLeft} 0 C) ↔ 2 ≤ c)) ∧
      ∃ x : AltSphere altEdgeSource.W, ∀ C,
        AltPart altEdgeSource altEdgeTarget 2 {altEdgeLeft} 0 C →
        altLine altEdgeSource altEdgeTarget 2 altEdgeLeft C *ᵥ x.val = 0 := by
  obtain ⟨p,Ψ,T,hp,_,_,hcard,h,hx⟩ :=
    altCritical altEdgePair_state altEdgeTarget_state altEdgeSource altEdgeTarget
  obtain ⟨rfl,rfl⟩ := altEdge_critical_unique p T hp hcard (fun c hc => (h c hc).2)
  exact ⟨Ψ,fun c hc => ⟨(h c hc).1,(h c hc).2.2⟩,hx (by norm_num) _ (Finset.mem_singleton_self _)⟩

/-- Every finite collection of interior grids can accept the same matrix
    at the same failing scale, arbitrarily close to the threshold. -/
theorem altEdge_joint_grids (S : Finset ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℚ, 1 < (c : ℝ) ∧ (c : ℝ) < 2 ∧ 2 - δ < (c : ℝ) ∧
      (∀ N ∈ S, 2 ≤ N → WinSDP altEdgeSource altEdgeTarget c (winNetNat N) altEdgeChoi) ∧
      ¬ ∃ Ψ, WinMeets altEdgeSource altEdgeTarget Ψ c := by
  let T := (S.filter (fun N => 2 ≤ N)).biUnion winNetNat
  have ht : ∀ q ∈ T, -1 < (q : ℝ) := by
    intro q hq
    obtain ⟨N,hN,h⟩ := Finset.mem_biUnion.mp hq
    exact (winNetNat_good (Finset.mem_filter.mp hN).2 q h).1
  obtain ⟨c,hc,hc',hd,hC,hn⟩ := altEdge_grid_gap T ht hδ
  refine ⟨c,hc,hc',hd,?_,hn⟩
  exact fun N hN h => ⟨hC.1,hC.2.1,hC.2.2.1,fun q hq =>
    hC.2.2.2 q (Finset.mem_biUnion.mpr ⟨N,Finset.mem_filter.mpr ⟨hN,h⟩,hq⟩)⟩

/-- Finite obstructions exist at each such scale, yet the smallest
    obstruction denominator is unbounded as the threshold is approached. -/
theorem altEdge_unbounded (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℚ, 1 < (c : ℝ) ∧ (c : ℝ) < 2 ∧ 2 - δ < (c : ℝ) ∧
      (∃ N : ℕ, 2 ≤ N ∧ AltFails altEdgeSource altEdgeTarget c (winNetNat N)) ∧
      ∀ N : ℕ, 2 ≤ N → AltFails altEdgeSource altEdgeTarget c (winNetNat N) → B < N := by
  obtain ⟨c,hc,hc',hd,h,hn⟩ := altEdge_joint_grids (Finset.range (B+1)) hδ
  have hx := (altEdgePair_state 0).1
  have hy := (altEdgeTarget_state 0).1
  refine ⟨c,hc,hc',hd,(altFails_global hx hy _ _ hc.le).mp hn,?_⟩
  intro N hN hf
  by_contra! he
  exact (altFails_iff hx hy _ _ _ _).mp hf _ (h N (Finset.mem_range.mpr (by omega)) hN)

/-- A bounded but nonclosed family of failing scales need not have one
    common obstruction grid. -/
theorem altEdge_noncompact :
    (∀ c ∈ Ico (1:ℝ) 2, ¬ ∃ Ψ, WinMeets altEdgeSource altEdgeTarget Ψ c) ∧
    ¬ ∃ N : ℕ, 2 ≤ N ∧ ∀ c ∈ Ico (1:ℝ) 2,
      AltFails altEdgeSource altEdgeTarget c (winNetNat N) := by
  refine ⟨fun c hc => ?_, ?_⟩
  · rw [altEdge_threshold]
    exact hc.2.not_ge
  · rintro ⟨N,hN,h⟩
    obtain ⟨c,hc,hc',_,_,hh⟩ := altEdge_unbounded N one_pos
    exact (lt_irrefl N) (hh N hN (h c ⟨hc.le,hc'⟩))

end QuantumCommon

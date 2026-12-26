import QuantumSpectral.NetLimit
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set Filter
open scoped Topology

variable {K : Type} [TopologicalSpace K] [CompactSpace K] {A : K → Space m} {C : Space m}

theorem compact_regularization (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (hc : C.PosSemidef) :
    TrialMax A C ↔ ∀ ε : ℝ, 0 < ε → AtomicDom (fun x => A x + ε • (1 : Space m)) C := by
  refine ⟨fun h ε he => ?_,net_limit ka ha hc⟩
  obtain ⟨z,_⟩ := h _ _ (empty_trial m)
  have : Nonempty K := ⟨z⟩
  let B := fun x => A x + ε • (1 : Space m)
  have hb : ∀ i, (B i).PosSemidef := fun i => (ha i).add (PosSemidef.one.smul he.le)
  obtain ⟨s,net⟩ := finite_cross_net ka ha B hb (fun x => by
    unfold B
    rw [add_sub_cancel_left]
    exact PosDef.one.smul he)
  exact ⟨s.card,from_cross_net ha hb hc s net h⟩

theorem compact_subsequence (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (hc : C.PosSemidef) :
    TrialMax A C ↔ ∃ᶠ ε : ℝ in 𝓝[>] 0, AtomicDom (fun x => A x + ε • (1 : Space m)) C := by
  refine ⟨fun h => ?_,net_limit_often ka ha hc⟩
  exact Eventually.frequently (eventually_mem_nhdsWithin.mono
    (fun ε he => (compact_regularization ka ha hc).mp h ε he))

end QuantumSpectral
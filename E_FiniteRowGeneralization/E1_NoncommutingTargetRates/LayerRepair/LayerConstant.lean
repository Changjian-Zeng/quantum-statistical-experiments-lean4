import LayerPreparation
import LayerRange

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Classical

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {j : ι} {t : ℕ} {σ τ : Sq J} {u : ℝ}

omit [DecidableEq I] [DecidableEq J] in
theorem layer_state (X : ι → Sq I) (j : ι) (hs : IsQuantumState σ)
    (ht : IsFaithfulState τ) (hu : u ∈ Set.Ioo (0:ℝ) 1) (i : ι) :
    IsQuantumState (layerRow X j σ (outerLetter σ τ u) i) := by
  unfold layerRow
  split
  · exact hs
  exact (outer_state hs ht hu).isQuantumState

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem layer_inner (σ τ : Sq J) {i : ι} (h : InsideRow X j i) : layerRow X j σ τ i = σ := by
  simp only [layerRow,h,ite_true]

theorem layer_power [Nonempty J] (p : LayerPreparation X j t)
    (hs : IsQuantumState σ) (ht : IsFaithfulState τ) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    {n : ℕ} (hn : 0 < n) (hz : (n:ℝ)*u ≤ 1/2) :
    plainBlocks X (layerRow X j σ (outerLetter σ τ u)) t n := by
  let B := layerRow X j σ (outerLetter σ τ u)
  let U := fun i => tensorPowerMat (B i) n
  have f : NearCenter X j (tensorPowerMat σ n) U := by
    intro i
    have q := tensorPowerMat_isQuantumState (layer_state X j hs ht hu i) n
    refine ⟨q.1.isHermitian,q.2,fun h => ?_⟩
    simp only [U,B,layer_inner _ _ h,le_refl]
  have w := layer_power_near p hs ht hu hn hz (l := (⊤ : Filter Unit)) (fun _ => U)
    (Eventually.of_forall fun _ => f) (fun _ => tendsto_const_nhds)
  exact w.exists.choose_spec

end QuantumCommon

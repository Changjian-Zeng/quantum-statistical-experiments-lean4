import LayerWitness

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped Kronecker ENNReal

variable {ι I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X A : ι → Sq I} {Y : ι → Sq J} {j : ι}

def LayerSupport [Fintype G] (X : ι → Sq I) (j : ι) (K : ι → Sq G) : Prop :=
  ∀ i k, (InsideRow X j k → InsideRow X j i) →
    LinearMap.range (K i).mulVecLin ≤ LinearMap.range (K k).mulVecLin

def LayerReturn (X : ι → Sq I) (j : ι) (Y : ι → Sq J) : Prop :=
  ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G),
    letI := _f
    letI := _d
    ∃ K : ι → Sq G, (∀ i, IsQuantumState (K i)) ∧ LayerSupport X j K ∧
      Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)

end QuantumCommon

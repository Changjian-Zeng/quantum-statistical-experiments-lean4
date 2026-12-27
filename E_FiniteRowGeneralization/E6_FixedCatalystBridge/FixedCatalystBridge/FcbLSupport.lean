import FcbLCycle

namespace FixedCatalystBridge
open Matrix Finset QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {T I D H : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype H] [DecidableEq H] {X : T → Sq I} {Y : T → Sq D} {K : T → Sq H}
  {a b n m : ℕ}

theorem power_range (hx : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (n : ℕ) (i j : T) :
    LinearMap.range (tensorPowerMat (X i) n).mulVecLin =
      LinearMap.range (tensorPowerMat (X j) n).mulVecLin :=
  le_antisymm (power_range_le (hx i j).le n) (power_range_le (hx i j).ge n)

theorem slot_range (hx : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hy : ∀ i j, LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin)
    (hk : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin)
    (n m : ℕ) (i j : T) :
    LinearMap.range (slotRow X Y K n m i).mulVecLin =
      LinearMap.range (slotRow X Y K n m j).mulVecLin :=
  product_same_range (product_same_range (power_range hx n) (power_range hy m)) hk i j

theorem cycle_range (hx : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hy : ∀ i j, LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin)
    (hk : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin)
    (a b : ℕ) (c : ℂ) (i j : T) :
    LinearMap.range (cyclicRow X Y K a b c i).mulVecLin =
      LinearMap.range (cyclicRow X Y K a b c j).mulVecLin := by
  unfold cyclicRow
  exact le_antisymm (fiber_range_le c (fun r => (slot_range hx hy hk r.val (reserve b r) i j).le))
    (fiber_range_le c (fun r => (slot_range hx hy hk r.val (reserve b r) i j).ge))

theorem attach_idle (K : T → Sq H) (h : plainBlocks X Y a b) :
    fixedBlocks X Y K a b := exact_kron h (exact_id K)

end FixedCatalystBridge

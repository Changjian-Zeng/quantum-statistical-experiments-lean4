import FpcBound
import FixedCatalystBridge

namespace LinearPreparation
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure CriticalBlockStructure
open scoped MatrixOrder ComplexOrder Kronecker
open FixedCatalystBridge

variable {T I : Type} [Fintype T] [Nonempty T] [Fintype I] [DecidableEq I]
    {X : T → Sq I}

/-- Block inclusions and exact repetition with a uniform length estimate.
The unrestricted common support class is the union over all finite bounds. -/
theorem preparation_law (hx : ∀ i, IsQuantumState (X i)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ {D : Type} [Fintype D] [DecidableEq D] {Y : T → Sq D},
        (∀ i, IsQuantumState (Y i)) → ∀ n m : ℕ,
        (BoundedBlocks X Y 0 n m ↔ plainBlocks X Y n m) ∧
        (∀ B : ℝ, 0 ≤ B → plainBlocks X Y n m → BoundedBlocks X Y B n m) ∧
        (commonCatalyticBlocks X Y n m ↔ ∃ B : ℝ, 0 ≤ B ∧ BoundedBlocks X Y B n m) ∧
        (commonCatalyticBlocks X Y n m → preparedBlocks X Y n m) ∧
        (∀ B : ℝ, BoundedBlocks X Y B n m →
          ∀ k : ℕ, plainBlocks X Y (k*n+⌈a+b*B⌉₊) (k*m)) ∧
        (commonCatalyticBlocks X Y n m →
          ∃ t : ℕ, 0 < t ∧ ∀ k : ℕ, plainBlocks X Y (k*n+t) (k*m)) := by
  obtain ⟨a,b,ha,hb,hp⟩ := linear_block_bound hx
  refine ⟨a,b,ha,hb,?_⟩
  intro D _ _ Y hy n m
  have hc : commonCatalyticBlocks X Y n m ↔ ∃ B : ℝ, 0 ≤ B ∧ BoundedBlocks X Y B n m := by
    constructor
    · rintro ⟨G,_,_,K,hk,hs,hf⟩
      obtain ⟨B,hB,h⟩ := auxiliary_cost_exists hk hs
      exact ⟨B,hB,G,inferInstance,inferInstance,K,hk,hs,⟨B,h,le_rfl⟩,hf⟩
    rintro ⟨_,_,h⟩
    exact bounded_common h
  refine ⟨zero_cost_iff,?_,hc,(block_class_inclusions hx hy).2 n m,fun _ h => hp hy h,?_⟩
  · intro B hB h
    obtain ⟨G,_,_,K,hk,hs,⟨C,hC,le⟩,hf⟩ := zero_cost_iff.mpr h
    exact ⟨G,inferInstance,inferInstance,K,hk,hs,⟨C,hC,le.trans hB⟩,hf⟩
  intro h
  obtain ⟨B,hB,hf⟩ := hc.mp h
  exact ⟨⌈a+b*B⌉₊,Nat.ceil_pos.mpr (by positivity),hp hy hf⟩

end LinearPreparation

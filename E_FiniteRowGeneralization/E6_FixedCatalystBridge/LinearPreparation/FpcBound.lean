import FpcRows

namespace LinearPreparation
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure CriticalBlockStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {T I : Type} [Fintype T] [Nonempty T] [Fintype I] [DecidableEq I]
    {X : T → Sq I}

/-- A common auxiliary is replaced once, with no increase in cost.
All original protocols can still use the chosen family. -/
theorem linear_preparation (hx : ∀ i, IsQuantumState (X i)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ {G : Type} [Fintype G] [DecidableEq G] {K : T → Sq G},
      (∀ i, IsQuantumState (K i)) →
      (∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) →
      ∀ {C : ℝ}, AuxiliaryCost K C →
      ∃ L : T → Sq G, (∀ i, IsQuantumState (L i)) ∧
        (∀ i j, LinearMap.range (L i).mulVecLin = LinearMap.range (L j).mulVecLin) ∧
        (∃ E : ℝ, AuxiliaryCost L E ∧ E ≤ C) ∧
        (∀ B : ℝ, C ≤ B → Exact (fun i => tensorPowerMat (X i) ⌈a+b*B⌉₊) L) ∧
        (∀ {D : Type} [Fintype D] [DecidableEq D] {Y : T → Sq D},
          (∀ i, IsQuantumState (Y i)) → ∀ {n m : ℕ}, fixedBlocks X Y K n m → fixedBlocks X Y L n m) := by
  obtain ⟨a,b,f,ha,hb,hf,_,hp⟩ := representative_preparation hx
  refine ⟨a,b,ha,hb,?_⟩
  intro G _ _ K hk hs C hC
  refine ⟨K ∘ f,fun i => hk (f i),fun i j => hs (f i) (f j),reindex_cost f hk hs hC,?_,?_⟩
  · intro B hB
    obtain ⟨c,hc,hl⟩ := cost_controls_factor hC hB
    exact hp hk hc hl
  intro D _ _ Y hy n m h
  exact reindex_protocol hx hy hk hs hf h

/-- A uniform additive length, paid once for any number of repetitions. -/
theorem linear_block_bound (hx : ∀ i, IsQuantumState (X i)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ {D : Type} [Fintype D] [DecidableEq D] {Y : T → Sq D},
        (∀ i, IsQuantumState (Y i)) → ∀ {B : ℝ} {n m : ℕ}, BoundedBlocks X Y B n m →
        ∀ k : ℕ, plainBlocks X Y (k*n + ⌈a+b*B⌉₊) (k*m) := by
  obtain ⟨a,b,ha,hb,hp⟩ := linear_preparation hx
  refine ⟨a,b,ha,hb,?_⟩
  intro D _ _ Y hy B n m h k
  obtain ⟨G,_,_,K,hk,hs,⟨C,hC,hB⟩,hf⟩ := h
  obtain ⟨L,hl,_,_,he,hr⟩ := hp hk hs hC
  exact consume_once hx hy hl (he B hB) (hr hy hf) k

end LinearPreparation

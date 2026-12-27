import FcbBase

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure

variable {T I D : Type} [Fintype T] [Nonempty T]
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {X : T → Sq I} {Y : T → Sq D}

theorem block_class_inclusions (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    (∀ n m, plainBlocks X Y n m → commonCatalyticBlocks X Y n m) ∧
    (∀ n m, commonCatalyticBlocks X Y n m → preparedBlocks X Y n m) := by
  refine ⟨fun _ _ h => ordinary_to_common h, ?_⟩
  intro n m h
  obtain ⟨G, _, _, K, hk, ⟨t, _, Φ, e⟩, he⟩ := common_preparation
    (fun i => tensorPowerMat_isQuantumState (hx i) n)
    (fun i => tensorPowerMat_isQuantumState (hy i) m) h
  refine ⟨G, _, _, K, fun i => (hk i).isQuantumState,
    ⟨t*n+1, Nat.succ_pos _, prepared_pad hx ?_ (Nat.le_succ _)⟩, he⟩
  refine ⟨relabel (flatWord I t n) (Equiv.refl G) Φ, fun i => ?_⟩
  dsimp only at e ⊢
  rw [tensor_flatten, relabel_apply, e]
  rfl

theorem shared_source_prepared_iff_common (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i))
    (hs : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (n m : ℕ) :
    preparedBlocks X Y n m ↔ commonCatalyticBlocks X Y n m := by
  refine ⟨?_, (block_class_inclusions hx hy).2 n m⟩
  rintro ⟨G, _, _, K, hk, hp, he⟩
  have h := ((prepared_iff_tests hx hk).mp hp).2.1
  exact ⟨G, _, _, K, hk, fun i j =>
    le_antisymm (h i j (hs i j).le) (h j i (hs j i).le), he⟩

end FixedCatalystBridge

import CbsAuxProduct

namespace CriticalBlockStructure
open Matrix QuantumCommon BlockDiagMemory CatalyticStructure QCert
open scoped Kronecker ComplexOrder

variable {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {X : T → Sq I} {Y : T → Sq D}

/-- A finite family of blocks shares one product register. Each channel uses
its own factor and leaves the other factors unchanged. -/
theorem finite_common (L : Finset (ℕ × ℕ))
    (hL : ∀ x ∈ L, commonCatalyticBlocks X Y x.1 x.2) :
    ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
      (∀ i, IsQuantumState (K i)) ∧
      (∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) ∧
      ∀ x ∈ L, fixedBlocks X Y K x.1 x.2 := by
  induction L using Finset.induction_on with
  | empty =>
    exact ⟨Unit, inferInstance, inferInstance, fun _ => 1,
      fun _ => ⟨PosSemidef.one, by simp⟩, fun _ _ => rfl, by simp⟩
  | @insert x L _ ih =>
    obtain ⟨G,_,_,K,hk,sk,ak⟩ := hL x (Finset.mem_insert_self x L)
    obtain ⟨H,_,_,F,hf,sf,af⟩ := ih (fun y hy => hL y (Finset.mem_insert_of_mem hy))
    refine ⟨G × H, inferInstance, inferInstance, fun i => K i ⊗ₖ F i,
      fun i => product_state (hk i) (hf i), product_same_range sk sf, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact arcSlackShift_aux (X := X) (Y := Y) (D := K) ak F
    · exact fixed_second (af y hy) K

theorem common_stable (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    BlockStable (commonCatalyticBlocks X Y) := by
  have tx (i : T) := (hx i).2
  have ty (i : T) := (hy i).2
  constructor
  · exact fun n => ordinary_to_common ((plain_stable X Y tx ty).empty n)
  · intro n m k l h g
    let L : Finset (ℕ × ℕ) := {(n,m), (k,l)}
    have hL : ∀ x ∈ L, commonCatalyticBlocks X Y x.1 x.2 := by
      intro x hx'
      rcases Finset.mem_insert.mp hx' with rfl | hm
      · exact h
      · rw [Finset.mem_singleton.mp hm]
        exact g
    obtain ⟨G,_,_,K,hk,sk,ak⟩ := finite_common L hL
    exact ⟨G, inferInstance, inferInstance, K, hk, sk, (fixed_stable X Y K tx ty).add
      (ak (n,m) (by simp [L])) (ak (k,l) (by simp [L]))⟩
  · rintro n m k ⟨G,_,_,K,hk,sk,ak⟩ hkm
    exact ⟨G, inferInstance, inferInstance, K, hk, sk, (fixed_stable X Y K tx ty).down ak hkm⟩

/-- Once a finite set of generators is covered, sequential reuse of the
returned register covers the whole additive closure. -/
theorem common_fixed (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hg : Generated (commonCatalyticBlocks X Y)) :
    ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
      (∀ i, IsQuantumState (K i)) ∧
      (∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) ∧
      ∀ n m, commonCatalyticBlocks X Y n m → fixedBlocks X Y K n m := by
  obtain ⟨L,hL,hgen⟩ := hg
  obtain ⟨G,_,_,K,hk,sk,ak⟩ := finite_common L hL
  have st := fixed_stable X Y K (fun i => (hx i).2) (fun i => (hy i).2)
  exact ⟨G, inferInstance, inferInstance, K, hk, sk,
    hgen (fixedBlocks X Y K) (st.empty 0) (fun _ _ _ _ => st.add) ak⟩

end CriticalBlockStructure

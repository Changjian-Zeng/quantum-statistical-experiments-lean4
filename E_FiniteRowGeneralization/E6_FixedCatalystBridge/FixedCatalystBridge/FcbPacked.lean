import FcbRestricted

namespace FixedCatalystBridge
open Finset QuantumCommon QCert BlockDiagMemory CriticalBlockStructure CatalyticStructure
open scoped Kronecker ComplexOrder

variable {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {X : T → Sq I} {Y : T → Sq D} {a b : ℕ}

inductive Packed (X : T → Sq I) (Y : T → Sq D) :
    Finset (ℕ × ℕ) → (G : Type) → (T → Sq G) → Prop where
  | empty : Packed X Y ∅ Unit (fun _ => 1)
  | step {E : Finset (ℕ × ℕ)} {w : ℕ × ℕ} {G H : Type} [Fintype G] [DecidableEq G]
      {K : T → Sq G} {L : T → Sq H} (fresh : w ∉ E)
      (states : ∀ i, IsQuantumState (K i))
      (shared : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin)
      (realize : fixedBlocks X Y K w.1 w.2) (rest : Packed X Y E H L) :
      Packed X Y (insert w E) (G × H) (fun i => K i ⊗ₖ L i)

theorem pack_blocks (E : Finset (ℕ × ℕ))
    (ok : ∀ w ∈ E, commonCatalyticBlocks X Y w.1 w.2) :
    ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
      Packed X Y E G K ∧ (∀ i, IsQuantumState (K i)) ∧
      (∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) ∧
      ∀ w ∈ E, fixedBlocks X Y K w.1 w.2 := by
  induction E using Finset.induction_on with
  | empty => exact ⟨Unit,inferInstance,inferInstance,_,.empty,fun _ => ⟨Matrix.PosSemidef.one, by simp⟩,
      fun _ _ => rfl,by simp⟩
  | @insert w E hw ih =>
    obtain ⟨G,_,_,K,hk,sk,f⟩ := ok w (mem_insert_self _ _)
    obtain ⟨H,_,_,L,hp,hl,sl,g⟩ := ih (fun x h => ok x (mem_insert_of_mem h))
    refine ⟨G × H,inferInstance,inferInstance,fun i => K i ⊗ₖ L i,
      .step hw hk sk f hp,fun i => product_state (hk i) (hl i),product_same_range sk sl,?_⟩
    intro x h
    rcases mem_insert.mp h with rfl|h
    · exact arcSlackShift_aux (X := X) (Y := Y) (D := K) f L
    exact fixed_second (g x h) K

theorem catalytic_peak_product (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hp : Peak (commonCatalyticBlocks X Y) a b) :
    ∃ (E : Finset (ℕ × ℕ)) (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
      (a,b) ∈ E ∧ E.card ≤ 1 + sylvester a b ∧ Packed X Y E G K ∧
      (∀ i, IsQuantumState (K i)) ∧
      (∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) ∧
      ∀ n m, commonCatalyticBlocks X Y n m ↔ fixedBlocks X Y K n m := by
  obtain ⟨E,hc,_,he,all⟩ := sylvester_cover_bound hp.1 hp.2.1
    (stable_tiles (common_stable hx hy) hp)
  have hv : ∀ w ∈ insert (a,b) E, commonCatalyticBlocks X Y w.1 w.2 := by
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · exact hp.2.2.1
    exact he w h
  obtain ⟨G,_,_,K,hp',hk,sk,f⟩ := pack_blocks _ hv
  have st := fixed_stable X Y K (fun i => (hx i).2) (fun i => (hy i).2)
  have hf : fixedBlocks X Y K a b := f _ (mem_insert_self _ _)
  refine ⟨_,G,inferInstance,inferInstance,K,mem_insert_self _ _,?_,hp',hk,sk,
    fun n m => ⟨fun h => ?_,fun h => ⟨G,_,_,K,hk,sk,h⟩⟩⟩
  · exact (card_insert_le _ _).trans (by omega)
  refine spread_feasible (S := fixedBlocks X Y K) (fun h => st.add h (st.empty 1))
    (fun h => st.add h hf) ?_ ((all n m).mp h)
  intro w hw
  rcases mem_union.mp hw with hs|hs
  · exact seed_feasible (st.empty 0) (fun _ hr => st.down hf hr.le) hs
  exact f w (mem_insert_of_mem hs)

end FixedCatalystBridge

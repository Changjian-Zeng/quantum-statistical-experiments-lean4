import FixedCatalystBridge

namespace LinearPreparation
open Finset QuantumCommon QCert BlockDiagMemory CriticalBlockStructure CatalyticStructure
open FixedCatalystBridge
open scoped Kronecker ComplexOrder

variable {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {X : T → Sq I} {Y : T → Sq D} {a b : ℕ}
  {J : Type*} {B : J → Type} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]

inductive TensorOf (A : ∀ j, T → Sq (B j)) :
    Finset J → (G : Type) → (T → Sq G) → Prop where
  | empty : TensorOf A ∅ Unit (fun _ => 1)
  | step [DecidableEq J] {j : J} {U : Finset J} {G : Type} {K : T → Sq G}
      (fresh : j ∉ U) (rest : TensorOf A U G K) :
      TensorOf A (insert j U) (B j × G) (fun i => A j i ⊗ₖ K i)

theorem tensor_members (hx : ∀ i, IsQuantumState (X i)) (Y : T → Sq D)
    (A : ∀ j, T → Sq (B j)) (ok : ∀ j i, IsQuantumState (A j i)) (U : Finset J) :
    ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
      TensorOf A U G K ∧ Fintype.card G = ∏ j ∈ U, Fintype.card (B j) ∧
      (∀ i, IsQuantumState (K i)) ∧
      ((∀ j ∈ U, JointImage (A j)) → JointImage K) ∧
      ((∀ j ∈ U, Prepared X (A j)) → Prepared X K) ∧
      ∀ j ∈ U, ∀ n m, fixedBlocks X Y (A j) n m → fixedBlocks X Y K n m := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    have ht : IsQuantumState (1 : Sq Unit) := ⟨Matrix.PosSemidef.one, by simp⟩
    exact ⟨Unit, inferInstance, inferInstance, _, .empty, by simp, fun _ => ht,
      fun _ _ _ => rfl, fun _ => prepared_constant hx _ ht, by simp⟩
  | @insert j U hj ih =>
    obtain ⟨G, _, _, K, tk, card, hk, sk, pk, all⟩ := ih
    refine ⟨B j × G, inferInstance, inferInstance, fun i => A j i ⊗ₖ K i,
      .step hj tk, ?_, fun i => product_state (ok j i) (hk i), ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, card, prod_insert hj]
    · intro s
      exact product_same_range (s j (mem_insert_self _ _))
        (sk (fun l hl => s l (mem_insert_of_mem hl)))
    · intro p
      obtain ⟨c, hc, f⟩ := p j (mem_insert_self _ _)
      obtain ⟨d, _, g⟩ := pk (fun l hl => p l (mem_insert_of_mem hl))
      exact ⟨c+d, by omega, exact_trans (powers_pair X c d).1 (exact_kron f g)⟩
    intro l hl n m h
    rcases mem_insert.mp hl with rfl | hu
    · exact arcSlackShift_aux (X := X) (Y := Y) h K
    exact fixed_second (all l hu n m h) (A j)

theorem restricted_tensor_cover [Fintype T] [Nonempty T] [Nonempty J]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hp : Peak (plainBlocks X Y) a b) (A : ∀ j, T → Sq (B j)) (ok : ∀ j, Allowed X (A j)) :
    ∃ (U : Finset J) (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
      U.card ≤ sylvester a b ∧ TensorOf A U G K ∧
      Fintype.card G = ∏ j ∈ U, Fintype.card (B j) ∧
      (∀ i, IsQuantumState (K i)) ∧
      ((∀ j ∈ U, JointImage (A j)) → JointImage K) ∧
      ((∀ j ∈ U, Prepared X (A j)) → Prepared X K) ∧
      (∀ n m, (∃ j, fixedBlocks X Y (A j) n m) ↔
        plainBlocks X Y n m ∨ ∃ j ∈ U, fixedBlocks X Y (A j) n m) ∧
      (∀ n m, (∃ j, fixedBlocks X Y (A j) n m) → fixedBlocks X Y K n m) := by
  obtain ⟨U, hu, cover⟩ := restricted_catalyst_finite_cover hx hy hp A ok
  obtain ⟨G, f, d, K, tk, card, hk, sk, pk, all⟩ :=
    tensor_members hx Y A (fun j => (ok j).1) U
  refine ⟨U, G, f, d, K, hu, tk, card, hk, sk, pk, cover, fun n m h => ?_⟩
  rcases (cover n m).mp h with ho | ⟨j, hj, h⟩
  · exact exact_kron ho (exact_id K)
  exact all j hj n m h

end LinearPreparation

import FcbLExplicit

namespace FixedCatalystBridge
open Matrix Finset QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {T I D H : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype H] [DecidableEq H] {X : T → Sq I} {Y : T → Sq D} {K : T → Sq H}
  {a b n m : ℕ}

theorem repeated_system (X : T → Sq I) (q d : ℕ) :
    Exact (fun i => tensorPowerMat (X i) (q*d))
      (fun i => tensorPowerMat (tensorPowerMat (X i) q) d) ∧
    Exact (fun i => tensorPowerMat (tensorPowerMat (X i) q) d)
      (fun i => tensorPowerMat (X i) (q*d)) := by
  let e : (Fin d × Fin q) ≃ Fin (q*d) := (Equiv.prodComm _ _).trans finProdFinEquiv
  apply relabel_pair ((e.symm.arrowCongr (Equiv.refl I)).trans (Equiv.curry _ _ _))
  intro i
  ext x y : 1
  rw [submatrix_apply, tensorPowerMat_apply, ← Equiv.prod_comp e, Fintype.prod_prod_type]
  simp only [tensorPowerMat_apply]
  rfl

theorem one_system (X : T → Sq I) :
    Exact (fun i => tensorPowerMat (X i) 1) X ∧
    Exact X (fun i => tensorPowerMat (X i) 1) := by
  apply relabel_pair (Equiv.funUnique _ _)
  intro i
  ext x y : 1
  rw [tensorPowerMat_apply, Fin.prod_univ_one]
  rfl

theorem repeated_block {q p d : ℕ} (h : fixedBlocks X Y K (q*d) (p*d)) :
    fixedBlocks (fun i => tensorPowerMat (X i) q) (fun i => tensorPowerMat (Y i) p) K d d :=
  exact_trans (exact_kron (repeated_system X q d).2 (exact_id K))
    (exact_trans h (exact_kron (repeated_system Y p d).1 (exact_id K)))

theorem remove_one {q p : ℕ}
    (h : fixedBlocks (fun i => tensorPowerMat (X i) q) (fun i => tensorPowerMat (Y i) p) K 1 1) :
    fixedBlocks X Y K q p :=
  exact_trans (exact_kron (one_system (fun i => tensorPowerMat (X i) q)).2 (exact_id K))
    (exact_trans h (exact_kron (one_system (fun i => tensorPowerMat (Y i) p)).1 (exact_id K)))

theorem fixed_catalyst_aux_prepared (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (ha : 0 < a) (h : fixedBlocks X Y K a b)
    (c : ℕ) (hc : Exact (fun i => tensorPowerMat (X i) c) K) :
    Exact (fun i => tensorPowerMat (X i) (c+2*a-1))
      (fun i => directFamily X Y a b i ⊗ₖ K i) :=
  exact_trans (cycle_prepare (fun i => (hx i).2) (fun i => (hy i).2) ha h c hc)
    (direct_pair X Y K a b).2

theorem fixed_catalyst_aux_forward (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (ha : 0 < a) (h : fixedBlocks X Y K a b)
    (n m : ℕ) (hl : a*m ≤ b*n) :
    fixedBlocks X Y (fun i => directFamily X Y a b i ⊗ₖ K i) n m :=
  twin_fixed (direct_pair X Y K a b).symm
    (cycle_forward (fun i => (hx i).2) (fun i => (hy i).2) ha h _ n m hl)

theorem fixed_catalyst_aux_reverse (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (ha : 0 < a) (h : fixedBlocks Y X K b a)
    (n m : ℕ) (hl : b*n ≤ a*m) :
    fixedBlocks Y X (fun i => directFamily X Y a b i ⊗ₖ K i) m n :=
  twin_fixed (direct_pair X Y K a b).symm
    (cycle_reverse (fun i => (hx i).2) (fun i => (hy i).2) ha h _ n m hl)

theorem prepare_slot_kept (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1)
    (h : fixedBlocks X Y K a b) (j : Fin a) :
    Exact (fun i => tensorPowerMat (X i) (2*a-1) ⊗ₖ K i)
      (slotRow X Y K j.val (reserve b j)) := by
  have js := j.isLt
  have y := exact_trans h (exact_kron (discard_power Y hy (reserve_le b j)) (exact_id K))
  rw [show 2*a-1 = (a-1) + a by omega]
  refine exact_trans (exact_kron (powers_pair X (a-1) a).1 (exact_id K)) ?_
  have p := relabel_pair (Equiv.prodAssoc (Fin (a-1) → I) (Fin a → I) H)
    (fun i => (tensorPowerMat (X i) (a-1) ⊗ₖ tensorPowerMat (X i) a) ⊗ₖ K i)
    (fun i => tensorPowerMat (X i) (a-1) ⊗ₖ (tensorPowerMat (X i) a ⊗ₖ K i))
    (fun i => by ext; simp [kroneckerMap_apply, mul_assoc])
  refine exact_trans p.1 ?_
  refine exact_trans (exact_kron (discard_power X hx (show j.val ≤ a-1 by omega)) y) ?_
  refine (relabel_pair (Equiv.prodAssoc (Fin j.val → I) (Fin (reserve b j) → D) H)
    (slotRow X Y K j.val (reserve b j)) _ ?_).2
  intro i
  ext x y : 1
  simp [slotRow, kroneckerMap_apply, mul_assoc]

theorem fixed_catalyst_kept (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (ha : 0 < a) (h : fixedBlocks X Y K a b) :
    Exact (fun i => tensorPowerMat (X i) (2*a-1) ⊗ₖ K i)
      (fun i => directFamily X Y a b i ⊗ₖ K i) := by
  refine exact_trans ?_ (direct_pair X Y K a b).2
  exact fiber_prepare (D := fun j : Fin a => Slot I D H j.val (reserve b j)) ha _
    (fun j => slotRow X Y K j.val (reserve b j))
    (prepare_slot_kept (fun i => (hx i).2) (fun i => (hy i).2) h)

end FixedCatalystBridge

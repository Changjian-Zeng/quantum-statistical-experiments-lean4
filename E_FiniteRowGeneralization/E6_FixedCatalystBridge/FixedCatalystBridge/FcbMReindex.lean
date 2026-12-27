import CriticalBlockStructure

namespace FixedCatalystBridge
open Matrix QuantumCommon BlockDiagMemory CriticalBlockStructure QCert
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

variable {I D G H T : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  {X : T → Sq I} {Y : T → Sq D} {L : T → Sq G} {A : T → Sq H}
  {n m p q : ℕ}

theorem reindex_register (hl : ∀ i, IsFaithfulState (L i)) :
    ∃ A : T → Sq (Fin (Fintype.card G)), (∀ i, IsFaithfulState (A i)) ∧
      Exact A L ∧ Exact L A := by
  let e := (Fintype.equivFin G).symm
  refine ⟨fun i => (L i).submatrix e e,fun i => ⟨(hl i).1.submatrix e.injective,?_⟩,?_,?_⟩
  · exact (e.sum_comp (L i).diag).trans (hl i).2
  · exact (common_relabel_iff e (Equiv.refl G) L L).mp (exact_id L)
  · exact (common_relabel_iff (Equiv.refl G) e L L).mp (exact_id L)

theorem change_register (al : Exact A L) (la : Exact L A) (h : fixedBlocks X Y L n m) :
    fixedBlocks X Y A n m :=
  exact_trans (exact_kron (exact_id (fun i => tensorPowerMat (X i) n)) al)
    (exact_trans h (exact_kron (exact_id (fun i => tensorPowerMat (Y i) m)) la))

theorem reverse_preparation (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (R : plainBlocks Y X p q)
    (H : Exact (fun i => tensorPowerMat (X i) (2*q-1)) L) :
    Exact (fun i => tensorPowerMat (Y i) (2*p)) L := by
  have hs := plain_stable Y X (fun i => (hy i).2) (fun i => (hx i).2)
  have h := repeat_block hs R 2
  rw [mul_comm p,mul_comm q] at h
  exact exact_trans (hs.down h (Nat.sub_le (2*q) 1)) H

theorem register_shared (hl : ∀ i, IsFaithfulState (L i)) :
    ∀ i j, LinearMap.range (L i).mulVecLin = LinearMap.range (L j).mulVecLin := by
  have h (i : T) : LinearMap.range (L i).mulVecLin = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    obtain ⟨V,hv⟩ := (hl i).1.isUnit.exists_right_inv
    intro v
    exact ⟨V *ᵥ v, by rw [mulVecLin_apply,mulVec_mulVec,hv,one_mulVec]⟩
  exact fun i j => (h i).trans (h j).symm

end FixedCatalystBridge
